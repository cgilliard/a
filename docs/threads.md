# Threads, and the node under load: design

Status: **draft for review**, 2026-12-28. None of it is built. **[agreed]** marks
what has been settled, **[proposed]** what is put forward here and still needs a
decision. Once agreed, it replaces "Threads" in [the protocol](protocol.md#threads).

## The goal

**[agreed]** The node is a server. Whatever it's busy with (a full block, a reorg,
a sync, a wallet reading the whole state), it goes on doing everything else:
serving blocks, files, leaves and the state, downloading, relaying transactions,
and answering peers. And that's shown by tests at the size of the real network,
not taken as given.

## What's wrong today

One thread, the chain thread, applies blocks and also does nearly all the
networking. While it does one thing it does nothing else. Only `HELLO`, `PING`
and the like are answered, by the reader and the timer.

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
   drops another's.
6. **No heap after startup** on these paths, as now.

## The threads

**[proposed]**

```text
              ┌─ GET_* ──────────► serving thread ◄──► disk readers
UDP ─► reader ┼─ transactions ───► pool thread
              └─ all else ───────► network thread ──► chain thread
                                                        │ writes the chain
                       wallet, files and miner threads ◄┘ (all read by views)
```

| Thread | Does | Never does |
|---|---|---|
| Reader | Receives, answers `HELLO` and `PING`, sorts packets into queues. As now | |
| Timer | Peers: introductions, pings, dialing. As now | |
| **Network** | Headers, `TIP`s, fetching blocks, state, leaves and files, how fast to ask, passing on new blocks | Applies blocks, syncs files |
| **Serving** | Sends what peers ask for | Reads the disk itself |
| **Disk readers** (4) | Read what serving asks for | |
| **Pool** | Checks, keeps and relays transactions | |
| **Chain** | Applies and undoes blocks, puts in pieces of the state being taken | Talks to peers |
| **Wallet** | Follows blocks, reads the state when restoring, answers the prompt | |
| **Files** | Syncs and names finished files and leaves, `sync.dat`, lets old ones go | |
| Miner | As now, but reads the state itself to prepare its job | |

Most of them sleep nearly always. The point isn't to use more processors but
that none waits for another.

### How the others read the chain while it's written

A page of `state.dat` or `blocks.dat` is never changed in place: a commit writes
new pages, and then a root record that says which are current. So whoever has a
root record can read that whole version, for as long as the pages it names
aren't used again. The one thing missing is to keep them from being.

**A view** is a root record a thread holds. LMDB, a widely used database, does the
same: one writer, any number of readers, and neither waits.

- **After each commit** the chain thread publishes the new root record, under a
  short mutex.
- **Each reading thread has one place** in a small fixed table, where it notes
  which commit it's reading.
- **Space freed by a commit is used again** only once no thread reads a version
  from before it. In memory that's one more bit for each 512 bytes of the file:
  about 3.3 MB for 13 GB. Nothing changes on disk. After a crash there are no
  readers, so the map on disk is right as it is.
- **A view held for long makes the file grow,** as nothing is freed meanwhile. The
  serving and pool threads take a new one for each piece of work. Only a wallet
  reading the whole state holds one for minutes. **[measure]** how much that
  adds under full blocks.

### How the others learn of a block

They're woken, and look. The wake says only "the chain moved". Each thread
remembers the last block it followed, and goes from there to the tip its view
has, undoing and following the blocks between, which are kept for a week. So a
wake that's lost or late does no harm, the chain thread never waits for anyone,
and a thread that was slow catches up the same way as one that just started.

### Passing a block on before it's applied

**[proposed]** A node offers a block to its peers as soon as its header's work and
its chain's proof are checked, about 5 ms, and serves it from memory. Bitcoin
does much the same (compact blocks, BIP 152).

What isn't known by then is whether the block's lists do to the state what its
header says. A block that lies about that still cost its maker a whole block's
work, every node refuses it when applying it, and passing it on is no offence,
as now.

The node's own tip, the one it mines on and syncs others to, moves only once the
block is applied.

### A reorg

Each block undone or applied is a commit, and is published, so readers go along
with it and freed space is used again. Peers are told of a new tip only at the
end. The pool takes no new transactions into account for mining until then, but
goes on relaying.

### Serving

**[agreed]** What's served is a **resource**: a block, a whole file, or a block's
leaves under one position; each batch of headers and piece of the state is one of
its own.

- **Eight peers at a time for each resource,** not in all. With 256 peers after one
  new block, the first eight have it soon and pass it on, where all at once would
  all have it late. Different resources don't wait for each other.
- **No rule by type.** What was added for leaves and files (waiting behind the
  chain's needs, smaller turns) goes.

**[proposed]**

- **One stream to a peer at a time,** since the peer sets the pace for its own
  connection. If what it asked for first has no place free, it's sent the next
  thing that has.
- **A peer with nothing left to ask gives up its place** while others wait, and is
  first in line if it asks again within a second.
- **The downloader** takes a later part as a sign that an earlier ask was lost only
  within one resource, as resources may now come out of order.
- **Memory:** eight blocks are held whole at once, 2 MB each. The rest are
  pieces of 64 KiB or so.

### Making the worst block faster

**[proposed]** With the threads apart, a slow block no longer stops the server, but
it still delays the node's own tip. Of the 17 s for the worst block, 14 are one
processor hashing. Parts of the tree can be hashed separately, so this can be
divided among threads. The same helps every reorg.

A hard disk is another matter: worked out from the reads and writes, a full block
takes 44 to 89 s on one, and the worst 138 s. That's within the 10 minutes between
blocks, but a reorg of a day would take hours. See
[To decide](#to-decide).

## Showing that it works at scale

**[agreed]** The network is simulated by its messages. Peers are only UDP packets
to a node, so one program, **the swarm**, sends and answers the packets of
thousands of peers, over real sockets, to a real node. No peer of the swarm has a
state, a pool or a prover: only a socket, what it's doing, and a chain made
beforehand that all of them share. So a network of thousands costs little more
than its traffic.

### Run as a seed would be, at the network's capacity

**[agreed]** The node is the real program, with a state of 180 million outputs and
all 256 of its peers connected, as a seed or any well-connected node will be. The
swarm is made of **drivers**, one for each kind of thing that goes on. Each runs at
the rate the network has when it's at its capacity, with a margin. Each can run
alone, to find what's to blame; the test is all of them at once.

**[proposed]** The rates. A node dials 16 others by default, so about one in 16 of
a well-connected node's 240 inbound peers gets any one thing from it: **15 copies**
sent of each block and each transaction.

| Driver | Does | Expected | Tested at |
|---|---|---|---|
| **Chain** | Gives the node new blocks, and asks it for them; headers and `TIP`s; other branches, for reorgs | A block of up to 2 MB every 10 minutes, sent on 15 times | Full blocks, sent on 24 times, a minute apart so a short run has several; reorgs of 1 to 3 blocks, and now and then of 10, 100 and 1,008 |
| **Mempool** | Sends transactions, tells of them, and asks for those the node tells of | 15 to 20 a second in, 300 out | **30 in, 450 out**; the pool full, and some replaced by fee |
| **Peers** | Peers come, go, vanish without a word, ask for peers, check in; more want in than there's room for | One new connection every 10 s | One every 5 s; once a run, a third of all at once |
| **Files and leaves** | Gives the node each block's leaves and the files it follows; asks for them | Up to 1 MiB of stamps a block, sent on 15 times; a file of 1 MB now and then | 1 MiB for each block, sent on 24 times; three files of 1 to 20 MB at once |
| **Sync** | New nodes take the headers and the state from the node | One at a time: 8 GB each | Two at a time |
| **Operator** | Uses the prompt: `status`, `balance`, `send`, a wallet restored | Now and then | Always one of them going |
| **Abuse** | False parts, asks never finished, floods, garbage, false blocks and transactions | Little | Some always, on top of the rest |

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

Each simulated peer has a delay, a speed and a loss of its own, as real
connections do, which the swarm applies to its own packets.

**What's measured:** how long each answer took, by driver, and that each was right.
The node measures itself too: each thread that answers peers keeps its **longest
pause**, shown by `status`. That's of use to an operator as well, and makes a
failure easy to trace.

**The node is also killed at random** and started again. At the end it must have the
swarm's best chain, with the state its header says, and be following it.

**The other way round,** a node with nothing syncs from the swarm: the headers, the
state, and the blocks after, with some peers slow, some gone and some lying.

### How fast things spread

What one node adds is measured: from a block's last part arriving to its first
going out, and how soon each set of eight peers has it whole. How long a block
takes to cross a network of thousands follows from that, and is worked out from
it, not measured.

### What the swarm can't show

- **That real nodes agree with each other.** The swarm only knows what we taught it,
  so a mistake made in both wouldn't show. Three real nodes on one machine, as
  tried by hand until now, become a test of their own.
- **What real routers, providers and clocks do.** For that, a public test network
  runs for weeks before launch, with the swarm against some of its nodes.

### Full blocks without weeks of proving

A full block's proof takes hundreds of parts, more than a test can prove. So the
swarm's tests use a network of their own, in `dev` builds only, whose blocks have a
stand-in for the proof: of the same size, and each node also checks one real proof
for each, so the cost is right. Its first header differs from every other
network's, so no other node takes its blocks. The full sync test keeps real
proofs.

### What passes

**[proposed]** A result over these fails the test:

| | At most |
|---|---|
| Longest pause of a thread that answers peers, during any block or reorg | 50 ms, 250 ms on CI's shared machines |
| Downloads from the node, while it applies a block | no more than 20% slower than while idle |
| From a block's last part arriving to offering it on | 50 ms |
| A new 2 MB block whole at the first eight peers, on a 100 Mbit/s upload | 2 s |
| Applying a full block of payments, 180 million outputs, on an SSD | 3 s |
| Applying the worst block, the same | 5 s (17 s today, at 100 million) |
| Memory, over a day at full blocks | no growth after the first hour |
| Disk, over the same | no growth beyond the state's own |
| Transactions or files lost, peers wrongly banned | none |

The limits are goals, not measurements. The first run of each test says which
hold.

### When they run

| | Size | When |
|---|---|---|
| All drivers against a node, at the tested rates | 2 million outputs, a few minutes | every push |
| The same | 180 million outputs, an hour | every night |
| A node syncing from the swarm | 2 million; 180 million | every push; every night |
| Three real nodes | a few minutes | every push |
| A day at full blocks | 180 million outputs | before each release |

## Order of work

**[proposed]** Tests first, and the node works after every step.

1. **The load network, the pause meter, and the swarm with its chain, mempool, and
   files and leaves drivers,** run against today's node. They have to fail: that
   shows they see the problem, and gives numbers to compare with. The other
   drivers follow, one at a time.
2. **Views** in the page file, with its tests of power cuts, and new ones of
   reading while it's written.
3. **The serving thread,** with eight a resource.
4. **The network and chain threads parted,** and blocks passed on before they're
   applied.
5. **The pool thread.**
6. **The wallet and files threads,** and the miner reading its own job.
7. **Hashing in parallel.**
8. **The nightly runs at 180 million outputs, and the three real nodes.**
9. **The public test network.** Policies come before it, as they change consensus.

## To decide

1. **Passing a block on before it's applied.** Recommended: without it, each hop
   costs seconds at full blocks.
2. **The rates and the limits above.** They say what "a working server at capacity"
   means here.
3. **The least hardware a node is meant for.** Recommended: an SSD. On a hard disk
   it would run, but a long reorg or falling behind would take hours.
4. **Where the public test network runs, and who pays.** Not needed until step 9.
