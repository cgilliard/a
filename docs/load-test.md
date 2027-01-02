# Load testing

Draft, for review. How the node is tested as a server under load: real traffic, as a
log, is sent to a real node. What the node is to stand up to is in
[threads](threads.md#showing-that-it-works-at-scale).

- **[done]**: in the node, or in the tool.
- **[agreed]**: decided with the project's owner.
- **[proposed]**: not yet.

## In short

1. The request log can record every packet (`--verbose-request-log`).
2. A separate program, `replay`, sends the packets of one or more such logs to a node,
   as the hosts that sent them.
3. Logs come from real nodes, or are made for load no network of ours has yet.
4. A dev node can take blocks without their proofs (`--no-proofs`), so full blocks
   needn't be proven.

## The verbose request log

**[done]** An option of the request log there is, not another log:
`--verbose-request-log`, for debugging. Off unless given (`src/request_log.rs`).

### What it adds

Without it a line is written for each packet the reader acts on itself: a `PING`, a
`HELLO`. Blocks, transactions, leaves and files go to other threads and aren't
logged, and no line has the packet. With it:

```
[2026-12-28 16:35:04:303] 159.54.172.190:3737 PING 1 -> PONG 23us data=0101ab...
[2026-12-28 16:35:04:303] 159.54.172.190:3737 <- PONG 2 data=0102ab...
[2026-12-28 16:35:04:310] 159.54.172.190:3737 HAVE 18 -> queued 4us data=0112a4...
[2026-12-28 16:35:04:312] 159.54.172.190:3737 <- GET_TX 19 data=0113c7...
[2026-12-28 16:35:04:391] 159.54.172.190:3737 TX_FRAGMENT 7 -> queued 3us data=010700...
[2026-12-28 16:35:04:402] 159.54.172.190:3737 <- BLOCK_FRAGMENT 6 data=0106b2...+1378
```

- **Every packet that comes,** also those handed to another thread (`queued`) and those
  dropped (`dropped`; `? 0` if it's not even a packet), with its bytes in hex at the end.
- **Every packet the node sends** (`<-`), from any thread. What it asks for and tells of
  is whole. Of the parts it serves only the packet's header is written, and how many
  bytes more there were (`+1378`), as the rest is its own data: at the tested rates
  that's 23 Mbit/s that needn't go to disk.
- **The time is when the packet came or went,** to the millisecond. Without the option
  it's when the line is written, up to 100 ms later. Lines of different threads can be
  a little out of order, so whoever reads a log goes by the times.
- **A line saying how many packets are missing** (`# 12 packets missing: the log fell
  behind`), if any couldn't be kept up with, so a log with holes is known to have them.

### Nothing on the normal path

**[done]** Without the option, the server does what it did before. How:

- The reader, the timer and the threads that send each hold an `Option`, which is `None`. All
  there is to pay is looking at it, once a packet.
- The entries there are (24 bytes) and their queue don't change. The verbose entries,
  which hold a packet, have a queue of their own, made only if the option is given
  (8,192 entries, about 12 MB).
- With the option, a packet is copied to that queue without waiting: no allocation, no
  lock. If it's full, the packet isn't logged, and is counted (`LogDropped`).
- The hex is made on the request log's thread.

**Measured,** without the option: two copies of the node before the change and two after
it, in turn, 80 short rounds each, three times over. There's no difference to be seen:
the two copies of one differ by as much, and which is ahead changes from run to run.

| The middle round, averaged | Before | After |
|---|---|---|
| A `HELLO` and its answer, half of them within | 13.1 µs | 13.0 µs |
| 99 of 100 within | 18.8 µs | 18.9 µs |
| Answered a second, one at a time | 73,700 | 73,600 |
| The reader's time for a dropped packet | 2.40 µs | 2.41 µs |

Tests check that neither way allocates. With the option, the default queue keeps up with
about 80,000 lines a second; in a flood beyond that lines are missing, and it's said how
many. `--request-log-queue` makes it longer.

### Taking care

- **It can fill a disk,** as anyone's packets are logged, dropped ones too. The request
  log otherwise never lets strangers write to it. So the node warns as it starts, as it
  does for `--debug`. The log's most size and age (`--request-log-max-size`) hold, and
  start a new file: at 1 GiB with the option, if no size is given, as the usual 1 MiB is
  a second or two of load.
- **It has peers' addresses.** A log of a public node isn't to be put in this
  repository.
- It's refused together with `--disable-request-log`.

## Blocks without proofs

**[done]** `--no-proofs`, a debug option to take blocks without checking their proofs
(`src/dev.rs`). The reference has one too, with one difference: here it's **only in
`dev` builds and only on the dev network.** The reference takes it in any build and on
any network, so one option by mistake makes a node follow a chain that spends coins
without their keys.

- **Taking a block:** all but the proof is checked: its layout, its header, its work, how
  far it says the chain has come, and the state after it. The proof may be any bytes.
- **Mining a block:** no proof is made, so mining takes no gigabytes. Bytes of a real one's
  size (419 KB) are put in its place, so blocks are as large as they will be.
- **How often:** proving takes most of a block's time, so without it blocks would be mined
  as fast as they can be sent. So one is mined no sooner than 10 s after the last, or
  `--debug-block-every <time>`.
- **What it doesn't show:** checking a real proof takes about 4 ms a block.

The node warns as it starts. This takes the place of the second dev network that was
planned for large blocks. The full sync test keeps to real proofs, and doesn't use the
option.

**A large state** is there already: `--debug-fill-outputs 180000000`.

## The replay tool

**[done]** A program apart from the node, that sends a log's traffic to it. It's a
project of its own, in `etc/loadtest`, so nothing of it is in the node:

```
cd etc/loadtest
cargo build --release
target/release/replay 127.0.0.1:62095 mempool.log
```

- **Each address in a log is a host,** with a UDP socket of its own, up to the 256 a node
  has room for. The same address in two logs is two hosts.
- **Packets are sent when the log says,** counted from its first line, whether or not the
  node has answered those before. So a slow node isn't given less to do.
- **Several logs run at once.** `--speed 2` sends them twice as fast.
- **A log is text.** `grep` takes out one host or one kind of packet, and `cat` and `sort`
  join logs.

It uses the node's own code for reading and writing packets. A mistake in that code
wouldn't show here. The packet tests are for that.

It sends only to a node that's on this machine or a private network, as a log is a flood
to anyone else.

### What it changes

**[done]** A few things can't be sent as they were logged, so the tool has hooks for
them, and no more than these:

1. **Connecting, and staying connected.** Each side makes a random number for each
   connection, which later packets carry. The tool shakes hands itself, and puts the
   node's new number in place of the logged one. It also answers the node's `PING`s, and
   sends those that are its to send: which side does depends on the numbers.
2. **Answering the node.** It asks for blocks, transactions, leaves and files in its own
   order, with new request numbers. The tool puts together what the log's hosts sent, and
   answers from that, whichever host it came from. Those packets aren't sent at their
   logged times, but at the rate the node asks for. Headers from before the log began are
   in no log: the tool asks the node itself for them.
3. **Not asking too soon.** A host asks for a block after the node tells of it. So the
   request is sent as long after the telling as it was in the log, even if the node is
   slower than the one that was logged. How many waited, and the longest, is reported.
   (Sent at once instead, all that waited for a block would come together, and make the
   node look slow.)
4. **Rates.** With `--speed 4`, what a host asks for is asked for at 4 times the rate.
5. **Tips it can't back.** A tip whose block the log doesn't have isn't told of, such as
   one of a branch that lost before the logged node fetched it. The node would wait a
   minute for that block, with nobody to give it. How many is reported.
6. **No more asks at once than a node has out.** A host has at most 3 for blocks and
   headers, and 64 for units of the state, leaves and files. Those past it wait until one
   is answered, or given up after a minute. The node under test keeps no more of a host's.
   A node would ask again for what's dropped, and the tool doesn't. It matters if the node
   is slower than the one that was logged, and then tells of much at once. How many waited,
   and the longest, is reported.

A dropped or false packet is sent as it was logged: it's part of the test.

### Where the node begins

A log only makes sense to a node that has the chain it began with. So a log can say in
its first line what the node is started with, and the tool prints it:

```
# tabminer --network dev --no-proofs --debug-fill-outputs 2000000
```

Or, for one recorded on a running node, a copy of the data directory is made before
recording. The tool doesn't start the node: a script does, also for CI.

The node under test is started with `--no-mine --no-wallet --seed none
--max-outbound-peers 0`. A log has the addresses of real nodes in it, as peers tell of
them. Without the last option the node would connect to them, and send them traffic.

### What it reports

**[done]** For each kind of request, and below it the same from the log itself, if that has
answers (a made one doesn't):

- how many, and how long until the first part and until the last: half of them, 99 of
  100, and the longest;
- **the longest wait of all**, which is how long the node was busy with something else;
- how long from a transaction first being told of to the node passing it on, and how many
  it didn't pass on;
- the same of files, from when a host first told of having one;
- if the log ends with a host that connects after the last transaction, what the node then
  had, by what it told that host, and what it was to have;
- requests never answered, those answered only in part, and answers that weren't right;
- how long from a block's last part arriving to the node telling of it, and until the
  first eight hosts have it;
- connections the node ended;
- packets the system dropped, as the node or the tool didn't take them in fast enough
  (Linux says how many);
- **the node's memory:** the most it had at once since it was started, and what it had as
  the log began and at its end. It's what's in the machine's memory (resident), as Linux
  has it for a node on the same machine. What the system keeps of the node's files isn't
  part of it;
- how late the tool itself was in sending, at the most. The two share a machine, so a
  slow tool isn't to be taken for a slow node.

The tool fails, so CI can run it, if an answer wasn't the log's, or the node doesn't come
to the log's last tip, or what it had at the end wasn't what it was to have. And over any
limit that's given:

| Option | Fails if |
|---|---|
| `--longest-wait 50ms` | an answer took longer to begin |
| `--small-wait 20ms` | the same, of all but blocks, headers, state, leaves and files, which are given to a few at a time |
| `--block-told 2s` | a block took longer to be passed on |
| `--tx-told 1s` | a transaction did |
| `--file-told 5s` | a file did, or a part of a block's leaves |
| `--lost 0` | more transactions than this weren't passed on, or more files and parts of leaves (0 if not given) |
| `--unanswered 0` | more requests than this weren't answered whole |
| `--ended 0` | the node ended more connections |
| `--grown 8` | the node had more memory than it began with, by more than 8 MB: it's to take what it needs as it starts |

In a recorded log one host alone may tell of a payment. If a packet of it is lost, so is
the payment, as nobody else is asked. That's what `--lost` is for. In a made log three
tell.

With `--save numbers`, how long things took and the most memory it had are also written
to a file, for `compare`: if nothing was wrong, but that it may have been slow.

With `--waits file`, how long each request waited is, a line each, with when it was sent:
to see whether the slow ones came together, and what the node did then.

It's over when the node has the last tip and all is answered and passed on, or when
nothing new has come for 10 s.

## Where logs come from

**Recorded.** Any node with the option. A few nodes of ours on the dev network, with
`--no-proofs`, mine and pay each other quickly, and that's a first log.

The node that records does neither: it only passes on what the others make. Of what a
node serves, its log has the headers alone, so a block or a payment of its own would be
missing, and the node under test could take no block after it.

**Made.** No network of ours has 256 peers or 30 transactions a second. So `make`, beside
`replay` in `etc/loadtest`, writes logs in the same format. Each scenario is a function
of its own, with options, in `src/scenario.rs`. The same options and seed make the same
log, so logs aren't kept in the repository: they're made when needed.

### A full pool, while blocks come

**[done]** `make mempool` is a steady load of payments, with blocks that take a few of
them:

```
target/release/make mempool --rate 30 --for 3m --signatures kept.sigs mempool.log
```

1. **Coins.** The first two blocks come before the load. The second splits the first's
   reward into a coin for each payment.
2. **Payments** come at an even rate, 30 a second if not told otherwise. Each is told of
   by half of the hosts, 120: of two nodes that are connected, whichever has it first
   tells the other. One has it first, and the node takes it from that one; the others
   follow within 2 s, each telling every quarter second of all that's new to it, as nodes
   do. 15 more ask for it, once the node has told them of it. (A node dials 16 of 240, so
   about as many ask a well-connected one.)
3. **Blocks** come every 15 s, each with its reward and 8 of the payments that have
   waited longest. 24 hosts ask for each. Payments come far faster than blocks can take
   them, so the pool only grows, as it's to do under this load.
4. **At the end one more host connects.** The node tells it of every transaction it has.
   That has to be all the payments but the mined ones: none lost, and none kept that a
   block has. (But for the last block's: a node that's still applying it has those too.)

| Option | |
|---|---|
| `--rate 30` | payments a second |
| `--for 3m` | how long they come for |
| `--blocks-every 15s` | how often a block comes |
| `--mined 8` | payments in each block; 0 is a reward alone |
| `--reorg 0` | how many blocks [a reorg](#a-long-reorg) undoes |
| `--outputs 0` | how many outputs the chain begins with: the size of the state |
| `--hosts 240` | how many are connected |
| `--files 0` | new files of 1 MiB that each block names, up to 15 |
| `--stamps 0` | new stamps that each block has, up to 28,326 |
| `--costly 0` | transactions that cost a node much to refuse, for [hostile hosts](#hostile-hosts) |
| `--seed 1` | another one makes another log |
| `--signatures kept.sigs` | signatures are kept in this file, and used again |

- **Signing is most of the work:** 250 ms a payment. Three minutes at 30 a second is
  5,400 payments, or 22 minutes of one processor. With `--signatures` that's once.
- **Blocks need no proof or signatures.** They have only what they spend and make, and the
  node runs with `--no-proofs`.
- **Size:** a minute at 30 a second is 39 MB of log.
- **What it doesn't show** is how long the node stops for a full block, as these blocks
  are nearly empty. That's what the next one is for.

### The same, with full blocks

**[done]** `make blocks` is the same load of payments, but each block is as full as one
may be: 2 MB, with about 25,400 outputs spent and as many made, or 10,160 payments of 2.5
inputs and 2.5 outputs. (Until 2026-12-31, with a memo of 4 bytes, 31,500 and 12,600.) A
block comes every 30 s if not told otherwise.

```
target/release/make blocks --for 3m --signatures kept.sigs blocks.log
```

- **The state is large:** the chain begins with 2 million outputs, or as many as
  `--outputs` says, and each block spends some from all over it. The node is started with
  the same number (`--debug-fill-outputs`), as the log's first line says.
- **They aren't proven or signed.** A real proof of so large a block takes far too long to
  make for a test. What fills the block needs no signatures either, as a block doesn't
  have them. The node checks all else, and has the whole block to apply, which is what's
  measured. Real proofs are made and checked in the node's own tests, as before.
- **A state too large for memory:** `--outputs 180000000`, about what Bitcoin has, takes
  11 GB of disk for the node, and as much before that to make the log. `run.sh --memory 3G`
  holds the node to so much memory, with what the system keeps of its files. Else a machine
  with room to spare keeps all of the state in memory, and nothing's shown.

### Files and stamps with the blocks

**[done]** `--files 15` and `--stamps 28326`, with either of the two: what nodes [fetch by
default](aux-leaves.md#followed-by-default), all of it new in each block. These are the
most nodes take, and so the worst a miner can do.

```
target/release/make blocks --files 15 --stamps 28326 --signatures kept.sigs files.log
```

- **Files** are 1 MiB each, one at each of the places from (4, 0) to (4, 14).
- **Stamps** are under (4, 15), laid out as the node's own miner does. 28,326 of them and
  the hashes above them are 1 MiB. With both, a block's leaves are asked for in 31 parts:
  the first, one for each file's place, and 15 for the stamps.

- **Every host follows what nodes do by default,** so the node tells each of them what it
  has.
- **8 hosts have a block's files and stamps** as it comes, and tell the node so. It takes
  them from those once it has applied the block.
- **Each part of each file, and of the stamps, is asked for by 24 hosts,** as each block
  is, once the node has told them of it. So for each block it sends 384 MiB of those.
- All else is as in the log without, so the two can be compared. Each block adds 37 MB to
  the log.

### A long reorg

**[done]** `--reorg 30`, with either of the two: a longer chain comes, and the node has to
undo 30 blocks and take 45 others, while payments go on as ever.

```
target/release/make blocks --reorg 30 --for 8m --signatures kept.sigs reorg.log
```

1. **10 s after the first payment** 30 blocks come at once. 8 hosts tell of the last, and
   have them all: the node is that far behind, and takes them.
2. **93 s later** a chain of 45 comes that goes on from before those 30. So the node has
   3 s for each block before, and one more: too few would only mean that fewer are undone,
   and `run.sh` fails then.
3. **Blocks by themselves** come every 30 s from then on, and go on from the longer chain:
   the first while the node is still going over to it. Only these have files and stamps.
4. **Of the payments in the 30 blocks** every other one is in the 45. The rest have to be
   among those the node has at the end: undone, they wait again.
5. **Hosts behind:** 4 take both chains from the node, a block every 2 s each, about as
   fast as one goes at the pace they ask for. As nodes that are behind, they ask for no
   other block meanwhile, nor for files.

**New nodes sync meanwhile** (`run.sh --reorg`): two real ones, which have only the first
state's root. They take the headers, the state and the blocks from the node under load, and
have to come to its tip. The node's sync points are 25 blocks apart for that, not 144. They
can't be closer: a node that's two of them behind takes a state and not the blocks, and the
one under load is to take the blocks. So the new nodes take the state once the chain has 50,
which is soon after the reorg, and the load goes on meanwhile.

### Hostile hosts

**[done, 2027-01-02]** `replay --hostile all`, with any log: beside the log's hosts come
others that cost the node as much as they can. They have nothing to do with the log's, so
the report shows what honest peers notice of them. The limits are the same as without.

```
target/release/make blocks --hosts 200 --costly 64 --signatures kept.sigs blocks.log
target/release/replay --hostile all 127.0.0.1:62095 blocks.log
```

The log's hosts are 200 then, not 240, as a node has room for 256. Each kind has hosts of
its own (`--hostile costly,slow` has only those):

| Kind | Hosts | Does |
|---|---|---|
| `strangers` | 4 | never connects: introductions, asks and garbage, 5,000 packets a second together (`--flood`) |
| `flood` | 4 | connects, and sends every kind of message that it has no use for, as many |
| `costly` | 4 | gives transactions of 128 KiB that are signed, and spend 4,158 outputs, the last of which isn't what it says: so the node looks them all up, and then refuses it. Again and again |
| `unsigned` | 2 | gives the same with a false signature; it's banned, and comes again as another |
| `withheld` | 10 | is the first to tell of each payment, and never gives one |
| `blocks` | 4 | is the first to tell of each block: half of them give false parts of it, are banned and come again; the others give nothing |
| `leaves` | 4 | the same with each block's leaves and files |
| `greedy` | 4 | asks for as much as a host may, five times a second: blocks, leaves and the state |
| `slow` | 2 | asks for as much, to be sent a byte a second |

- **They have the log,** so they know of each block and payment before the node does. They
  tell of it 50 ms before the first of the log's hosts.
- **The costly transactions** are made and signed with the log (`make --costly 64`), as
  only their owner can have the node look them up.
- **If a kind did nothing to the node, it fails:** if it never asked them for anything, say.
  Then nothing was tested.
- **For those that ask for the state,** `run.sh` has the node keep one every 3 blocks.

`run.sh --hostile` is full blocks with all of them.

### Others

**[proposed]** Each is for one thing:

| Scenario | Has |
|---|---|
| Larger files | More than 1 MiB each, as an operator may ask for |
| Peers | Hosts coming, going, and vanishing |
| Steady | Three hosts that each ask for one small part, 50 times a second: their longest wait is anyone's |

At capacity is all of them at once. To find what's to blame, one is left out.

## In CI

**[done]** `etc/loadtest/run.sh` does all of it: builds the node and the tools, makes the
log, starts a node, sends it the log and says how it went. CI runs the same script, so
what fails there can be run here.

| When | What | Fails if |
|---|---|---|
| Every push (`ci.yml`, "full pool") | two minutes of `make mempool` | a payment is lost, an answer is wrong, the pool isn't what it was to be, a connection is ended, or a limit in `run.sh` is passed |
| Every push (`ci.yml`, "full blocks") | two minutes of `make blocks`, on a state of 2 million outputs, each block with 15 files and a full slot of stamps (`run.sh --full-blocks`) | the same, with limits of its own |
| Every push (`ci.yml`, "hostile hosts") | a minute of that, beside [hostile hosts](#hostile-hosts) of every kind (`run.sh --hostile --for 1m`) | the same; or a kind did nothing to the node |
| Every night (`scale.yml`, "full blocks, a large state") | ten minutes of the same on a state of 180 million outputs, by a node with 3 GB of memory (`run.sh --full-blocks --outputs 180000000 --memory 3G --for 10m`) | the same |
| Every night (`scale.yml`, "hostile hosts, a large state") | ten minutes of the same, beside hostile hosts (`run.sh --hostile --outputs 180000000 --memory 3G --for 10m`) | the same |
| Every night (`scale.yml`, "a long reorg") | a reorg that undoes 30 full blocks for 45 others, on a state of 10 million outputs, with two new nodes that sync meanwhile (`run.sh --reorg 30 --outputs 10000000`) | the same; or the reorg takes over 5 minutes, or didn't undo 30 blocks; or a new node doesn't come to the same tip |
| Every night (`scale.yml`, "full pool") | five minutes, twice each at today's node and at the one of a week ago, in turn | that, or today's is clearly slower or has clearly more memory |

- **The limits** are in `run.sh`, above what's measured now: 3 s for the longest wait,
  which is about 1.3 s. They're to be tightened as the node gets better. They only catch
  what's very wrong, as runners differ too much for more.
- **What's small is answered within 250 ms,** a payment or a ping, whatever else goes on:
  the limit that [threads](threads.md#what-passes) asks for on shared machines. On CI's
  it took 12 to 15 ms at the longest in each of eight runs before the limit was set.
- **With full blocks** a node has to tell of a block within 2 s: it does in 0.15 s, and
  took over 2 s when it applied a block first. A payment has to be passed on within 4 s,
  as one that's lost on the way is asked for again only after 2 s. The longest wait may
  be 15 s: that's a host waiting for its turn at a new block or a file, 8 at a time. A
  file or a part of the stamps has to be passed on within 10 s of a host having it.
- **Clearly slower** is half as long again, and a tenth of a second longer. Both nodes run
  on the same machine, and of each one's two runs the better counts. `replay --save` keeps
  the numbers and `compare` compares them.
- **Clearly more memory** is a fifth more at its peak. It hardly differs from run to run,
  as the node takes nearly all it needs when it starts.
- **An older node may not do all it's asked,** if the rules or the packets have changed
  since, or it has faults that are now mended. Then the run says so, and nothing is
  compared: a node that does less may well be quicker. `--against <commit>` compares with
  another, here or by running the workflow by hand.
- **Signatures are kept** from run to run, in GitHub's cache. Both jobs use the same ones,
  as a longer log begins with the payments of a shorter one. Without them, signing takes
  about 15 minutes of one processor for a push, and 38 for a night.
- **What was measured** is in each run's summary, and kept with it.

## What it found

**A node with 240 peers couldn't pass payments on.** It serves 8 hosts at a time. A host
that had been sent all it asked for kept its turn a second more, in case it asked for what
follows. For payments, which take a millisecond to send, it meant about 8 hosts a second.

First, no turn was kept after a payment. But the 8 were of all that a node sends, so
payments still waited while a new block went out. Now it's 8 for each block, each payment
and each file, and nobody's turn is kept: a host that asks for more of the same within a
second is first in line instead. One minute at 30 a second, 240 hosts:

| Asks for payments (`GET_TX`) | At first | No turn kept after a payment | 8 for each thing |
|---|---|---|---|
| Half began to be answered within | 31.5 s | 0.17 ms | 0.14 ms |
| 99 of 100 within | 56.9 s | 1.14 s | 9.5 ms |
| The longest | 59.5 s | 1.53 s | 63 to 73 ms |
| Not answered, of 27,000 | 4,426 | 0 | 0 |

| Asks for a block (`GET_BLOCK`), by 24 hosts | | | |
|---|---|---|---|
| Half began to be answered within | | 1.08 s | 0.45 s |
| The longest | | 5.30 s | 1.21 s |

**What's left is a block being applied.** Every wait of more than 20 ms was while the node
took a block in, which took it about 60 ms with a few payments in it.

**With a full block it's 2 s, and all that a node does waits for that.** The same minute
of payments, with two full blocks in it (`make blocks`, 2 million outputs):

| | Nearly empty blocks | Full blocks |
|---|---|---|
| A payment asked for, half began to be answered within | 0.15 ms | 0.15 ms |
| 99 of 100 within | 9.7 ms | 17 ms |
| The longest | 72 ms | 2.05 s |
| Packets lost, as the node didn't take them in | 0 | 183 |
| The node's memory at its peak | 252 MB | 253 MB |

These 2 s are with the whole state in the system's memory, on a fast disk. With 180 million
outputs that don't fit there, a full block takes 5 to 8 s. That nothing waits for it is
what the [threads](threads.md) are for.

**[2026-12-30] Neither payments nor blocks wait for a full block to be applied.** Serving,
the mempool and applying blocks each have a thread of their own since. The same minute,
with full blocks:

| | One thread for all | Serving apart | The mempool too | Applying blocks too |
|---|---|---|---|---|
| A payment asked for, 99 of 100 within | 17 ms | 10 ms | 6 ms | 6 ms |
| The longest | 2.05 s | 36 to 45 ms | 19 to 20 ms | 13 to 18 ms |
| A payment sent to the node and passed on, 99 of 100 within | | 1.54 to 1.62 s | 0.25 s | 0.25 s |
| All | | 2.08 to 3.51 s | 0.25 s; 2.07 s in one run of two | 0.25 to 0.27 s |
| A block sent to the node and told of, all within | | | 2.1 to 2.35 s | 0.06 to 0.14 s |
| Packets lost, as the node didn't take them in | 183 | 30 to 377 | 375 to 437 | 123 to 621 |
| The node's memory at its peak | 253 MB | 259 MB | 267 MB | 269 MB |

(The time to a block being told of is from when the last of its parts was first sent to
the node. Half are told of within 2 to 12 ms of that. The longest had parts that were lost
on the way, and so were asked for again.)

What's left: the packets lost, while a block's parts come from many peers at once. In the
run with the 2.07 s, an answer the node waited for never reached it, most likely one of
those, and it asks again only after 2 s.

**[2026-12-31] Nothing waits for files either, now.** Two minutes of payments at 30 a
second, with full blocks that each name 15 new files of 1 MiB, the most there can be,
beside the same without files. And both with a block every 10 s instead of 30, which is
three times as much. (A laptop; two runs of each, but for the third, one.)

| | Every 30 s | With files | Every 10 s | With files |
|---|---|---|---|---|
| A payment asked for, 99 of 100 within | 5 ms | 5 ms | 5 ms | 5 ms |
| The longest, of 54,000 | 12 to 13 ms | 12 to 30 ms | 16 ms | 16 ms |
| A payment sent to the node and passed on, all within | 0.25 s | 0.25 s | 0.25 s | 0.26 to 0.29 s |
| A block sent to the node and told of, all within | 12 to 16 ms | 12 to 13 ms | 12 ms | 11 to 12 ms |
| A full block applied, half within | 0.35 to 0.50 s | 0.39 to 0.50 s | 0.39 s | 0.38 s |
| The longest | 0.49 to 0.66 s | 0.52 to 0.66 s | 0.46 s | 0.47 to 0.49 s |
| A file that a host has, passed on, all within | | 1.3 to 1.4 s | | 1.3 s |
| The node's time on a processor | 13 to 14 s | 21 to 22 s | 23 s | 45 to 46 s |
| The node's memory at its peak | 292 MB | 292 MB | 292 MB | 293 MB |

At first it wasn't so: in four of nine runs with files, some payments asked for waited
85 ms and more, up to 235 ms. The serving thread sent all that was due before it
looked at what was asked meanwhile. With 15 files for 8 hosts each, that was up to 50 ms of
sending, and two or three of those in a row. Now it
[sends only so much at a time](protocol.md#serving). With a block and its files every 5 s,
the longest wait was 11 to 13 ms in all four runs, where it was 114 and 78 ms in two of
four.

A file waits for its turn as a block does, 8 hosts at a time: half of what was asked of
files began to come within 1.6 s, and all within 7.2 s. A real node would ask the others
that have it too.

**[2026-12-31] Nor for stamps.** One minute, with a full block every 10 s, without and with
15 files and 28,326 stamps in each. (A laptop; two runs of each.)

| | Without | With both |
|---|---|---|
| A payment asked for, 99 of 100 within | 5 ms | 5 ms |
| The longest, of 27,000 | 11 ms | 12 to 14 ms |
| A payment sent to the node and passed on, all within | 0.25 s | 0.25 s |
| A block sent to the node and told of, all within | 12 ms | 12 to 16 ms |
| A full block applied, half within | 0.37 to 0.40 s | 0.39 to 0.40 s |
| The longest | 0.39 to 0.46 s | 0.42 to 0.45 s |
| All of a block's stamps here, after it's applied | | 0.16 to 0.23 s |
| A file that a host has, passed on, all within | | 1.1 to 1.2 s |
| A part of the stamps, the same | | 0.9 s |
| The node's time on a processor | 12 s | 25 to 26 s |
| The node's memory at its peak | 280 MB | 283 MB |

It showed a fault, now mended: with stamps beside them, the node took none of the files.
Once a block has more than 2,048 leaves, the first answer of them is 16 hashes, and each
place's 1 MiB was charged for those 512 bytes. So a file that just fitted was skipped
for what others had put in the block. Now a place pays only for what's in it.

**[2027-01-01] A block a little too slow for its turn.** The made hosts ask for a block at
1 MiB a second, so a full one takes 1.9 s of a [turn](protocol.md#serving)'s 2 s. At a
million bytes a second it takes just over 2 s: the first 16 of 24 hosts were cut off with
the last bit missing, and had that only once all had had their turn. Now a host that's
nearly done finishes. (One minute each, a full block every 10 s, in a copy of the tool with
that pace.)

| | Before | Now |
|---|---|---|
| The first host to ask has the block whole, half of the time within | 6.5 s | 2.5 s |
| A host has it whole, from its first ask, half within | 6.0 s | 4.0 s |
| The longest | 6.0 s | 6.0 s |
| Cut off with the last bit missing, of 144 | 96 | none |

**[2027-01-01] A state that isn't in memory is no slower to serve from.** 180 million
outputs, 11 GB, and a node with 3 GB for itself and what the system keeps of its files. Ten
minutes, 30 payments a second, and every 30 s a full block with 15 files and 28,326 stamps.
Beside it, two minutes of the same with 13 GB to spare, so nearly all of the state was in
memory. (A laptop with an SSD; one run of each.)

| | In memory | 3 GB |
|---|---|---|
| A payment asked for, 99 of 100 within | 5 ms | 6 ms |
| The longest | 18 ms, of 54,000 | 16 ms, of 270,000 |
| A payment sent to the node and passed on, all within | 0.25 s | 0.26 s |
| A block sent to the node and told of, all within | 12 ms | 12 ms |
| A full block applied | 0.7 to 0.9 s | 1.2 to 1.7 s |
| A file that a host has, passed on, all within | 1.4 s | 2.3 s |
| Payments waiting at the end, all that were to be | 3,568 | 17,840 |
| The node's memory at its peak | 306 MB | 398 MB |

Not shown: payments that spend outputs from all over the state, so the mempool thread has
to wait for the disk. These spend what the log's first blocks made.

**[2027-01-02] Three things a few hostile hosts could do to all others.** A minute of full
blocks and 30 payments a second from 200 hosts, with [hostile hosts](#hostile-hosts) of one
kind beside them, or of all nine. (A laptop; one run of each.)

| What the others saw | With none | Before | Now |
|---|---|---|---|
| `costly`: a payment passed on, half within | 0.13 s | 2.0 s | 0.13 s |
| all within | 0.25 s | 5.8 s | 0.27 s |
| `withheld`: payments never passed on, of 1,800 | none | 274 | none |
| the others, half within | 0.13 s | 120 s | 0.13 s |
| all within | 0.25 s | 315 s | 0.68 s |
| `leaves`: a file passed on, all within | 2.1 s | 10.8 s | not measured alone |
| All nine: a payment passed on, 99 of 100 within | 0.25 s | | 0.27 s |
| all within | 0.25 s | | 1.0 s |
| A file passed on, all within | 2.1 s | 50 s | 2.8 s |
| A payment asked for, the longest | 15 ms | | 20 ms |

- **Transactions that are slow to refuse.** One of 128 KiB that spends 4,158 outputs takes
  0.15 s to look up. Each was looked up at once, and everybody's payments waited. Now that's
  done [a few at a time](protocol.md#mempool-thread), with other payments between, and no
  more than 10,000 outputs a second.
- **Payments told of, and never given.** Who told first was asked, for 2 s, and again for
  the next one; and as many as there's room for at once. Now those that gave something are
  asked first, and one that gives nothing is soon [passed over](protocol.md#relaying).
- **Files and stamps the same,** and worse: each of the up to 12 things such a host was
  asked for was waited for by itself. It's mended
  [the same way](aux-leaves.md#followed-by-default). (The 50 s are with the first two
  mended.)
- **The rest changed nothing** that the others could see: floods, strangers, false
  signatures, false blocks, and hosts that ask for all they may or take it a byte a second.
  The node had 390 MB of memory throughout, and ended no connection of the others.

## Order of work

1. **[done]** `--verbose-request-log`, with the measurements that it costs nothing when
   off.
2. **[done]** `--no-proofs`, on the dev network.
3. **[done]** `replay`, tried with a log recorded from a few nodes of ours: two that
   mine and pay each other, and one between them that records. A test does all of it in
   CI (`etc/loadtest/tests/replay.rs`): it records, replays to a new node, and that node
   has to come to the same tip.
4. **[done]** `make mempool`, and what `replay` says of transactions. A test makes a small
   one and sends it to a new node, in CI.
5. **[done]** The scenario [in CI](#in-ci).
6. **[done]** `make blocks`. It shows the node [stopping](#what-it-found) for each full
   block: that's the target for [threads](threads.md).
7. **[done]** Files and stamps with the blocks.
8. **[done]** A long reorg, with new nodes that sync meanwhile. A test makes a small one,
   of 2 blocks for 3, in CI.
9. **[done]** [Hostile hosts](#hostile-hosts), beside full blocks.
10. **[proposed]** The others, one at a time.
