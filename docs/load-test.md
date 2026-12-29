# Load testing

Draft, for review. How the node is tested as a server under load: real traffic, as a
log, is sent to a real node. What the node is to stand up to is in
[threads](threads.md#showing-that-it-works-at-scale).

- **[done]**: in the node.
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
`HELLO`. Blocks, transactions, leaves and files go to the chain thread and aren't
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

- The reader, the timer and the chain thread each hold an `Option`, which is `None`. All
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

**[agreed]** A program apart from the node, that sends a log's traffic to it.

```
replay 127.0.0.1:62095 blocks.log transactions.log files.log
```

- **Each address in a log is a host,** with a UDP socket of its own, up to the 256 a node
  has room for. The same address in two logs is two hosts.
- **Packets are sent when the log says,** counted from its first line, whether or not the
  node has answered those before. So a slow node isn't given less to do.
- **Several logs run at once.** `--speed 2` sends them twice as fast.
- **A log is text.** `grep` takes out one host or one kind of packet, and `cat` and `sort`
  join logs.

**[proposed]** It's in this repository, built only with the `dev` feature, and uses the
node's own code for reading and writing packets. A mistake in that code wouldn't show
here. The packet tests are for that.

### What it changes

**[agreed]** A few things can't be sent as they were logged, so the tool has hooks for
them, and no more than these:

**[proposed]**

1. **Connecting.** Each side makes a random number for each connection, which later
   packets carry. The tool shakes hands itself, and puts the node's new number in place
   of the logged one.
2. **Answering the node.** It asks for blocks, transactions, leaves and files in its own
   order, with new request numbers. The tool puts together what the log's hosts sent, and
   answers from that. Those packets aren't sent at their logged times.
3. **Not asking too soon.** A host asks for a block after the node tells of it. If the
   node is slower than the one that was logged, the request waits until it has told of
   it, and the wait is reported.

A dropped or false packet is sent as it was logged: it's part of the test.

### Where the node begins

A log only makes sense to a node that has the chain it began with. So a log says in its
first line what the node is started with, such as:

```
# tabminer --network dev --no-proofs --debug-fill-outputs 2000000
```

Or, for one recorded on a running node, a copy of the data directory is made before
recording. The tool doesn't start the node: a script does, also for CI.

### What it reports

For each kind of request, and beside it the same from the log itself, where it was
recorded:

- how many, and how long until the first part and until the last: half of them, 99 of
  100, and the longest;
- **the longest wait of all**, which is how long the node was busy with something else;
- requests never answered, and answers that weren't right;
- how long from a block's last part arriving to the node telling of it, and until the
  first eight hosts have it;
- connections the node ended.

A limit can be given for any of them (`--longest-wait 50ms`). Over it, the tool fails,
so CI can run it.

## Where logs come from

**Recorded.** Any node with the option. A few nodes of ours on the dev network, with
`--no-proofs`, mine and pay each other quickly, and that's a first log.

**Made.** No network of ours has full blocks, 256 peers or 30 transactions a second. So
the tool also writes logs, in the same format, each for one thing:

| Log | Has |
|---|---|
| `blocks.log` | A full block each minute, told of by 3 hosts and asked for by 24 |
| `reorg.log` | The same, with a reorg of 3, 10 or 100 blocks |
| `transactions.log` | 30 a second told of, each asked for by 15 hosts |
| `files.log` | 1 MiB of stamps a block, and files of 1 to 20 MB |
| `peers.log` | Hosts coming, going, and vanishing |
| `sync.log` | Two new nodes taking the headers and the state |
| `abuse.log` | Floods, garbage, false blocks and transactions |
| `steady.log` | Three hosts that each ask for one small part, 50 times a second: their longest wait is anyone's |

At capacity is all of them at once. To find what's to blame, one is left out.

- **Full blocks need no signatures:** a block has only what it spends and makes, and the
  proof stands for the rest.
- **Transactions do,** as the pool checks them. Signing takes 250 ms each: five minutes at
  30 a second is 9,000, or 37 minutes of one processor. They're kept, and used again.
- **Size:** a full block is 4 MB of log, and five minutes of everything about 150 MB. They
  aren't put in the repository, but made when needed.

## Order of work

1. **[done]** `--verbose-request-log`, with the measurements that it costs nothing when
   off.
2. **[done]** `--no-proofs`, on the dev network.
3. **[proposed]** `replay`, tried with a log recorded from a few nodes of ours.
4. **[proposed]** Made logs: blocks, transactions, steady. Run against today's node,
   they should show it stopping for each block. That's the target for
   [threads](threads.md).
5. **[proposed]** The other logs, one at a time.
