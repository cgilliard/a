# tabminer network protocol

Status: **draft**, 2026-12-20. Written from the design discussion; nothing
here is final until reviewed.

Each decision is marked:

- **Decided**: agreed in discussion.
- **Proposed**: suggested, not yet confirmed.
- **Open**: needs an answer; see [Open questions](#open-questions).

## Goals and constraints

- **Peer-to-peer node** for a blockchain. Blocks are about 2 MB at most
  (1,575,000 bytes of inputs and outputs, the header and the proof besides) and
  carry no transaction data (transactions are validated by provers via
  zk-STARKs). The mempool takes in roughly 75–150 MB of transactions per
  block interval, assumed to be 10 minutes. Most transactions are small; some
  are much larger.
- **No dependencies.** std only; anything else (e.g. Blake3) we write.
- **Hot paths avoid heap allocation and locks**, as the logger already does.
  Any remaining allocation or lock on a hot path is called out explicitly.
- **Precise errors**: every failure maps to a specific `Code`, with
  `UnknownIOError` (keeping the OS error number) as the catch-all.
- **Platforms**: Linux x86-64, arm64 and riscv64 (public nodes), plus macOS
  and Windows in CI (macOS nightly, as its runners are often not to be
  had). All OS-specific code lives in `src/platform.rs`, and
  its functions give the same results on every platform: where an OS reports
  something differently (an error kind, a status code), it's translated there
  into one platform-independent outcome. The translations are plain
  functions, compiled and tested on every platform. Everything else, tests
  included, has no platform conditions, so a platform-specific problem starts
  in `src/platform.rs`.

## Transport

| | | |
|---|---|---|
| Protocol | UDP | **Decided** |
| Address family | IPv4 only. `NodeConfig::listener` is a `SocketAddrV4`; IPv6 addresses are rejected when parsing arguments (`ListenerIsIpv6`), and an IPv4 socket can't receive IPv6 traffic. | **Decided**, implemented |
| Packet size | At most 1,400 bytes of UDP payload. Larger packets are dropped (and logged with `--debug`). | **Decided**, implemented |
| Delivery | Not guaranteed. The receiver asks for what it wants, in parts, and asks again for what didn't come; see [Blocks between nodes](#blocks-between-nodes). | **Decided** |
| Socket receive buffer | 1 MB asked of the OS (`SO_RCVBUF`); a warning in the log if it gives less. It was the OS's default until load tests showed drops. | **Decided** 2026-12-30, implemented |

### Why the receive buffer is 1 MB

The OS keeps the packets that came till the reader comes to them. When the reader is
held up (the processor is busy with something else, say) and more come than there's
room for, the rest are lost. They're asked for again, but that takes time.

Measured on the dev machine (Linux x86-64, loopback, 2026-12-30), with a miner on 8 of
its 12 cores: a new node syncs a year of headers and then 144 blocks of 419 KB, about
75 MB in all.

| Asked of the OS | Syncs that lost packets | The most lost in one | The slowest sync |
|---|---|---|---|
| Nothing: it keeps 212,992 bytes | 15 of 16 | 40,674 | 13.1 s |
| 256 KB | 2 of 6 | 303 | 3.0 s |
| 512 KB | 0 of 6 | 0 | 2.7 s |
| **1 MB** | 0 of 16 | 0 | 5.4 s |
| 4 MB | 0 of 6 | 0 | 4.2 s |

(Most took 2.5 s. The slower ones that lost nothing were most likely short of the
processor.) Asking a peer for shorter bursts, of 64, 32 or 16 packets rather than the
128 there may be, didn't help: packets were lost in 28 of 30 syncs.

- Linux keeps 212,992 bytes if not asked: **92** packets of 1,400 bytes, or **221** small
  ones, as it counts about 1 KB for each packet besides. It doubles what it's asked
  for, to make up for that.
- **There's a limit.** Linux's is `net.core.rmem_max`: 4 MB in new kernels (it's so in the
  documentation of 6.18), 212,992 bytes in older ones. With less than it asks for, a
  node works as well, but loses more when much comes at once, and asks for that again.
  That does for a node at home, so nothing is said of it. How to raise the limit for a
  busier one is in [busy nodes](busy-nodes.md).
- A reader that never pauses keeps up with about **330,000 packets/s**.
- On Linux, what a socket lost is in `/proc/net/udp`.

It's `platform::keep_unread`: std has no call for it, so it's one of the few places with
`unsafe`.

## Packet format

### Header (22 bytes)

| Offset | Size | Field | Notes |
|---:|---:|---|---|
| 0 | 1 | `version` | Always `1` until release; see [Versioning](#versioning-pre-release). |
| 1 | 1 | `type` | See [Message types](#message-types). |
| 2 | 16 | `id` | Random, chosen by the sender for each message. |
| 18 | 2 | `seq` | This fragment's index, `0..count`. |
| 20 | 2 | `count` | Total fragments in the message, `1..=65,535`. |
| 22 | ≤ 1,378 | payload | |

- **Decided**: fields and sizes.
- **Proposed**: big-endian byte order. The header code uses big-endian
  already; switching would be a two-line change.
- **Proposed**: every fragment except the last carries exactly 1,378 bytes,
  so fragment `seq` always starts at byte `seq × 1,378` of the message. This
  lets a worker write fragments straight to their final position, in any
  order.

### Versioning (pre-release)

**Decided.** `version` stays `1` for as long as tabminer is pre-release, even
when the protocol changes.

- **No migration or compatibility code.** When the protocol changes, every
  node in the test network is upgraded and the network is restarted. Nodes
  never need to talk to older or newer versions, so the codebase carries no
  version negotiation or support for old formats.
- The reader still drops any packet whose `version` isn't `1`: a one-byte
  check that rejects garbage early.
- The field only starts to mean something at release, if a later protocol
  change ever has to coexist with deployed nodes.

### The ID

**Decided.** A 128-bit random number chosen by the sender for each message.

- Collisions don't happen at 128 bits, so the ID alone identifies a message.
  The reader doesn't need to know which peer a message belongs to.
- It says nothing about content. Which block or transaction a message holds
  is in the payload's own headers, not here.
- Only the sender and receiver know it, so attackers who can't see the
  traffic can't inject fragments into a transfer. (Attackers who can see it
  are covered under [Security](#security-model).)
- It must be **unpredictable, not just unique**: the protection above relies
  on attackers being unable to guess it. A counter, or a generator an attacker
  could predict, would break it. That matters doubly for HELLO, whose ID is
  also the handshake's challenge. IDs come from our own generator; see
  [Random numbers](#random-numbers).

### Random numbers

**Decided, implemented** (`src/rand.rs`). Our own CSPRNG built on Blake3,
using the OS only as an entropy source for seeding (std has no random number
API).

- **Seeding:** 32 bytes from the OS when a generator is created:
  `/dev/urandom` on Unix (plain `std::fs`, no `unsafe`), `BCryptGenRandom`
  on Windows. If the OS can't provide entropy, `Rng::new` fails with a precise
  error (`EntropySourceNotFound`, `EntropySourcePermissionDenied`, or
  `EntropySourceFailed` with the Windows status); it never runs unseeded. The
  first key is `derive_key("tabminer 2026-12-21 rand seed", seed)`.
- **Output:** each refill is 512 bytes of Blake3 keyed output. The first 32
  become the next key (**fast key erasure**: the key that produced them is
  overwritten), and the other 480 are handed out, zeroed in the buffer as they
  go. Reading the generator's memory later can't reveal output already handed
  out. The erasure is best effort, since Rust doesn't guarantee that copies
  the compiler makes along the way are cleared.
- **Cost:** the OS is touched once (`open`, a 32-byte `read`, `close` of
  `/dev/urandom`). After that, about 41 ns per 16-byte ID and 22 ns per `u64`
  on the dev machine, with no system calls and no allocation.
- **One generator per thread that needs one** (e.g. the reader has its own),
  so no locks. `Rng` is deliberately not `Clone`, since two copies would
  produce the same output.

### Size limits

The largest possible message is 65,535 × 1,378 bytes, about 90 MB. Each type
also has its own maximum `count`, which the reader enforces without keeping
any state:

| Type | Maximum size | Maximum `count` |
|---|---|---|
| Block | 2,015,991 B (`block_bytes::MOST`): the header 236, the counts of inputs (3), outputs, operations on names and secrets shown (2 each), all of those 1,575,000, the proof 440,746 | ⌈max / 1,378⌉: **1,463** for 2,015,991 |
| Transaction | 131,072 B (the relay rule) | ⌈max / 1,378⌉: **96** |
| Single-packet messages | 1,378 B | 1 |

## Message types

**Proposed** initial set:

| Value | Type | Packets | Handled by | Purpose |
|---:|---|---|---|---|
| 1 | `PING` | 1, exactly 30 bytes | Timer thread sends; reader replies with `PONG` or `RESET` | Every 25 seconds, from the side of each connected pair with the smaller challenge, and from the other side as a probe when one is overdue; see [Liveness](#liveness-ping-and-pong). Carries the receiver's challenge as its ID, then an 8-byte random nonce. Answered with a `PONG` for connected peers, a `RESET` for addresses we have no entry for. *(Implemented.)* |
| 2 | `PONG` | 1, exactly 30 bytes | Reader | Reply to `PING`, repeating its ID and nonce: the same size, so never bigger. The pinger records its round trip. *(Implemented.)* |
| 3 | `HELLO` | 1, exactly 38 bytes | Reader answers; timer thread sends introductions | Introduce yourself and prove your address is real; see [Connecting](#connecting-hello). *(Implemented.)* |
| 4 | `GET_PEERS` | 1, exactly 1,400 bytes (padded) | Timer thread sends; reader replies with `PEERS` | Ask a connected peer for addresses of other peers, carrying its challenge: per outbound connection, sent again every 5 seconds while no `PEERS` comes, 3 times at most; answered up to 3 times per connection. See [Peer exchange](#peer-exchange-get_peers--peers). *(Implemented.)* |
| 5 | `PEERS` | 1, at most 1,400 bytes | Reader | Up to 228 addresses, answering a `GET_PEERS` and repeating its ID, and the address the `GET_PEERS` came from. *(Implemented.)* |
| 6 | `BLOCK_FRAGMENT` | 1..1,463 | The asker | A part of a block, answering a `GET_BLOCK`; see [Blocks between nodes](#blocks-between-nodes). *(Decided.)* |
| 7 | `TX_FRAGMENT` | 1..96 | The asker | A part of a transaction, answering a `GET_TX`; see [Transactions between nodes](#transactions-between-nodes). *(Proposed.)* |
| 8 | `RESET` | 1 | Reader sends and handles | "I don't know you": the reply to a `PING` or a `TIP` from an address we have no entry for (or to the final HELLO of a stranger we have no room for), header only (22 bytes), repeating the ID of what it answers; see [Liveness](#liveness-ping-and-pong). *(Implemented.)* |
| 9 | `ANNOUNCE` | 1, at most 84 bytes | Timer thread sends; reader handles | Up to 10 addresses passed on unasked, carrying the receiver's challenge; no reply. See [Address gossip](#address-gossip-announce). *(Implemented.)* |
| 10 | `TIP` | 1, 302 to 1,382 bytes | Sent to each connected peer | The sender's last header, its block's length, the next output's position after it, its chain's work (rounded) and the hashes of the block's sections, carrying the receiver's challenge. *(Decided.)* |
| 11 | `GET_BLOCK` | 1, 85 to 145 bytes | The asker sends; the responder sends the parts | Asks for runs of parts of a block, carrying the responder's challenge and the pace to send at. *(Decided.)* |
| 12 | `NO_BLOCK` | 1, exactly 22 bytes | The responder | "I don't have that block", repeating the `GET_BLOCK`'s ID; or "I'm not on that chain", repeating the `GET_HEADERS`'; or "I don't serve that point" (`NO_STATE`), repeating the `GET_STATE`'s; or "I don't hold that", repeating a `GET_LEAVES`' or `GET_FILE`'s. *(Decided.)* |
| 13 | `GET_HEADERS` | 1, 85 to 145 bytes | The asker sends; the responder sends `HEADERS` | Asks for runs of parts of a batch of 2,048 headers of the chain to a tip, laid out as `GET_BLOCK` is; see [Header sync](#header-sync). *(Decided.)* |
| 14 | `HEADERS` | 1..410 | The asker | A part of a batch: 5 whole headers (the last part fewer), answering a `GET_HEADERS`. *(Decided.)* |
| 15 | `GET_STATE` | 1, 99 to 159 bytes | The asker sends; the responder sends `STATE` | Asks for runs of parts of a unit of the state at a sync point, laid out as `GET_BLOCK` is but for the unit's tree, height and index in place of the height; see [State download](#state-download). *(Implemented: served.)* |
| 16 | `STATE` | 1..93 | The asker | A part of a unit of the state, as `BLOCK_FRAGMENT` is of a block, answering a `GET_STATE`. *(Implemented: sent.)* |
| 17 | `GOODBYE` | 1, exactly 22 bytes | Timer thread sends; reader handles | "Goodbye": the sender dropped the connection on purpose (it let go of a seed, or banned the receiver), carrying the receiver's challenge. Never answered; see [Liveness](#liveness-ping-and-pong). *(Implemented.)* |
| 18 | `HAVE` | 1, at most 1,390 bytes | Mempool thread | Up to 38 ids of transactions in the sender's pool, with their lengths, carrying the receiver's challenge. *(Proposed.)* |
| 19 | `GET_TX` | 1, 85 to 145 bytes | The asker sends; the responder sends `TX_FRAGMENT`s | Asks for runs of parts of a transaction, laid out as `GET_BLOCK` is. *(Proposed.)* |
| 20 | `GET_LEAVES` | 1, 86 to 146 bytes | The asker sends, for a fetch the operator asked for (`aux get`), and for each block under the follow rules, that for stamps among them; the responder sends `LEAVES` | Asks for runs of parts of the answer for a position of a block's aux tree, laid out as `GET_BLOCK` is but for the position's depth (1) and index (4, little-endian) in place of the height. Not of the chain's rules; see [Aux leaves](aux-leaves.md). *(Implemented.)* |
| 21 | `LEAVES` | 1..93 | The asker | A part of the answer, as `STATE` is of a unit: up to 2,048 leaves, or 16 hashes and up to 8 leaves above them, checked whole against the hash the asker holds. *(Implemented.)* |
| 23 | `FOLLOWS` | 1, 23 to 143 bytes | Network thread: sent once connected, if the node follows anything, and to every peer whenever its rules change | The subtrees of blocks' aux trees the sender follows: a count (at most 20: the 16 [followed by default](aux-leaves.md#followed-by-default), and 4 of the operator's), then for each a depth (1), an index (4, little-endian) and whether it follows files (1); none overlapping. Carries the receiver's challenge. See [Aux leaves](aux-leaves.md#following). *(Implemented.)* |
| 24 | `GET_FOLLOWERS` | 1, exactly 1,400 bytes | Any node or wallet, to find a protocol's nodes; this node asks while fewer than 2 of its peers follow a subtree it does | "Which nodes do you know that follow this?": a depth (1) and index (4), padded to the largest packet, so the answer is never larger. Answered at most once a second a peer. *(Implemented.)* |
| 25 | `FOLLOWERS` | 1, 29 to 1,229 bytes | Network thread | The answer: the position, then a count (2) and up to 200 addresses (6 each) of the answerer's other peers whose `FOLLOWS` overlap it; addresses on the answerer's own network only to an asker on it. Ignored unless asked for; the asker tries 2 of them. *(Implemented.)* |
| 26 | `HAVE_LEAVES` | 1, exactly 60 bytes | Network thread | "I hold the leaves of this block under this subtree": the block's id (32), the subtree's depth (1) and index (4, little-endian), and whether none of the files the leaves there name is still to come to the sender (1: 0 or 1): sent, as the sender comes to hold them (by mining or fetching), to the peers that follow an overlapping subtree. Sent again, with a 1, once no more files are to come. Never what they are: a peer fetching them asks the sender next; one that isn't, for a block among its last 8, under a rule of its own, fetches them; for a block that isn't here yet, it's remembered; otherwise it's dropped. *(Implemented.)* |
| 27 | `GET_FILE` | 1, 97 to 157 bytes | The asker sends, for a fetch the operator asked for (`file get`), or for a file that a block names where a follow rule takes files, as those by default do; the responder sends `FILE` | Asks for runs of parts of the answer for a part of a held file's tree, laid out as `GET_BLOCK` is but for the file's BLAKE3 hash in place of the block's id, and the part's first chunk and count of chunks (8 each, little-endian; a count of 0 for the root, whatever it is) in place of the height. See [Aux leaves](aux-leaves.md#files). *(Implemented.)* |
| 28 | `FILE` | 1..93 | The asker | A part of the answer: up to 64 KiB of the file, or the chaining values of up to 1,024 parts below; for the root, after the file's length and with what proves it. Checked whole against the value the asker holds (the hash, at the root); one that doesn't hold bans its sender. *(Implemented.)* |
| 255 | `TEST_STOP` | 1 | Reader, which exits its loop | **Unit tests only** (`cfg(test)`); see [Shutdown](#shutdown). Normal builds treat 255 as an unknown type. |

Blocks: see [Blocks between nodes](#blocks-between-nodes); transactions:
[Transactions between nodes](#transactions-between-nodes).

### Connecting (HELLO)

**Decided, implemented** (`src/peers.rs`, `src/cookie.rs`, `src/server.rs`). UDP source
addresses can be forged, so a single HELLO proves nothing about where it came
from. So the handshake echoes each side's random challenge back. Every HELLO
is exactly 38 bytes: the header, whose ID is the sender's challenge, then the
16-byte `echo` (all zeros in an introduction, which answers nothing):

```
A → B   HELLO(id = a, echo = 0)   introduction
B → A   HELLO(id = b, echo = a)   answer: A now knows B's address is real
A → B   HELLO(id = a, echo = b)   final: B now knows A's address is real
```

- **All three are the same size**, so a forged source address gets no
  amplification. That lets the reader handle HELLO itself.
- **Attackers who can't see the traffic can't complete it**, since they never
  see the other side's challenge. Someone on the path still can, which is the
  same limit as everything else (see [Security](#security-model)).
- **Challenges:** our challenge to an address we introduce ourselves to (a
  fixed peer, a seed, or one the dialer picked) is a random 16-byte ID, chosen
  once and used for every HELLO we send it, so a late answer to an earlier
  introduction still counts. Our challenge to a stranger is a **cookie**
  (below). Once connected, both sides know both challenges and nobody else
  does (unless they're on the path), so `PING`s carry the receiver's
  challenge too: see [Liveness](#liveness-ping-and-pong).
- **Stateless handshakes: cookies** (**Decided, implemented**, like TCP's
  SYN cookies). Answering a stranger's introduction stores nothing. Our
  challenge to it is the first 16 bytes of a keyed Blake3 hash of its
  address, its challenge and the current 30-second time window; the key is
  random per process and only the reader has it. When the stranger's final
  HELLO echoes the cookie back, the reader recomputes it (current or
  previous window) and only then adds the peer, directly as connected.
  - So forged introductions, however many, take no room: taking a slot
    costs a round trip from an address that really receives our packets.
    Before this, about 50 forged packets a second could fill all the
    half-finished handshake slots and block new inbound connections.
  - A stranger has **30 to 60 seconds** to send its final HELLO: room for
    slow links, like geostationary satellite or congested cellular, whose
    round trips can take several seconds. Bitcoin Core gives a peer 60
    seconds to complete its handshake.
  - About 130 ns per cookie, computed before taking the peer table's lock.
    It needs no table space, so the table is half the size it was.
  - Nobody off the path can forge a final HELLO, which would need the key.
    Someone who saw an answer could replay the final HELLO, from a forged
    address, until the cookie expires; per-IP limits cap what that gets
    them.
- **Connected** means each side has echoed the other's challenge. **Strangers
  may only send HELLO** (**Decided**, changed from "HELLO and `PING`");
  anything else from an address with no entry is dropped, except that a
  `PING` gets a `RESET` back. That gives `PING`/`PONG` a clear meaning: a
  `PONG` says "you're still my peer". If one side forgets the other (a
  restart, a lost final HELLO), the other side gets a `RESET` for its next
  `PING`, or stops hearing from it, and drops the connection, instead of
  believing in a connection only it has (see
  [Liveness](#liveness-ping-and-pong)).
- **Rules for an incoming HELLO** (**Decided**):
  - An **introduction** always gets an answer echoing its ID, but **never
    changes an existing entry's state**. Otherwise anyone could forge one
    with a peer's address and knock that peer offline. From a stranger, the
    answer carries a cookie, and nothing is stored.
  - From a stranger, a HELLO **echoing a good cookie** completes the
    handshake: it becomes an inbound connection, if the inbound and per-IP
    limits allow.
  - From a fixed peer we're introducing ourselves to, a HELLO **echoing our
    challenge** is the answer: it connects, if the outbound limit allows,
    and we send the final HELLO, unless we've already echoed that
    challenge. That happens when both sides introduce themselves at once:
    the introductions cross, each side's answer to the other's introduction
    echoes the other's challenge, and both sides connect with four HELLOs
    instead of six.
  - From a connected peer, a HELLO echoing our challenge with a *new*
    challenge means the peer restarted. It's accepted only within 60
    seconds of the peer introducing itself again, but however often the
    peer restarts: dropping one would leave the two sides disagreeing about
    the peer's challenge. Only the request log is limited, to one restart
    per peer a minute. Without the introduction first, it's a late copy of an answer
    to our own introduction (on a slow link, answers to resent
    introductions can carry different cookies), which mustn't replace the
    challenge we connected with. Repeats of the final HELLO are dropped.
  - Anything else is dropped.
- **Who to connect to** (**Decided, implemented**): three kinds of outbound
  connection.
  - **Fixed peers**, from a repeatable `-p, --peer <host:port>` option, for
    peers the operator wants always connected (like Bitcoin's
    `-addnode`). The host is a name or an IPv4 address, as a seed's is: a
    name is looked up once, at startup, and each of its IPv4 addresses (up
    to 16) is a fixed peer; one that gives none gets a warning in the
    startup log, and the node carries on without it. The timer thread
    introduces the node to each one when it starts, keeps retrying until
    they answer, and reconnects whenever they drop. Fixed peers are never
    forgotten. A seed given as a `--peer` is only a fixed peer, never let
    go: nodes that matter to the network (pools, exchanges) can keep the seeds
    so, as the seeds keep them (see [Seeds](#seeds)).
  - **The [dialer](#dialer)** fills the rest of the outbound slots from the
    address book.
  - **[Seeds](#seeds)** bootstrap a node that's short of peers.
- **Connection limits** (**Decided, implemented**):
  - `--max-peers`, default **256**: connections in all. For comparison,
    Bitcoin Core's current default is 200; for many years it was 125.
  - `--max-outbound-peers`, default **16** (or `--max-peers`, if that's
    smaller): room kept for the connections we start (to fixed peers, then
    addresses the dialer picks), so
    strangers filling the inbound slots can't cut us off from the network
    (an eclipse attack). Inbound connections get the rest: 240 by default.
    Bitcoin Core keeps 10 outbound (8 full-relay, 2 block-relay-only).
  - `--max-inbound-per-ip`, default **2**: one host with one IP can't hold
    more, however many ports it uses.
  - `--max-inbound-per-16`, default **8**: at most this many inbound
    connections from one /16 network, so filling the 240 inbound slots takes
    addresses in at least 30 networks, not just many servers rented from one
    provider. Bitcoin Core groups addresses the same way (its "network
    groups": the /16, or the owning network with `-asmap`).
  - Both per-address limits only work because a completed handshake proves
    the address. Neither applies to **local addresses** (loopback, private
    and link-local ranges: 127.x, 10.x, 172.16–31.x, 192.168.x, 169.254.x),
    which can only complete a handshake from this machine or its own
    network, so local test networks of many nodes just work. **So don't run
    a public node behind something that hides peers' addresses** (Docker's
    userland proxy, or any NAT that rewrites the source): every peer then
    looks local, and there are no per-address limits.
  - **When there's no room** for a stranger (all inbound places are taken, or its IP or
    its /16 has all it may have), another is let go for it: see
    [Inbound eviction](#inbound-eviction). Only if all of those are worth more is it
    refused, with a `RESET`.
- **Timing** (**Decided**; constants in `src/peers.rs` and `src/cookie.rs`):
  - Introductions are resent after 1, 2, 4, ... seconds, up to once a minute.
  - Answers are **never resent**, so a forged introduction gets exactly one
    packet back. A stranger's cookie is good for 30 to 60 seconds.
  - `PING`s every 25 seconds and dropping after 20 minutes of silence: see
    [Liveness](#liveness-ping-and-pong).
- **Persistence** (**Decided**): connections live in memory only and
  aren't resumed after a restart. The addresses we know are kept in the
  [address book](#address-book-peersdat), saved in `state/peers.dat`.
- **Open**: what else HELLO carries, such as the sender's chain tip, so peers
  can decide whether they need to sync.

### Liveness (PING and PONG)

**Decided, implemented** (`src/peers.rs`). A `PING` every **25 seconds**
(`PING_AFTER`), and a peer not heard from for **20 minutes** is dropped
(`DEAD_AFTER`, Bitcoin Core's timeout). Only its `PING`s, or its `PONG`s to ours, count
for that, not whatever else it sends (until 2027-01-01 an `ANNOUNCE` every 19 minutes
kept a place). If its place is needed, 90 seconds are enough (`SILENT_AFTER`): see
[Inbound eviction](#inbound-eviction).

- **Why 25 seconds: NAT.** A NAT forgets a quiet UDP mapping, often after 30
  seconds to 2 minutes (RFC 4787 asks for at least 2 minutes; Linux-based
  routers use 30 seconds until traffic has gone both ways, then 2 minutes),
  and then nothing reaches the node behind it: not a `PING`, and not a block
  or transaction a peer relays to it. Each side of a connection sends one
  packet per round, so a round under the shortest common timeout keeps every
  mapping fresh, whichever side pings. 25 seconds is the usual choice
  (WireGuard's recommended keepalive). Bitcoin Core pings every 2 minutes,
  but over TCP, whose NAT mappings last hours. (Changed from 2 minutes.)
- **The cost is small:** with 256 peers, about 20 packets a second (around
  1.2 KB/s), and a request log line per peer per round, roughly 65 MB a day,
  which rotation bounds.
- **Failure detection stays slow on purpose:** 20 minutes is nearly 50
  missed rounds, so lost packets or an outage of a few minutes don't drop a
  peer. Restarts don't wait for it (see `RESET` below).

- **One side pings, the other only answers** (except for a probe, below).
  Of each connected pair, the
  side whose challenge is smaller is the pinger. Both sides know both
  challenges, so they agree without any extra state or messages, and their
  `PING`s never cross.
- **One packet each way per round**, so both sides notice when the other is
  gone: the `PING` tells the ponger the pinger is still there, and the `PONG`
  tells the pinger the ponger is. Each side drops the other after 20 minutes
  of silence (a fixed peer is introduced to again).
- **A fixed schedule:** the pinger sends a `PING` every 25 seconds from the
  handshake, whatever it hears in between. Otherwise, once blocks and
  transactions flow, traffic from the ponger could keep the pinger from
  pinging, and the ponger, hearing nothing, would drop it.
- **Unforgeable:** a `PING` carries the receiver's challenge as its ID,
  then an 8-byte random **nonce**, and the `PONG` repeats both. The
  challenge proves the `PING` comes from the peer; the nonce proves the
  `PONG` answers this `PING`, since it didn't exist until the `PING` was
  sent (Bitcoin Core's `ping` carries a 64-bit nonce for the same reason). Only these, and HELLOs echoing our challenge, count as hearing
  from a peer, since nobody off the path can produce them.
- **Per-peer limits** (**Decided**): the protocol's own rates are enforced,
  so even a connected peer can't make us answer or log packets as fast as it
  can send them:
  - a `PING` is accepted only from the pinger, and at least 12 seconds after
    the last one (`MIN_PING_GAP`, half the interval);
  - a `PONG` is accepted only while one of our `PING`s is waiting for it,
    and only repeating that `PING`'s nonce: one `PONG` per `PING`. A new
    `PING` replaces one still waiting, so a late `PONG` to an older one is
    dropped;
  - a restart is request-logged at most once a minute (`RESTART_GAP`),
    though every one is accepted.

  Anything else is dropped unanswered and unlogged. Measured: a connected
  peer sending 400,000 packets in 1.2 seconds (introductions, valid
  `PING`s, unsolicited `PONG`s, repeated HELLOs) produced two request log
  lines. Dropped packets will be counted per peer for bans later.
- **`RESET`: "I don't know you"** (**Decided, implemented**). UDP has no
  connection reset: when a process dies, the OS doesn't tell its peers, as
  it does for TCP. So a peer that restarts forgets
  the connection, while we think it's still there.
  - **Sent** in reply to a `PING` from an address we have no entry for, or
    from a connected peer but without our challenge: the sender's view of
    the connection is out of date (it restarted, say, and the final HELLO
    that would have told us its new challenge was lost). Header only (22
    bytes, smaller than the 30-byte `PING`), repeating the `PING`'s ID, so
    the sender accepts it only if it's the ID it sent: a forged `PING` gets
    a `RESET` the real peer ignores. Also in reply to a `TIP` from an
    address we have no entry for (**Decided** 2026-12-25), repeating its
    ID, so a peer that tells a restarted node of a block finds out at once.
    Not to a fixed peer we're introducing ourselves to, since our
    introduction will reconnect us. Nothing is stored, and since anyone can
    forge a stranger's `PING` or `TIP`, it isn't request-logged. Being no
    bigger than what it answers, it allows reflection, as introductions do,
    but not amplification.
  - **Accepted** only from a connected peer, and only repeating its ID: the
    peer's challenge, which nobody off the path knows, so a forged `RESET`
    changes nothing. It may answer anything of ours that carries the
    challenge: a `PING`, a `TIP`, our final HELLO (how a node with no room
    says so; see [Peer exchange](#peer-exchange-get_peers--peers)). Until
    2026-12-25 it also had to answer a `PING` still waiting; that added
    nothing against a forger (one on the path, who sees the challenge, can
    as well drop every packet), and kept a `TIP`'s `RESET` from counting.
  - **Acted on** by dropping the connection at once, as if it had gone
    silent. A fixed peer is introduced to again at the timer's next tick, so the
    connection is back within a round trip or two. An inbound peer is
    removed, freeing its place in the limits; it chose to connect to us, so
    reconnecting is up to it.
  - **Example:** when a node restarts, its fixed peers reconnect at once anyway
    (it introduces itself, and the restart rule in
    [Connecting](#connecting-hello) applies). But the peers that connected
    *to* it would each keep a dead connection for 20 minutes. With `RESET`,
    those that are its pinger find out at their next `PING`, within 25
    seconds, and the others at their probe, within 40; and any that sends
    it a `TIP` meanwhile, at once.
- **`GOODBYE`: "I dropped you"** (**Decided, implemented** 2026-12-25).
  A connection we drop on purpose (a seed let go, a peer banned, one let go for a
  stranger) is told so with a header-only `GOODBYE` carrying its challenge, once, at the
  timer's next pass, so its slot is freed at once and not when it next hears nothing from
  us. It's never answered; one that's lost leaves the other side to find out as before (a
  `RESET` to its next `PING` or probe, within about 40 seconds). It's accepted only from a
  connected peer, and only carrying our challenge, so a forged one changes nothing; and
  acted on as a `RESET` is (a fixed peer is introduced to again; an inbound peer's place
  in the limits is freed), but not as soon: it didn't want us. A fixed peer is introduced
  to again after a minute, and an address the dialer picked waits 10 minutes, as one
  that's full does, while others are dialed. Not sent for a peer dropped for silence (it's
  gone), or one that never took us (it doesn't hold us). A node doesn't say goodbye when
  it stops: it's killed (see [Shutdown](#shutdown)).
- **The ponger's probe** (**Decided, implemented**). A `RESET` only answers
  a `PING`, and the ponger normally sends none, so when the side that forgot
  the connection is the pinger (or the pinger never got our final HELLO),
  nothing would prompt a `RESET`. So if the ponger has had no `PING` for 40
  seconds (`PROBE_AFTER`: the 25-second schedule plus room for delays),
  counting from the last `PING` or the handshake, it sends one itself, and
  again every 40 seconds while none comes:
  - a peer that forgot us answers with a `RESET`, and we reconnect as above;
  - a live pinger drops it as not from the pinger, and its next `PING`
    follows, which clears the probe;
  - a peer that's gone doesn't answer, and is dropped after 20 minutes as
    before.

  Probes only happen when `PING`s go missing, so normal traffic is
  unchanged.
- **Restarts recover within minutes** (**Tested**): a test runs two nodes'
  peer tables against each other, exchanging messages as the reader and
  timer do, through 160 cases: which side chose the connection (or both),
  which side pings, which side restarts and whether it comes back as the
  pinger, one restart or two (30 or 90 seconds apart), at two points in the
  `PING` schedule, and with a final HELLO or a `RESET` lost. Every case
  agrees again within 40 seconds of the last restart (`PROBE_AFTER`), or
  80 when a packet is lost (one more round), plus a few seconds for the
  handshake. A node that
  has the other as a fixed peer reconnects within seconds, however often it
  restarts. Before the `RESET` for an out-of-date ID and accepting every
  restart, 20 of these cases took 20 minutes or never recovered.
- **Round trips** (**Decided, implemented**): the pinger records each
  `PONG`'s round trip, from the tick that sent its `PING`, keeping the
  latest and the smallest since connecting (the nearest to the path's own
  delay), as Bitcoin Core does. The table keeps them as whole microseconds
  in 32 bits (8 bytes per peer, rather than 32 for two `Duration`s). Fetching starts from
  them, and [inbound eviction](#inbound-eviction) keeps those nearest.
  They can't be faked low: without the nonce, a `PONG` would carry only the
  ponger's own challenge, which it knows, so a far-away peer could time
  `PONG`s to arrive just after our `PING` leaves (the schedule is
  predictable) and seem a few milliseconds away.
- **The ponger measures no round trips:** its probes are only ever
  answered with a `RESET`. So a peer of which we're the ponger isn't kept for being near
  ([inbound eviction](#inbound-eviction)): it loses a chance at 8 places of 240, and
  nobody gains by it. If it's ever to be measured: our cookie to the final HELLO
  is a round trip that can't be faked, but the cookie would need a precise
  time in it.

### Timer thread

**Decided, implemented** (`src/timer.rs`). A separate thread wakes once a
second and does the timed work itself, rather than waking the reader:

- it resends introductions that got no answer;
- it sends `PING`s every 25 seconds to the peers it's the pinger for, and
  probes the others when their `PING` is overdue;
- it drops peers that stopped answering, and introduces the node to fixed peers
  again;
- it's the [dialer](#dialer), and asks each new outbound connection for
  addresses;
- it passes new addresses on in `ANNOUNCE`s, a batch at a time;
- it picks the addresses we share, and saves the address book.

Each tick is a list of jobs, each a function that takes the lock for itself,
and only when it has something to do: dialing (only when the stat counts,
read without the lock, show room), the connections, announcing (when a
batch is due, also from the stat counts), the shared addresses (every 10
seconds) and the address book (every `--peers-write-interval`).

**Nonces are drawn before locking.** Each `PING`'s nonce is stored in the
peer table, but the lock is never held while generating random numbers.
So the timer keeps a pool of nonces, one per possible `PING` in a tick
(allocated at startup), and before each lock it replaces the ones the last
tick used; the table takes one per `PING`.

**The principle, for both threads** (**Decided**): anything quick and
non-blocking, like sending a `PING` or a HELLO, is done inline by the thread
that needs it. Sending only copies a packet into the OS's socket buffer.
Anything that needs large buffers, blocking, or a long-held lock moves to
another thread.

**Shared state: one `Mutex` around the peer table** (**Decided**). The reader
and the timer both need it: the reader records handshakes and `PONG`s, and
the timer decides what's due. No other thread takes it: the stat thread
reads the table's connection counts from atomics the table keeps up to date
(see [Logs](#logs)). This is a deliberate, efficient use of a lock:

- **A `Mutex`, not a read/write lock**, since both threads mostly write.
- **Held for nanoseconds:** no system calls, logging, allocation or random
  numbers while holding it. The timer locks, collects what's due into a
  buffer allocated once at startup, unlocks, then sends. The reader locks,
  looks up and updates the sender's entry, unlocks, then replies.
- **Almost never contended:** the timer takes it once a second. Measured on
  the dev machine, an uncontended lock and unlock takes 3.6 ns, against about
  3,200 ns for one packet's send and receive system calls.
- **No allocation:** the table reserves room for twice the most entries it
  can hold, at startup. std's `HashMap` reorganizes in place while it's at
  most half full, so adding and removing peers never allocates (tested).
- **What it costs, measured** (lock, work and unlock; a full table):

  | Critical section | 256 peers | 65,535 peers |
  |---|---:|---:|
  | Reader: `PING` or `PONG` check | 16–18 ns | 30 ns |
  | Reader: a stranger's introduction (a lookup; nothing stored) | 27 ns | 33 ns |
  | Reader: a stranger's final HELLO (two counter lookups for the per-address limits) | 25 ns | 52 ns |
  | Timer: once a second, nothing due | 2.1 µs | 3.7 ms |
  | Timer: once a second, every `PING` due at once | 11 µs | 6 ms |

  - **Everything the reader does is a hash lookup**, so it barely grows with
    the table. The per-IP and per-/16 limits use counters, updated as
    strangers connect and are dropped, rather than counting the table each
    time (that took 257 ns at 256 peers, and would grow with the table).
  - **The timer's pass looks at every peer, deliberately.** It has to find
    who is due: a `PING`, a resent introduction, or a drop for silence. An
    index ordered by deadline would avoid the pass, but deadlines move on
    every accepted `PING` or `PONG`, so the reader would have to update it
    per packet: work moved into the hot path to save a once-a-second pass.
    At the default size the pass is 2 µs. At the 65,535 maximum it's about 4
    to 6 ms, because the table no longer fits in the CPU's caches; packets
    wait in the OS's receive buffer meanwhile, which at that size would
    need raising anyway. If very large tables matter, the pass could take
    the lock for a slice of the table at a time.

The timer sends through its own copy of the listening socket (`try_clone`),
so its packets come from the node's real address and port, where the replies
must go.

**Saving the address book:** each tick is a list of jobs, each a function
taking the lock for itself: first the connections (the pass above), then
the address book. Every `--peers-write-interval`, if the book changed, the
timer locks, encodes it into its buffer (a scan of every peer and every
address, about the cost of the pass above), unlocks, then writes the peers
file: a few system calls and one sync to disk, with no lock held. In the
ticks between, the book's job takes no lock at all. See [Address
book](#address-book-peersdat).

**Logging:** the timer writes to the main log, which is sync (shared behind a
lock), through its own clone of the logger. Failed sends are logged (file
only, at most once a minute; see [Logs](#logs)). With `--debug`, every packet
it sends, every dropped peer and every expired handshake is logged too, to
the file and stderr.

### Address book (peers.dat)

**Decided, implemented** (`src/address_book.rs`). Every peer address
we know, connected or not, with a little history, kept across restarts in
`<data dir>/state/peers.dat`. This is Bitcoin Core's model: its `peers.dat`
is also the address book, not a record of connections. Connections aren't
saved or resumed. After a restart, inbound peers come back by themselves
(their next `PING` gets a `RESET`, and one we're a fixed peer for introduces
itself again), and outbound peers are chosen from the book, as well as the
`--peer` fixed peers (and the [seeds](#seeds), if we're short of peers).

- **What's in it:** each address (IPv4 and port) with flags, failed
  attempts since its last success, and the times (Unix seconds) it was last
  seen, last connected and last tried. Flags:
  - **tried:** we connected to it (a connection we made, to a fixed peer
    or a dial, completed), or its node **vouched** for it: a connected peer
    announced the very address it's connected to us from. The handshake
    proved it's there, and a node advertises its address only once two
    peers agree on it and no NAT rewrote the port, so that's as good as
    connecting to it. **An inbound connection by itself doesn't count**, as
    in Bitcoin: the address an inbound peer connects from may have been
    rewritten by a NAT (a home router typically sends from a port of its
    own choosing), so it isn't necessarily where the peer can be reached
    (see [Our address](#our-address)). A vouch only makes an address tried
    while its IP has fewer than 2 tried addresses and its /16 fewer than 32
    (local ones aside); otherwise one machine could vouch for port after
    port, reconnecting, until most tried addresses were its own. Past that
    it goes in untried, and connecting to it still makes it tried. Other
    addresses learned from `PEERS`
    and `ANNOUNCE` come in untried.
  - **anchor:** one of our outbound connections when the file was written.
    At startup these are dialed first, once each, so a restart doesn't hand
    an attacker the chance to replace our outbound peers. Bitcoin keeps its
    anchors in a separate `anchors.dat`; here they're a flag, so there's one
    file. A failed dial ends an address's anchor status.
- **In memory:** at most 65,536 addresses (`MAX_ADDRESSES`), fixed so a file
  from one run always fits the next: an array, so the dialer can pick at
  random by position, and an index by address. Room is allocated at startup
  and written once all over (`src/touch.rs`), so it never allocates
  afterwards, and the memory the node really uses doesn't grow as the book
  fills: about 16 MB in all from the start, by default. (The OS otherwise
  finds real memory for a page only when it's first written, so a machine
  without enough would show it days later, not at startup.) The peer table owns it and updates it under the
  same lock, on rare events only: a connection we made completing (or its
  peer restarting) or ending (its anchor flag), a dial starting or failing,
  a `PEERS` answer, an `ANNOUNCE`, and our own address becoming known. A connected
  peer's last-seen time is refreshed only once it's 20 minutes behind
  (`SEEN_STEP`), so steady connections don't rewrite the file.
- **Forgetting** (Bitcoin's rules, near enough): an address is dropped when
  it hasn't been seen for 30 days; when it was never connected to and 3
  dials failed; or when 10 dials in a row failed and its last success is a
  week old. Never while a dial to it is under way. The rules are applied as
  the dialer comes across addresses, when a dial fails, and when making
  room.
- **The dead stay dead:** an address forgotten without ever answering isn't
  learned again for a day (`DEAD_FOR`), or it would be news each time, and
  be passed on and dialed all over again. Its node turning up and vouching
  for it ends that.
- **A refusal isn't a failure to answer:** a node that answers but doesn't
  take us, most likely because it's full, is tried less often (10, then 20
  minutes apart), but isn't forgotten for it. Otherwise a new node would
  soon run out of addresses while the network is busy.
- **An outage of ours** isn't held against anyone: a dial that fails while
  we've heard from no peer for 50 seconds only makes the address wait longer.
  For an address on the internet, a peer on our own network doesn't count:
  it answers through any outage.
  It isn't forgotten, and stays an anchor.
- **A wrong clock:** a time in the file that's still to come is read as now.
  Otherwise a file saved while the clock was ahead would keep every address
  from being dialed until then. If our own clock is before 2026, it hasn't
  been set (a board with no clock of its own, before it gets the time from
  the network), and the newest time in the file is used instead.
- **Two sorts, kept apart:** tried addresses come first in the array, then
  the untried ones, so either can be picked from at random. However many
  untried addresses peers send, the dialer and `PEERS` still find the tried
  ones.
- **When it's full**, a new address replaces one of the next 8 of either
  sort, from a cursor that moves on each time: a terrible one first, then
  the least recently seen untried one, and only if there are no untried ones
  (and the new one is tried) the least recently seen tried one. An untried
  address never pushes out a tried one, and anchors are never pushed out.
- **Writing:** the timer thread, every `--peers-write-interval` (default 1
  minute; Bitcoin writes every 15), only if something changed or the last
  write failed. Under the peer-table lock it encodes the book into a buffer
  allocated at startup; then, with no lock held:
  1. it computes the checksum;
  2. writes `peers.dat.tmp`;
  3. syncs it to disk (fsync);
  4. renames it over `peers.dat`.

  The rename is the commit point: `peers.dat` is always a whole file, old or
  new, after a kill or a power cut. The fsync comes before it so a power cut
  can't leave `peers.dat` naming a file whose contents never reached the
  disk. A failed write (a full disk, say) leaves `peers.dat` as it was,
  removes what's left of the temporary file, is logged (at most once a
  minute), and is tried again at the next interval. Nothing allocates unless
  it fails, on every platform. There's no zero-filling: the file is only as
  big as the book (40 bytes per address, plus a 40-byte header), so a full
  disk can only fail a write, which is harmless. Bitcoin writes its
  `peers.dat` the same way.
- **Reading:** at startup, after the data directory is locked. No file
  means an empty book (the first run). A leftover `peers.dat.tmp`, from a
  write cut short, is removed. **Anything wrong with the file stops the
  node** (`PeersFile`, saying what): the magic, version, record size,
  length, count or checksum, or a record with unknown flags, reserved bytes
  that aren't zero, no address or port, or an address listed twice. A
  damaged file may mean more is wrong, so the operator decides; the message
  says to move the file out of the way to start with an empty book.
  (Bitcoin also halts on a corrupt `peers.dat`.)
- **Format** (little-endian, written by hand):

  | Bytes | Header (40 bytes) | Record (40 bytes each) |
  |---|---|---|
  | 0..8 | magic `TABPEERS` | IPv4 address (0..4), port (4..6), flags (6: 1 tried, 2 anchor), failed attempts (7) |
  | 8..16 | format version (1), record size (40) | last seen |
  | 16..24 | record count, reserved (zero) | last connected |
  | 24..32 | checksum: the first 16 bytes of BLAKE3 of the rest of the file | last tried (0 for never) |
  | 32..40 | (checksum, continued) | reserved (zero) |

- **Later:** Bitcoin-style buckets, separating "new" from "tried" addresses
  and spreading them by source network, so an outbound peer can't fill most
  of the book with its own addresses. See [Peer exchange](#peer-exchange-get_peers--peers) for what
  limits poisoning meanwhile.

### Dialer

**Decided, implemented** (`Peers::dial`, run by the timer). Our outbound
connections are to the `--peer` fixed peers and to addresses the dialer picks
from the address book.

- **When:** each tick, if there's room: every fixed peer has its slot,
  connected or not, and the rest of `--max-outbound-peers` isn't all taken
  by connections, dials and seeds. The timer tells from the stat counts,
  which need no lock.
- **How many:** short of `--enough-peers` other outbound connections
  (connected or under way, fixed peers included; not the seeds), enough at
  once to get there, up to 16 a tick (`MAX_DIAL_BURST`), all under one
  lock; otherwise one a tick, up to `--max-outbound-peers`. So a fresh node
  dials 8 of the addresses in the seeds' first `PEERS` at the next tick,
  and is connected to 8 peers about 2 seconds after starting, if they
  answer; one that doesn't is given up on after about 7 seconds, and
  replaced at the next tick. Introductions are 38 bytes, so a burst of
  them costs nothing much; past the first 8 there's no hurry. Having found nothing to
  dial, it waits 10 seconds (`DIAL_IDLE`) before looking again, so it
  doesn't take the lock each second to find nothing; unless addresses
  arrive meanwhile (a `PEERS` or `ANNOUNCE` adding to the book, counted in
  the stat counts), when it looks at the next tick. So a new node dials
  the addresses its first `PEERS` brings within a second, not up to 10
  seconds later.
- **Which:** anchors first, each once. Then, from 16 random positions
  among the tried addresses (random numbers drawn before locking), the first
  that will do, or else likewise among the untried (all of them, if there are
  no more than 16). So it's a random choice among equals, and
  not the most recently seen, or the one that failed least: an attacker can
  always make its own addresses the freshest. (Failures count through the
  waits below, and forgetting.)
- **One per network:** never an address in the /16 of another outbound
  connection, made or under way, anchors included, as in Bitcoin. Otherwise
  one machine (as many addresses as it has ports), or a few at one
  provider, could take every slot, and we'd see only what they show us.
  Fixed peers and seeds are exempt, though they count as taking their /16;
  so are local addresses. So a node needs peers in 8 different /16 networks
  to let the seeds go.
- **One machine at a time:** after an untried address didn't answer, the
  other untried ones at its IP wait 10 minutes too (local ones aside).
  Otherwise, listing every port of a machine would aim the whole network's
  dialers at it.
- **Skipped:** addresses
  already in the table (connected, being dialed, a fixed peer), our own,
  seeds (never in the book anyway), and ones
  not due for another try: a minute after any attempt, and after failures
  10 minutes, doubling with each, up to a day.
- **How:** an introduction, like a fixed peer's, with a random challenge, resent
  after 1 and 2 seconds. No answer 4 seconds after the third (`DIAL_TRIES`):
  given up on, the failure recorded, and the dialer picks another. An
  answer makes it an outbound connection (and an anchor). When it drops,
  for silence or a `RESET`, its entry goes and the dialer picks again; a
  fixed peer would be introduced to again.
- **Dialing ourselves** (our public address can come back to us in a
  `PEERS`): our introduction arrives back carrying our own challenge. But
  the peer there, and anyone on the path, sees that challenge too and can
  send it back, so nothing lasting comes of it: for a dialed address it's a
  failed attempt; a fixed peer is introduced to again, once a minute; and a
  seed is left alone for 10 minutes (`SELF_DIAL_GAP`; a seed node's own name
  is in its list). The listener's address, if it names one, is ours for
  sure, and never dialed.

### Seeds

**Decided, implemented** (`src/seeds.rs`; `Peers::dial_seeds`,
`drop_seeds`; the timer's `use_seeds` job). Well-known nodes to bootstrap
from: a new node's book is empty, and a node back after a long time may
find its addresses dead.

- **Which:** `tabernacle1.root.sx:3737` and `tabernacle2.root.sx:3737`
  built in. `--seed <host:port>` (repeatable, in config files too) replaces
  them; `--seed none` turns seeds off. A host is a name or an IPv4 address.
- **Looked up once, at startup,** in `bind`, before the node is ready: a
  lookup blocks (for seconds, if DNS is down) and allocates, which is fine
  then and not later. Every IPv4 address of every name is used (one from each name in turn, so one with many can't crowd out the others), up to 16 in
  all. A name that fails, or has no IPv4 address, gets a warning in the
  startup log, and the node carries on without it. (So a node running for
  months keeps the addresses it started with.) Unit tests never look names
  up.
- **When:** with fewer than `--enough-peers` (default 8, half the default
  outbound slots) outbound connections besides seeds, for a minute
  (`SEED_DELAY`), every seed not already connected or being dialed is
  dialed, at once, as far as the outbound slots allow; and again at most
  once a minute while that lasts. On the first run, with an empty address
  book, at once. A seed is introduced to like a dialed address: given up
  on after 3 unanswered introductions (no failure recorded anywhere).
- **As a peer:** a seed that answers is an ordinary outbound connection
  (asked for addresses with `GET_PEERS`, counted in the outbound slots).
  **Once there are enough other outbound connections, every seed is let
  go**: its entry goes, and the seed is told with a `GOODBYE`, so it
  frees our slot at once (if that's lost, it finds out when its next
  `PING` or probe gets a `RESET`). In a small network, with fewer than
  `--enough-peers` others, the seeds stay as peers.
- **Told our address first:** a connected seed is let go only once it's
  been sent our address ([Our address](#our-address)), or there's nothing
  to send it (a NAT rewrote our port, or ours is a LAN address and the
  seed isn't on the LAN). Until then it's kept, even while we don't know
  our address yet; but a minute (`SEED_DELAY`) after there were enough
  others, every seed is let go anyway. A seed is the one place every
  newcomer asks: let go before it's told, it would know of us only if
  gossip happened to reach it. (The timer lets seeds go before it sends
  what's due, so without this, enough peers and our address arriving in
  the same second let the seeds go untold.)
- **Never in the address book:** a seed's address isn't added when it
  connects (either way), and is left out of `PEERS` and `ANNOUNCE`s; any
  already in the book is forgotten at startup. Otherwise the dialer would
  make the seeds permanent peers of every node, filling their inbound
  slots, and they'd be a single place to eclipse everyone from. (Bitcoin
  uses its seeds only to bootstrap, too.) Seeds aren't announced either.
- **The timer** decides from the stat counts (outbound connections, seeds
  connected, seeds dialed), so it takes the lock only to dial or let go.
- **Seed nodes themselves** are ordinary nodes: their books fill from every
  handshake, which makes them the best address source. Their operators
  raise `--max-peers`.
- **A seed that lost its address book** (its data directory wiped, say) would
  hear only from newcomers, who know nothing: nodes with enough peers let the
  seeds go and don't come back. So whoever runs a seed gives it **fixed peers**
  (`--peer`): the other seeds, and some nodes that are always there, in
  networks of their own (pools, large miners, exchanges).
  - It connects to those as it starts, and asks each for addresses, up to 228.
    The dialer then connects to some of them, one a second.
  - A seed tells newcomers only of addresses it has connected to, or whose node
    vouched for them. So how many it has to tell soon after depends on
    `--max-outbound-peers`, fixed peers included. 16 will do, as each of those
    tells the newcomer of more; with 64, newcomers don't all begin at the same
    few. Those connections are part of `--max-peers`, so that's raised too.
  - *Before 2027-01-01* nodes dialed a seed now and then to tell it their
    address (`--check-in`). Fixed peers do the same with nothing in the node
    for it, and the seeds hear from nobody who doesn't need them.
- **Later:** separate built-in seeds per network, once there are test
  networks.

### Peer exchange (GET_PEERS / PEERS)

**Decided, implemented** (`src/packet.rs`, `Peers::on_get_peers` and
`on_peers`).

- **Asking:** each new outbound connection (fixed peer, dialed, or seed) is
  sent a `GET_PEERS`, carrying the peer's challenge. Like Bitcoin, we ask
  only the peers we chose, not the ones that chose us.
- **Lost packets:** this is UDP, so the `GET_PEERS` or its `PEERS` can be
  lost, and then we'd learn nothing from that peer for the whole
  connection (it happened between a home node and Scaleway). So while no
  `PEERS` has come, it's asked again every 5 seconds (`GET_PEERS_RETRY`), 3
  times at most (`GET_PEERS_TRIES`); and a peer's `GET_PEERS` is answered
  up to 3 times, in case our answer is what was lost. Only the first `PEERS`
  is taken; one arriving after it is dropped.
- **Again while short of peers:** with fewer than `--enough-peers`, we ask
  each outbound peer again an hour after the last time (`REASK_GAP`).
  Otherwise a node whose addresses all came to nothing, while its seed stays
  connected, would never hear of others. So a peer's 3 answers start over
  after half an hour.
- **Taken as a peer:** a node answers any introduction, before it knows
  whether it has room, and so can anything else. So on the side that dialed,
  an answer isn't enough: the peer counts as one of ours, and goes in the
  book as tried, only once it sends something that only a connection gets (a
  `PEERS`, `PING`, `PONG`, `GET_PEERS` or `ANNOUNCE`). Until then it doesn't
  help make the seeds unnecessary. One that sends nothing for 5 seconds after
  the third `GET_PEERS` is given up on, as a refusal. A node with no
  room for a stranger that completed the handshake says so with a `RESET`
  repeating the challenge it gave (the address is proven, and it's smaller
  than the HELLO), and that ends it at once. A fixed peer is introduced to
  again, ever less often, up to once a minute.
- **Per connection means per instance:** when a connected peer
  restarts (see [Liveness](#liveness-ping-and-pong)), the
  connection carries on, but both "asked" and "answered" start over: the
  new instance gets an answer to its `GET_PEERS`, and we ask it again if
  it's outbound. (Before, a peer restarting within 20 minutes found its
  `GET_PEERS` ignored as already answered.) At most once a minute
  (`RESTART_GAP`), though: "restarting" is two small packets, so a peer
  could otherwise ask, or be asked, without end. Its `ANNOUNCE` allowance
  carries on, so restarting doesn't refill it. And an outbound peer that
  has answered isn't asked again within an hour (`REASK_GAP`), however often
  it restarts: 228 new addresses a time would soon fill our book.
- **Amplification:** a `PEERS` answer is bigger than a minimal request,
  which would let a forged request aim a bigger answer at a victim. So
  `GET_PEERS` is **padded to the full 1,400 bytes** and anything shorter is
  dropped; a `PEERS` is never bigger. That keeps it within the reader's
  rule, so the reader answers by itself. QUIC uses the same trick for its
  first packet. Peer exchange is rare, so the padding costs little.
- **Answering:** the reader answers a connected peer's `GET_PEERS` that
  carries our challenge, up to 3 times per connection, with a `PEERS` repeating its
  ID (the asker's challenge to us), like a `PONG`, and saying where the
  `GET_PEERS` came from: the asker's address as we see it (see
  [Our address](#our-address)). Any connected peer, not
  just inbound ones as in Bitcoin: two nodes that list each other as fixed peers
  are both outbound, and would otherwise never answer each other.
- **What we share:** (local addresses only with local peers, here and in `ANNOUNCE`) up to 228 addresses, picked at random by the timer
  from the **tried** addresses that aren't terrible: an address nobody has
  connected to, or its node vouched for, spreads no further than the peer
  that made it up. (Bitcoin shares untried addresses too.) The list is
  picked afresh hourly, or sooner if it wasn't full and an address has
  become tried since (checked every 10 seconds), so a peer reconnecting to ask again
  learns little more of our book. (Bitcoin keeps its answers for about a
  day.) The reader copies the list under the lock; picking it, with random
  numbers, is the timer's job.
- **Taking in a `PEERS`:** only from an outbound peer we asked, repeating
  our `GET_PEERS`'s ID, once. Its addresses go in the book **untried**,
  except ones that can't be a peer's (no address or port, multicast,
  broadcast, `0.x`, or another reserved range: `ip::is_unusable`), our own, and local ones (loopback, private, link-local, or `100.64.x` to `100.127.x`, which carriers and overlays like Tailscale use) from
  a peer that isn't local itself. Known addresses are left as they are.
- **Payload:** the address the `GET_PEERS` came from (6 bytes: 4-byte IPv4,
  2-byte port), then a 2-byte count, then 6 bytes per address, all
  big-endian like the header. At most 228 fit in one packet.
- **Poisoning, meanwhile:** through `PEERS`, an attacker needs to be one of
  our outbound peers, and then gets one `PEERS` taken per connection, of at
  most 228 untried addresses. Through `ANNOUNCE` (below), any connected peer can
  add addresses, but only 10 at once and then one per 10 seconds. Untried
  addresses never push out tried ones, aren't shared, and are forgotten
  after 3 failed dials; the dialer prefers tried addresses, and connects to
  one per /16; anchors are never pushed out. Buckets will close the rest
  (see above).

### Our address

**Decided, implemented** (`Peers::observed`, `set_external`, and
`Due::Advertise` from `Peers::due`). Bitcoin's approach: a node
learns its address from what its peers see, and advertises it only if
others can reach it.

- **Why:** behind a home router, a node listening on port 3737 is usually
  seen as the router's public IP with a port the router chose (say
  `:33812`). That mapping works only for hosts the node has already sent
  to, and only while the router keeps it. Adding an inbound peer's address
  to the book, and passing it on, spread such addresses: dialing one from
  elsewhere fails. So inbound addresses stay out of the book, and each node
  speaks for itself.
- **Learning it:** every `PEERS` says where its `GET_PEERS` came from. Each
  outbound connection asks, so every outbound peer reports, seeds
  included. We keep the latest report from each of up to 16 peers. Once
  **2 peers agree** on an address, it's ours; one peer can't decide it.
  They must be still connected, and in different /16 networks (local peers
  aside), since one machine can be as many peers as it has ports. Another
  address replaces it only once more peers agree on it than on this one. A
  LAN address never replaces a public one, and is advertised only to local
  peers.
- **Only an opinion:** the agreed address is what peers say, and peers can
  lie together. So it does nothing lasting: while it's ours, we don't dial
  it or learn it from others, and that's all. It erases nothing from the
  address book, and doesn't stop a seed being used.
- **Reachable or not:** if the reported port is the one we listen on, no NAT
  rewrote it, so we **advertise** it. If not, we don't (and say so in the
  main log); the node still works, connecting out, but others learn of it
  only by its connecting to them.
- **Advertising:** each outbound peer gets an `ANNOUNCE` of our address
  from us at the timer's next tick once both the connection and our
  address exist; it may not know how to reach us. An `ANNOUNCE` gets no
  reply, so a lost one would go unnoticed (and a seed that missed it
  couldn't vouch for us for a day): it's sent again 1 minute and 10
  minutes after the first (`ADVERTISE_AGAIN`), 30 bytes each, and repeats
  cost the receiver nothing ("0 new"). An inbound peer dialed our address
  to connect, so it has it (tried, in its book): it's told only 24 hours
  later. Then every peer is told every 24 hours (`ADVERTISE_EVERY`), so one
  that forgot it learns it again. An outbound peer that restarted (a new
  instance) is told again, three times; if our address changes, every peer
  is told the new one at once, three times. Like Bitcoin, which
  sends its address to the peers it connected to right after connecting
  (its comment: "we have no guarantee that an outbound peer is even aware
  of how to reach us"), then to every peer about daily.
  Each peer passes it on if it's new to its book, like any announcement
  (see below). The schedule is a time per peer, checked in the timer's
  existing pass over the peers (like the one `GET_PEERS` per connection),
  so it costs no extra lock or scan.
- **Ours either way:** the agreed address is ours, advertised or not: not
  dialed, and left out of `PEERS` and `ANNOUNCE`s we take in. So a node no
  longer dials its own NAT address when a peer hands it back.
- **`--external <ip:port>`:** an operator who knows the node's public address
  (a port forward, a fixed IP) gives it, like Bitcoin's `-externalip`. It's
  our address from the start, advertised whatever peers report; their
  reports are ignored.
- **Vouching:** a peer that receives our advertisement over our connection
  to it, from the address advertised, marks it **tried**, so it's shared in
  its `PEERS` answers too, not just gossiped once. (Without this, a node
  connected only to the seeds would never be handed out by them: they'd
  know its address only untried, and the dialer doesn't dial a connected
  peer, so it would never become tried. A node would then only ever hear
  of reachable nodes that joined after it.) Telling every peer we connect
  to, rather than a few, is what makes this work: only a peer told
  directly can vouch, so a seed that restarted learns it as soon as we
  reconnect to it, instead of within a day. An address can only be vouched
  for by a node at it, so made-up addresses still never get into a `PEERS`.
- **The main log** says when our address becomes known or changes:
  `our address: 203.0.113.5:3737, advertised`. If a NAT rewrote the port, as
  most home routers do, it's not advertised, which is said only with `--debug`
  (the second value is the port we listen on):
  `port mismatch: [203.0.113.5:33812, 3737]. Not Advertising.`
- **Known gap:** a NAT that keeps the port but drops unsolicited packets
  passes the check, so its address is advertised though strangers can't
  reach it; their dials fail, and it's forgotten after 3, or, by the peers
  it was vouched to, after 10 and a week. Bitcoin has the
  same gap, and closes it with UPnP or NAT-PMP port mapping, which we
  could add later.

### Address gossip (ANNOUNCE)

**Decided, implemented** (`Peers::on_announce`, `take_announcements`; the
timer's `announce` job). `GET_PEERS` lets a node learn about the network;
`ANNOUNCE` lets the network learn about a node, quickly. Without it, a new
node's address would spread only as other nodes happened to connect to its
neighbours and ask them. Bitcoin has the same push alongside its pull.

- **What starts it:** a node's own address, which it sends itself (see
  [Our address](#our-address)); from that node, it goes in our book tried
  ([vouched for](#our-address)). Connecting to an address announces
  nothing: one we dialed we learned from the network, which has it, and a
  fixed peer that can be reached advertises itself; an inbound peer may be
  behind a NAT. (Before nodes advertised themselves, an address becoming
  tried was announced; that only sent addresses back to the nodes we'd
  learned them from.)
- **Passing it on:** an address from someone's `ANNOUNCE` that's new to our
  book goes in untried and is announced in turn, never back to where it
  came from. One already known, or that the book has no room for, isn't
  passed on, so each node passes an address on at most once a day and the
  spreading stops by itself: about two packets per node per new address.
- **Sending:** the reader queues addresses (each with where it came from)
  in a queue of 64 in the peer table; when it's full, more are dropped (but a
  node announcing itself takes the place of an address passed on). The
  timer sends a batch of up to 10 once 10 are waiting, or 30 seconds after
  the last batch if any are (Bitcoin's average is 30 seconds too), to 2
  random connected peers (random numbers drawn before locking). Each gets
  one `ANNOUNCE` with the batch, less any address that came from it or is
  its own; so the 2 are picked only among the peers that leaves something
  for (a batch of just one node's own address never goes back to that
  node, which would waste one of the 2). The queue's length is kept in the
  stat counts, so until a batch is due the timer takes no lock.
- **Receiving:** from any connected peer, inbound too (a node's own
  address comes from it),
  carrying our challenge, with at most 10 addresses. Each peer has an
  allowance: 10 addresses at once, then one per 10 seconds (a new
  connection starts with 2, so reconnecting doesn't refill it), kept as a
  single "next due" time per peer (a token bucket in one field). Addresses
  beyond it are dropped, and an `ANNOUNCE` with none within it (or none at
  all) is dropped whole: unlogged, and not counted as hearing from the
  peer. Bitcoin limits addresses per peer to the same average rate. Those taken get the same filters as a `PEERS`'s, and go in
  untried. No reply, so no amplification.
- **Payload:** like a `PEERS`, less the address at the start: a 2-byte
  count, then 6 bytes per address.
- **The stat log** counts `AddrIn` (addresses taken from `ANNOUNCE`s) and
  `AddrNew` (of those, new to the book).
- **Known costs:** all addresses in a batch go to the same 2 peers (Bitcoin
  picks per address); spreading still grows exponentially. Our own address
  uses a little of each peer's allowance: if a full batch of 10 goes to a
  peer in the same second, its last address is over the allowance and
  dropped.

## Blocks between nodes

**Decided, implemented** (the network thread, see [Network and chain
threads](#network-and-chain-threads)). How a block gets from the node that has it to the
nodes that don't. A node that's behind gets the headers first
(see [Sync](#sync)); then the blocks. How the blocks are fetched in block
sync and once synced, and so whether the `TIP` keeps its section hashes, is
**Open** again: see [Sync](#sync).

Two principles shape it:

- **It works on any connection,** including very slow ones that come and
  go, and it never gives up: what has come is kept, and a block that's
  wanted is asked for again, however long that takes.
- **It's fast on fast networks** at the same time: how much is sent, and how
  fast, follows what the way to each peer is seen to bear, from blocks of
  about 420 KB (early blocks) to 2 MB (`block_bytes::MOST`).

The receiver sets the pace (a pull, as in the reference): it asks for parts
of a block, and the sender sends what it's asked for and keeps nothing of
who asked. Lost parts are asked for again. Nothing is sent that wasn't asked
for.

### The messages

Each fits in one packet, with the usual header (`seq` 0 and `count` 1 but
for `BLOCK_FRAGMENT`). Numbers are big-endian, like the header.

**`TIP` (10): "my chain ends here."**

| Offset | Size | Field |
|---:|---:|---|
| 0 | 22 | header: `id` the receiver's challenge, as `ANNOUNCE`'s is |
| 22 | 236 | the tip's header |
| 258 | 4 | its block's length in bytes: more than a header, at most `block_bytes::MOST` |
| 262 | 8 | the position the next output takes after the block: what the header states is the hash of it, the height, the state and the header before |
| 270 | 8 | the chain's work to the tip, rounded down to 56 bits: the top byte how far they're moved up (`target::Work::rounded`) |
| 278 | 24 each | the hash of each section of the block, in order |

The next position is what lets a node that has none of the chain hold the
tip's `statement` to its `before` (`Reach`, `src/reach.rs`), and so know
the chain's proof in the block is of the headers below it. A false one
doesn't hash to the `statement`. The work is a claim, for choosing which
chain to sync: it's held to the headers' when they've come, and a peer that
claimed more is banned. Rounded, so the `TIP` fits a packet; a claim is
never more than the work it's rounded from.

A block's **sections** are runs of 32 parts (44,096 bytes), the last
shorter: 10 for a 420 KB block, at most 46, so a `TIP` is 302 to 1,382
bytes. A section's hash is BLAKE3 under its own domain
(`Domain::Section`), cut to 24 bytes: 192 bits, so making a section that
matches another's hash takes about 2^96 tries, too many even for the
block's miner. The hashes aren't in the header, so the chain doesn't vouch
for them; the sender does. They let the receiver check each section as it
comes, and know who sent one that isn't what the sender said.

Sent to every connected peer when the tip changes (only after the block was
checked and applied, so a node never passes on a block it hasn't checked,
and an honest node's list is always the block's own), when a peer connects,
and every 30 seconds besides. It's also sent back to a peer whose own `TIP`
claims less work, at most once a second: a node catching up tells its tip
after each block it takes, so a `TIP` it lost (UDP drops them in bursts
while blocks come fast) comes again within a second, not at the next block
or 30 seconds on. One that comes within the second is answered when it's up,
unless a `TIP` with as much work as ours comes first. The receiver checks,
cheapest first:

1. the challenge, and that the length is a block's with a hash for each of
   its sections: a compare, which drops forged source addresses before any
   hashing;
2. whether it knows the header already: then it only notes that this peer
   has that block;
3. the header after our tip: whether what it states is how far the chain has
   come, by the next position the `TIP` says (one hash); whether it follows our tip
   (its time, and the result it claims against its target: two hashes); and its work,
   about 3 ms. Then it's our chain's next header;
4. another, of a chain of more work claimed than ours: whether what it
   states is how far the chain has come, by the next position it says (one
   hash), and its work, about 3 ms, once per new tip. Then it's a chain to
   sync (see [Header sync](#header-sync)).

The work proves the header is real; the challenge proves who sent it. Both
are needed: without the challenge, anyone could make us do 3 ms of work per
forged packet, and fill our record of who has which block with headers
replayed under another peer's address.

**`GET_BLOCK` (11): "send me these parts of this block."**

| Offset | Size | Field |
|---:|---:|---|
| 0 | 22 | header: `id` a new random request ID, chosen by the asker |
| 22 | 16 | the responder's challenge |
| 38 | 32 | the block's id (its header's) |
| 70 | 4 | its height |
| 74 | 4 | the rate to send at, in bytes a second |
| 78 | 2 | the most packets to send back to back |
| 80 | 1 | how many runs follow: 1 to 16 |
| 81 | 4 each | a run: its first part (2), and how many parts (2) |

At most 256 parts in all (about 350 KB). The challenge keeps a forged source
address from aiming our upload at someone else; the cap keeps one small
packet from calling up a whole block. Answered only for connected peers.
The responder sends the parts it holds at the rate asked, or slower if its
share for that host is less; it doesn't answer at all if it's too busy, and
the asker asks again.

**`BLOCK_FRAGMENT` (6): a part of a block.** The header's `id` is the
`GET_BLOCK`'s request ID, `seq` the part's index in the whole block, and
`count` how many parts the block has (306 for 420 KB, at most 1,463). The
payload is the block's bytes from `seq × 1,378`: 1,378 of them, but for the
last part, which may be shorter. So a part's place follows from `seq`
alone, and a part from any peer, of any request, in any order, goes
straight to its place. The receiver drops a part whose request ID it doesn't
know (a flood of made-up IDs costs a lookup, and makes no state), and one
whose `count` isn't the block's other parts'.

**`NO_BLOCK` (12): "I don't have that block."** The header alone (22
bytes), its `id` the `GET_BLOCK`'s request ID: never bigger than what it
answers. Sent for a block the responder doesn't hold (pruned below its
window, or never had). The asker asks the others, without waiting for a
timeout, and that peer no more, until a `TIP` of it says it may have the block by
now: one of the block itself, or of a later one on the chain the asker goes by. (A
node on its way from one chain to another has the blocks of neither for a while.
Until 2026-12-30 it was never asked again: so if each of a node's peers had said
so once, the block didn't come till another connected.) It's no mark
against the peer: having another chain isn't misbehaving.

### Following a chain

A `TIP` of the header after our tip: its block is fetched, and taken. One
of a chain of more work that doesn't go on from our tip: its headers are
synced first ([Header sync](#header-sync)), then its blocks are fetched,
forward from where the chains part. A chain that parts from ours more than
[`MAX_REORG`](#chain-storage) (1,008) back is refused, whatever its work:
the horizon is a checkpoint (**Decided** 2026-12-24). Header sync refuses
it as its headers go below the horizon, so nothing below is fetched; it
logs it once, and bans nobody, as its peers may be honest nodes on the
other side of a split. The last 8 tips refused are kept: a tip of one of
them is known at once, and a chain that goes on from one is refused as its
headers reach that tip. Where a chain parts from ours is where it leaves
ours: once our tip is on the chain synced, taking its blocks, it parts at
our tip, so a chain longer than a reorg is deep is gone over to however far
it goes. (A chain synced while it parted within the horizon is let go if our
tip moves off it, so it can't come to part below the horizon later; if it
did, it would be refused and forgotten the same way. A block of it that
comes whole all the same, after ours moved on, is let go: no more is
undone than can be.)

**A block that doesn't do what its header says** is refused, and the
chain through it. The chain's proof states how far the chain comes (the
height, the next position, the state, the header before), not the body
that takes it there, so whoever mines a block can pair a proof that holds
with a body that doesn't lead to the state its header says (or spends what
isn't there). It's only found as the block is applied. The body is the
header's (its `body` hash), so every copy is the same: the header is
false, not whoever sent it. So nobody is banned; the header and the
chain's tip are refused as above (kept with those, so a `TIP` of either is
known at once, and a chain through the header is refused as its headers
come), the chain is let go, and the block isn't asked for again. (Until
2026-12-26 this stopped the node's chain: one block's work could stop
every node that took it.) If it makes more or fewer outputs than its header
states, that's seen as it comes, before it's passed on: so whoever sent it
knew, and is banned for a while. (Until 2026-12-30 the header was kept then, and
the node waited for a block that couldn't come.)

A block is passed on as soon as it's here and all but that is known, **before it's
applied** (**decided** 2026-12-30): so it may have been told of and sent on by then.
Its header's work is always checked first, before the block is even fetched. Else
anyone could make up blocks for nothing, and have the network send them around. See
[threads](threads.md#passing-a-block-on-before-its-applied).

**Only real work stops mining** (**decided, implemented** 2026-12-30;
`World::look` in `src/keeper.rs`). A header costs its miner one block's work, or next
to nothing if it's the tip of a chain that isn't there, and whoever sends it may never
give its block. So headers say what's fetched, and only blocks say whether our miner
mines and what's taken. Without that, one block told of and withheld would stop every
node that heard of it, for good.

| What there is of a chain of more work | Our miner |
|---|---|
| Its tip, told of; its headers as they come | mines |
| Its headers, all checked, none of its blocks | mines |
| Its blocks as they come | waits, for at most a minute after each (`STALL`) |
| Its state, being taken | waits |

- **At the next height,** whichever block is here first is taken. While one told of is
  awaited, another's told of after the same block is fetched too, and ours goes on
  being mined: the first that's whole and holds is our chain's from then on. Up to 4 of
  the others are fetched at once (`BESIDE`), each with its header's work checked first;
  one more takes the place of the oldest.
- **A chain that's further on,** whose blocks don't come for a minute, is gone on
  without: we mine, and take the blocks and chains that others tell of after our tip
  (**beside** it). It's still wanted. Its blocks here are kept, and once they make more
  work than ours, or are as many as there's room for, or are all of it, ours beside it
  are undone and it's gone over to. It's let go once ours has as much work. Another
  chain is synced in its place only for more than half the work it would add, so that
  blocks after an old tip, cheap to make, don't displace one that's slow to come.
- **While its blocks come,** nothing beside it is fetched or taken. A node far behind
  would be sent cheap blocks after its old tip otherwise.
- A block counts as having come once: when it brings more work than any chain has had
  here since our tip last moved. So the same one sent again doesn't stop the miner for
  another minute, nor does going from one chain that's withheld to another and back.

(A node with only the first block, starting out, mines block 1 till the chain's blocks
come. At a main network's difficulty it won't find one. Mining takes little from the
header sync: 20,000 headers, about 20 weeks of blocks, are checked in 0.05 s, or in
0.12 to 0.20 s with all 12 cores busy; fetching them takes 4 s at 10 Mbit/s.)

A chain that parts within
the horizon but below the oldest block we can undo (a node that has taken the state
lately) is gone over to by taking the state at a point of it (see
[State download](#state-download)).

### Fetching

- **Rooms:** each block being fetched has a room of `block_bytes::MOST`
  bytes, a bitmap of the parts that have come (183 bytes), and who sent
  each part. `--fetch-rooms` of them (**implemented**, default 4, 1 to 64,
  about 8 MB, and as many again and one more for the blocks held till they're
  applied), made once. Parts go straight to their place. When every room
  is taken, the block that the chain of most work needs next goes first.
- **Two rooms more** (`KEPT_ROOMS`, 4 MB), that the chain's own blocks don't get: one
  for header sync (a tip's block, or a batch), and one for a block beside the chain
  (see [Following a chain](#following-a-chain)). A block that nobody gives holds its
  room for good, and there may be as many of those as there are rooms. Each of the two
  may have any other room that's free as well.
- **Lists:** peers that sent the same block's `TIP` with the same section
  hashes back that list. Honest peers all send the block's own. Up to four are kept for
  a block; another takes the place of one nobody backs any more, so one peer can't fill
  them all. The lists are ranked by how few turns they have had (below), then by how
  many peers back them, then by whether outbound peers do (we chose those, and
  strangers can't fill them), then by which came first. The top two get a room each;
  the rest wait. More than one list for a block is rare, and ends in bans for whoever
  sent a false one. Which list holds is never decided by its backers, only by the
  block's check.
- **No list is needed.** Once each list of a block has had a turn, or failed, or if
  nobody backs any, the block is also fetched as one with no list is: of any peer, one
  at a time, and checked against its header. So however many lists are false, and
  however many peers back them, whoever has the block is asked for it.
- **Turns.** Whoever hears of a block can tell of it with a list of its own making and
  then give nothing, or a part every few seconds; and so can a peer that's asked alone.
  None is banned for being slow, so what has a room (a list, or that one peer) has it
  for a turn, if another waits:
  - ten seconds at the least; longer only while parts come at 24 a second (about 270
    kbit/s, the longest block in a minute);
  - one second, if none of the peers to ask answers;
  - twice as long, at half the pace, for each turn before it that was too slow, up to
    80 seconds: so a slow way that's honest has the block in the end.

  Each list, and each peer asked alone, has a turn before any has two. A peer that gave
  way is also asked last for other blocks, till it has given one whole. What it sent is
  kept, and what it was asked for may still come, so where every way is slow turns cost
  next to nothing. Units of the state, and pieces of leaves and files, are each asked
  of one peer, and go by the same turns.
  (Until 2026-12-30 there were none: two false lists with more backers than the
  block's own, or four told of before it, or one false list that was the only one, kept
  a block away for good, for the price of repeating its header.)
- **The crew:** a room's block is asked of up to `--fetch-peers` peers
  that back its list (**implemented**, default 8 or `--max-peers` if
  that's less; at least 1, at most `--max-peers`). Anybody can connect and then
  answer nothing, so who's in it goes by what peers have done, in this order:
  1. who isn't quiet, and hasn't had a turn at this block yet;
  2. who told of a chain that has what's asked for; then who told of any; and who told
     of none is asked only if nobody else is left;
  3. who hasn't been slow, and hasn't gone quiet lately; then outbound first.

  Those of the first sort are asked by themselves, before any of the next: a silent peer
  given a share beside a good one would only hold that share up.
- **A crew has turns too.** If others have the same list and the crew's turn is over, its
  peers count as slow, and the next are asked; what the last were asked for may still
  come, but no longer keeps others from being asked for it. Who then sends a fair share of
  something whole isn't slow any more. Once all have had a turn, all may have another.
  (Until 2027-01-01 a crew was the first eight by their place in the table, and nobody in
  it gave way. So eight inbound peers that answered nothing kept the headers of a
  longer chain away for good, and with them every block; and 60 that told of a block
  held it up for 10 seconds. Tested with up to 60, in the simulator, and 20 beside a real
  node: `silent_peers_…` in `src/fetch.rs` and `tests/network.rs`.)
- **The first asks** share what nobody has been asked for out evenly, a
  run of whole sections to each peer where it fits, at most 256 parts (8
  sections) to an ask. So a 420 KB block of 10 sections, from a crew of 3,
  is about 4, 3 and 3 sections. An ask is also no longer than what the peer
  sends in about two round trips at its rate (and while a peer's way is
  being found, 16 parts, doubled for each ask that came), so its rate is
  seen again soon; the rest is asked in the next asks.
- **Up to three asks are out to a peer:** the next goes out while what's
  still to come from it would take two round trips, one for the ask to get
  there and one in case an ask is lost, so a way doesn't stand idle
  between asks, nor when an ask is lost. Those are for blocks and batches
  of headers; asks for units of the state are counted apart, up to 64 (see
  "State download"), so neither kind waits for the other's.
- **A peer that's done takes over:** a peer with room for an ask, and
  nothing left that nobody has been asked for, asks for the second half of
  what's missing of the slowest ask (by how fast its parts are coming), if
  it would have it sooner. At most two asks are out for a part, and the
  first copy to come wins. So a block never waits for a slow peer: it waits
  only while no one has sent.
- **Each section is checked as it comes:** when all its parts have come,
  its hash is held against the room's list. A section that doesn't match,
  all of it from one peer, means that peer sent other than it said: a
  [temporary ban](#bans), and the section is asked of another peer. One
  of parts from two peers is asked again whole from one, and whoever's
  parts differ from that copy, once it matches, is banned for a while. A
  bad part costs a section (44 KB), not a block. Only who told of a list is banned by
  it: a list nobody backs any more is asked of everyone, and if what they send doesn't
  match, the list is let go, not they.
- **Two rooms for one block share what they agree on:** each part of a section whose
  hash is the same in both lists is asked for once, of the peers of either, and is in
  both rooms as it comes; and what a slow peer of one was asked for, a peer of the other
  takes over. (Until 2026-12-30 only the first room asked for those, so a false list
  that differed in one section held up all the rest.)
- **When a room's block is whole,** it's checked as any block is
  (`block_check`). The first to hold wins: the block is kept, the other
  room is let go, and every peer that sent a list other than the block's
  is banned for a while (also if it was fetched with no list: its sections are hashed
  then). A block that doesn't hold, every section matching its list, means its list is
  false: the peers that back it are banned for a while, and its room goes to what
  waits. When every list has failed it's still asked for, with none. What stops that is
  the chain, as it goes on without the block (see
  [Following a chain](#following-a-chain)).
- **Blocks without a `TIP`**, a branch's earlier blocks fetched back through
  `before`, have no list: each is asked of one peer, and one that doesn't
  hold bans that peer for a while and is asked of another. The peer is one that told of
  a chain that has the block, if there's any: that's its tip, or the tip is of our own
  chain (of its headers), and the block is no higher. Of those it's the least busy one
  (fewest asks out, and not one gone quiet or slow), so with several
  rooms, as in sync, the blocks come from several peers at once. (Until 2027-01-01 what
  they told of wasn't looked at, so each silent peer was waited for in turn.)
- **A block with no list is spoilt once.** If a second peer sent some of it (the first
  went quiet, or gave way) and it doesn't hold, nothing says whose part was false. So
  from then on it's asked whole of one peer: first of the one most of it came from; and
  if that one gives way as well, the next begins again. One that doesn't hold then says
  whose it is. (Until 2026-12-30 a peer could send one false part, stop, and do so
  again, for ever.)
- **What has come is kept.** A timeout, a peer that went quiet, or another
  peer taking over, all leave the room as it is: only the parts missing
  are asked for again. A part is thrown away only with its section, when it
  doesn't match, or with its block, when the block is no longer wanted
  (the chain went on another way, say).
- **When an ask is over:** when its last part has come (what's missing
  before it was lost), or a part of a later ask to the same peer (a peer
  sends its asks in turn, but pieces of aux leaves and files after all else:
  so one of those coming says that a block's ask was lost only two round
  trips after it was sent), or when nothing has come for twice the round
  trip and a few parts' time (between 100 ms and 10 s). An ask behind
  another to the same peer isn't judged until it's at the front. What's
  missing goes back to be asked for, and a part that comes late for an ask that's over
  isn't taken. But if it's the first of an ask nothing had come for, it says how long
  that peer's next is to be waited for: on a way so slow that one part takes longer than
  two round trips (under about 115 kbit/s at 100 ms), nothing would ever be in time.
  (Until 2026-12-30 nothing was, and such a peer was never heard.) The network
  thread sleeps until the first of these is due, those asks counted that
  were just sent or just came to the front. (Until 2026-12-28 they weren't:
  a lost end of an ask was seen only after a second, for each block. Tested
  in virtual time: 5 ms of loss, at any moment of a 420 KB block's coming,
  costs it less than 250 ms.)
- **Never giving up.** A peer that sends nothing, and hadn't been heard
  from lately when it was asked, is asked again after longer each time (half
  a second, doubled, up to a minute), while the others are asked meanwhile. What was
  wanted first is asked for first, as a peer is asked for little at once: what it doesn't
  give isn't to stand before the rest.
  A peer is let go from the crew only for one that answers; one that is
  the only one stays. A temporary ban on the only peer delays the block,
  but it isn't given up. None is banned for being slow, only for what it
  sends.

### How fast

Kept for each peer, from one block to the next, by what comes and not by
what's lost (as BBR does it):

- **Delivered:** for each ask, the bytes after its first part over the time
  from its first part to its last. The best of the last 10 asks is what the
  way delivers: what's lost at random lowers an ask's, but not the best.
- **Beginning:** the rate asked for is twice the best, until the best stops
  growing by a quarter for three asks. It starts at 2 Mbit/s. (An ask
  that came as fast as it was asked to, sent before the last doubling,
  isn't one of the three. With many small asks out at once, as for units and
  pieces, those ended the doubling early.)
- **Then:** a quarter under the best for one ask, to empty what the doubling
  queued on the way; the best for six; a quarter over for one, to find more
  room; and round again.
  The faster rate is kept till an ask is sent at it, so it's always tried.
- **The round trip:** from an ask sent with no other out to its first part:
  the last, and the least of the last 10 s. It sizes asks and the waits.
- **Each `GET_BLOCK` says the rate, and the burst** (4 ms at the rate, 1 to
  128 packets), so the sender spaces its packets out to it: it never bursts
  into a slow way, and at 1 Gbit/s its timer needn't tick for each packet.
- **A lost part** is only asked for again: on Wi-Fi or a cellular way, parts
  are lost whatever the rate, and falling back for each would leave a way
  that has room standing idle.

No fixed rate caps the whole node unless its operator sets one
(`--serve-rate`, bytes a second, off by default); each host has a fair
share of what we send, so many asking at once share our upload, and don't
multiply it.

**[agreed]** There's no limit by default, and no other rule for new nodes, each of which
takes the whole state (about 50 bytes an output): an operator whose upload is small, or who
pays for it, sets the rate. At 10 MB/s a node sends at most 26 TB in 30 days. Payments have
half of it while all else wants the rest, so it has to be over twice what they take, or
they wait ever longer. At 30 payments a second, each asked for by 15 peers, they take about
3 MB/s. Measured with a full block every 20 s besides, on one machine, as new nodes took
the state (2027-01-01):

| Rate | New nodes | 99 of 100 payments whole within | The longest | A part of a block, the longest |
|---|---|---|---|---|
| 6 MB/s | none | 0.20 s | 0.42 s | 14 s |
| 6 MB/s | 2 | 0.35 s | 0.74 s | 18 s |
| 6 MB/s | 8 | 2.2 s | 5.3 s | 23 s |
| 10 MB/s | 8 | 0.09 s | 0.20 s | 12 s |

So 10 MB/s or more is for a node that many ask, such as a seed.

### Serving

**Decided, implemented** (`src/serve.rs`, on threads of their own: see
[Serving threads](#serving-threads); as the reference's `serve.rs`, but with
the pace the asker sets, and jobs that are only what was asked). What's served
is a **resource**: a block, a transaction, a batch of headers, a unit of the
state, a whole file, or all of a block's leaves. Each ask is a
job, which waits in a line of its host (an address; on the machine itself, the
address and port, as every node there is at one address). What isn't there is
answered `NO_BLOCK` at once.

- **A few hosts at once for each resource** (`--serve-peers`, 1 to 64, default
  8), in the order they came to it.
  So where many ask for the same new block, a few have it soon and can send it
  on, where all would else have it late and together. Different resources don't
  wait for each other, so a payment isn't held up by a block that many want.
  (With 8 hosts in all, whatever they asked for, a node with 240 peers kept
  payments waiting up to 1.5 s after each block.)
- **A turn** lasts until a host has had a share (a block's parts, 1,463) or two
  seconds (`TURN`) while others wait, and then it goes to the back; or until it
  has nothing more of that resource. (With only the share, a few hosts asking a
  part a second, as slow as a node asks, held every turn for 24 minutes each.)
- **Nearly done, it finishes:** a host that would be sent all it has asked for within
  half a second more (`FINISH`), at its pace, goes on until then. Nobody has a place
  for longer than the two and a half seconds. (A full block at 1 MiB a second takes
  1.9 s. Hosts a little slower than that went to the back with the last of it missing:
  of 24, none had the block to pass on for six seconds.)
- **Back soon, first in line:** a host may ask for more of a block once it has
  what it was sent. If that's within a second (`BACK`), it goes on with the turn
  it had, before those that wait. No place is kept for it meanwhile. (With its
  place kept for that second, the last of 24 hosts had a block after 5.3 s, and
  now after 1.2 s.)
- **Two lines a host:** one for transactions, and one for all else, each sent in
  the order asked. A node that downloads takes a part that comes as a sign that
  what it asked for before is over, so those stay in order; it asks for
  transactions apart from them.
- **What the chain needs first:** in a host's line, its asks for aux leaves and
  files (`GET_LEAVES`, `GET_FILE`) wait behind its others.
- **At the pace asked:** a host served sends its first job's parts at the
  job's rate, a burst at a time. Sending that falls behind (a thread woken
  late) catches up 50 ms at the most, so it never bursts into a way after
  a pause. With `--serve-rate`, what's sent in all is held to it too, the
  hosts served sending in turn: those sent transactions and those sent anything
  else have half each, if both want it.
- **Only so much at a time:** the thread sends about 64 packets of transactions
  and 64 of all else (`AT_ONCE`), takes what was asked meanwhile, and goes on
  from there. (When it sent all that was due, 15 files of a new block for 8
  hosts each made one round of it 50 ms long, and a payment waited for two or
  three of those.)
- **Bounded:** 67 jobs a line, as many asks as a peer has out at once
  (3 for blocks and 64 for units: `fetch::ASKS_EACH`); an ask past that
  isn't answered, and is asked again as lost parts are. (With fewer, a
  peer far away asking for many small units had asks dropped, each one
  lost doubling its wait: a 4-second stall in the simulator.) No place is kept by coming first: an ask
  of a node that has fewer waiting than another of its host, by more than
  one, takes the place of that one's newest.
- **Memory:** a job is the ask, about 100 bytes; the parts are cut as
  they're sent, from what's read whole: 8 blocks or batches, 2 MB each, and 64
  units and pieces, about 110 KB each; 23 MB in all, used at startup. Nearly
  everyone asks for the same block, so it's read once. With all of a kind in
  use, the next waits for one. A transaction is in memory already.
- **From the store:** blocks of any branch it keeps; batches of the chain
  to one of its last 1,009 headers (`store::Reader`). A tip it's moved on
  from, or a block it doesn't have, is `NO_BLOCK`.
- **Read later:** what has to come from the disk is read by another thread, and
  sent once it's come. Others are served meanwhile. If it went before it was
  read, the answer is `NO_BLOCK` then.

Tested on its own (the pace, the turns, the shares, full lines, the rate
in all, catching up, a peer gone, nothing allocated), and as every peer of
the simulator: the fetch and header sync tests are served by it.

**Request IDs** are the ask's slot (2 bytes) and 14 bytes of a keyed hash of
the slot and how many times it was used, under a key only the node knows: a
part is matched to its ask in one look, and nobody else can make an ID that
matches.

**Proving it** (**implemented**, `src/fetch.rs`, in the network thread): a
simulator in the unit tests of ways between nodes, each way how fast, how
long, how much it holds before it loses (about 50 ms of it), how many it
loses at random, and when it's down; and peers that send what they're asked
at the pace asked, some lying. With no clock and no sockets, every run the
same. What it shows:

| Way | Block | Comes in | At most the way allows |
|---|---|---|---|
| 10 Mbit/s, 20 ms, 1 peer | 420 KB | 0.48 s | 0.34 s |
| 10 Mbit/s, 50 ms, 1 peer | 2 MB | 2.0 s | 1.6 s |
| 10 Mbit/s, 50 ms, 8 peers | 2 MB | 0.63 s | 0.2 s; most of it finding each way |
| 1 Gbit/s, 1 ms, 8 peers | 2 MB | 0.16 s, then 9 ms | about 3 ms |
| 56 kbit/s, 2 s, 10% lost | 2 MB | 353 s | 320 s |
| 56 kbit/s, 2 s, 10% lost, down for 5 minutes | 420 KB | 410 s | 360 s |
| 20 Mbit/s, 600 ms (satellite), 1% lost, 3 peers | 2 MB | 3.4 s | |
| 50 Mbit/s, 5 ms (Wi-Fi), 3% lost, 4 peers | 2 MB | 0.27 s | 0.08 s |
| 2 peers at 10 Mbit/s and 1 at 256 kbit/s | 420 KB | 0.36 s | the slow one alone, 13 s |

Fetching allocates nothing in any of them. The first block from new peers
is slower than the way allows, while each way is found; what's known of it
is kept for the next.

### The order of the work

1. The four messages (`src/packet.rs`).
2. Fetching and how fast, with no clock and no sockets, and the simulator.
3. Header sync (see [Sync](#sync)): `GET_HEADERS` and `HEADERS`, and the
   two fields `TIP` gained for it.
4. Serving blocks and headers from the store, paced (`src/serve.rs`).
5. A chain thread that owns the `Store`, `Fetch` and header sync, and
   serves: taking blocks, going over to a chain of more work,
   `--fetch-peers` and `--fetch-rooms`. The miner thread sends its blocks back
   to be checked and taken as any is. *(Done; two threads since: [Network and
   chain threads](#network-and-chain-threads).)*
6. Two nodes on 127.0.0.1: one mines, the other follows. *(Done: the
   follower takes each block about 0.1 s after it's mined, the first in
   0.85 s while each way is found; stopped for two blocks and started
   again, it synced their headers and took them within 1.3 s.)*

## Transactions between nodes

**Decided 2026-12-26**, but where marked **Proposed**; built. How a
payment gets from the node it's made on to the miners, and what each node
keeps of the payments waiting for a block: its pool. As in the reference,
the receiver pulls: a node says which transactions it has, and its peers
ask for those they want, as for blocks. Blocks hold no signatures, so a
transaction is relayed whole only until it's in a block; after that, only
its sender has it all.

**Sized for what consensus allows,** never for what our own miner proves.
A full block holds about 16,700 payments of one input and two outputs; our
prover gets through about 3,000 signatures in a block's time, a pool's far
more. The pool and the relay keep and pass on whatever a block may hold;
only our miner's own choice is held to its proving time.

### The relay rules

What a node checks of a transaction before it keeps or passes it on,
besides what a block's rules ask ([Transactions](transactions.md)). None is
a consensus rule: a block may hold what they refuse, and each node may set
its own.

| Rule | Default | |
|---|---|---|
| Size | at most 128 KiB (`--max-tx`, which may lower it, not raise it: 128 KiB is what `GET_TX` carries, 96 parts) | one signer and about 2,220 outputs, or about 4,150 inputs, or 20 signatures. Bitcoin's is 100 kvB, about 500 typical payments; ours is about twenty. |
| Floor | 25 units a byte of the transaction (`--min-fee`), counted as 6,344 bytes at the least | a payment of one input and two outputs, 6,400 bytes, pays 160,000 units (0.000016 coin) |
| Dust | each output at least 160,000 units (`--dust`) | about what spending it alone costs at the floor: 12 + 6,246 + 30 bytes |
| Inputs | at least one, and they come to at least the outputs | |

**The fee is by the byte** of the whole transaction, signatures and all:
they're nearly all of its bytes, and what a prover pays for. (Bitcoin
counts signatures at a quarter, as blocks keep them and the outputs don't;
ours aren't kept at all, but they're what proving costs.)

**One that no key signs pays as the smallest payment does [built, 2026-12-28].**
What spends from a [policy](policies.md) may need no signature, and be as short as 190
bytes. But it takes a transaction's place in the pool, and in a block's proof, as any
does. If it paid for its bytes alone, whoever wanted to could fill the pool's 21,156
places for a 33rd of the price. So wherever a fee is set against bytes (the floor, what
goes when the pool is full, what's mined first), it counts as 6,344.

**How they compare,** at the same market cap as Bitcoin's (say $1T), with
half our supply out (367.92 million coins, in 7 years: $2,718 a coin): a
payment at the floor pays $0.043, where Bitcoin's pays $0.067 at its old
floor of 1 sat a byte and $0.0067 at its new one of 0.1 (v29.1); dust is
$0.043, where Bitcoin's is $0.14 to $0.26 (294 to 546 sats). Both are
settable, so they can be lowered as Bitcoin's were if the coin's value
calls for it, without a fork.

### The pool

**Decided:** on a thread of its own, the [mempool thread](#mempool-thread), so a
payment never waits for a block being applied; all its memory made at startup.

- **Size:** `--pool-size`, by default 128 MiB of transactions' bytes: about
  20,000 payments, more than a full block. **Proposed:** besides it, room
  for as many transactions as the smallest payment leaves (6,344
  bytes: 21,156 by default), and for a pool's inputs, at most one for every
  256 bytes of it (524,288 by default), indexed by the position they spend.
  **[agreed 2026-12-27]** And for the names its transactions reveal or
  update, at most one for every 1 KiB of it (131,072 by default), indexed
  by the name. The pool is full when any is. **[built, 2026-12-30]** The bytes are
  kept in cells of 256, each transaction's wherever there are free ones, so none is
  ever moved and a full pool is as quick as an empty one: 0.035 ms for each payment
  put in, where moving the others up took 24 ms and 61 at the most.
- **Admission,** cheapest first:
  1. not known already: in the pool, or seen lately (**Proposed:** one id
     for every 2 KiB of the pool, 65,536 by default, of those taken,
     refused, let go or seen in a block);
  2. it reads, holds to the relay rules above, and its fee is at least the
     floor's;
  3. room: when the pool is full, it must pay more a byte than the least
     that's in it, which then goes, as many as it takes;
  4. what it spends: if it shares an input with any in the pool, it takes
     their place only if its fee is at least theirs together, and the
     floor's on its own bytes besides (replacement by fee, as in Bitcoin
     and the reference); otherwise it's refused. **[agreed 2026-12-27]**
     The same for a name it reveals or updates that one in the pool does:
     a name, like an output, is changed by one transaction at a time, and
     changed again only once a block has the first, as the record it
     changes is the one the state has. Commits don't stand in each
     other's way: a block takes one, the best paying;
  5. its signatures: 0.06 ms each, so checked on the mempool thread. **[2026-12-28]**
     Before the state, as anyone may list thousands of other people's outputs:
     3,290 of them, 64 KiB, took 117 ms to look up. Now only their owner can have
     that done;
  6. against the state at the tip, as the next block would be held to it:
     each input there, unspent, of its signer's key, of the value and memo
     it says; each reveal's commitment kept in its slot, in its time, and
     its name not registered; each name it updates registered, its owner
     one of the signers or policies; and what its policies ask of the next
     block's height, and of how old its outputs are in it. What's refused
     for the state isn't kept as seen, as a block may change it: see what
     comes early, below.

     **A few at a time [proposed, built 2027-01-02].** One of 128 KiB may spend 4,158
     outputs, all of them its maker's but for the last, which isn't there. It's refused
     only once all are looked up, which takes 0.15 s; and as that's not for good, and costs
     its maker nothing, it can be given again and again. So whatever spends more than 32, and
     all that comes from a peer that isn't [trusted](#relaying), is held to the state 32
     lookups at a time, in turn with the others that are, and with other peers' packets
     between. There are at most 10,000 such lookups a second, whoever sends what: 31 to
     43 µs each, so less than half of the thread's time. A trusted peer's payment never
     waits for them. If a block comes meanwhile, it's begun again.
- **No chains of unconfirmed transactions:** a block can't spend what it
  makes, so the pool doesn't keep what spends what's in it.
- **A block taken:** what spent any of the block's inputs goes, to a shelf
  (**Proposed:** a sixteenth of the pool, 8 MiB by default, the oldest
  going first). **A block undone:** what
  spent its outputs goes; then what's on the shelf is held to the state
  again, and what holds comes back. Our miner's transactions undone with a
  block can come back only that way, or by their sender sending them again.
  What's held for a height that an undone block takes back stays, and our
  miner passes it over until the chain is as high again. How the pool follows
  the chain while more comes in is under [Mempool thread](#mempool-thread).
- **What comes early waits [proposed, built 2026-12-28].** A transaction is
  quicker to pass on than a block, so one sent as soon as a block allows it
  gets to other nodes before the block does. Each would refuse it, and as no
  peer tells of one twice, it would stay with its sender. So one that a peer
  was asked for, and that only the state is against, is kept, once its
  signatures are seen to hold: in room of its own (a 128th of the pool,
  1 MiB by default, or 166 payments). After each block it's held to the
  state again; if it's taken then, peers are told of it. It matters most for
  what waits for a height or an age, as a wallet sends that the moment it's
  due.
  - **What can't come isn't kept.** Each output it spends must be there now,
    as it says, or have a position that no block has reached yet: then a
    block on its way may make it. One of a position before that was spent,
    or never was so, and no block to come changes that. What waits goes too
    once a block has spent what it was to spend.
  - **The room is shared out by host.** An output that no block has made yet
    costs nothing to make up, and nobody can tell it from a real one before
    its block comes. So when the room is full, whichever host has the most
    in it loses the first of its own, what it's just sent counted. Whoever
    floods it only pushes out what they sent themselves, and another's
    payment waits undisturbed. Tested: three hosts at once sending ten times
    what there's room for, and one payment of a fourth's still there, and
    taken when its block comes.
  - What it's worth to an attacker is little in any case: a payment pushed
    out is still held by its sender, and by every node that has the block
    already.
- **Expiry:** 14 days in the pool, as in Bitcoin and the reference
  (looked for once a second); then
  the id is refused for 14 days more (**Proposed:** kept with the others
  seen, so for as long as they're kept).
- **Not saved** when the node stops: the wallet gives it its own again as
  it starts.
  (The reference wrote its whole pool every 30 seconds: about 180 GiB a day
  when full.)

### The messages

**Proposed.** As for blocks: each in one packet but for the parts, numbers
big-endian.

**`HAVE` (18): "I have these."** The header's `id` is the receiver's
challenge; then up to 38 entries of a transaction's id (32) and its length
in bytes (4). Sent only for what's in the sender's pool.

**`GET_TX` (19): "send me these parts of this transaction."** Laid out as
`GET_BLOCK` is, with the transaction's id where the block's is and a height
of 0. A transaction is at most 96 parts.

**`TX_FRAGMENT` (7): a part of a transaction,** as `BLOCK_FRAGMENT` is of
a block, answering a `GET_TX`: its `id` the request's, `seq` the part,
`count` how many. (Until now `TX_FRAGMENT` was to be pushed unasked.) After the
transaction's own bytes may come 48 more: a stamp, and the salt that ties it to
the first signature ([Stamps](stamps.md#whats-sent)). Its length in `HAVE`, and the
fee it needs, count them. They're no part of its id or of a block. So two peers can
have copies of one id with a stamp and without: if one's refused for what's only
its copy's, the next peer that told of the id is asked for its own.

**`NO_BLOCK` (12)** answers a `GET_TX` too: "I don't have that one".

### Relaying

**Decided:** announced by id, the receiver asks; each peer told of what's
new to it. **Proposed:**

- **Telling:** what the pool takes is told to every connected peer that
  doesn't have it, in a `HAVE` every 250 ms; a peer that connects is told
  of the whole pool, eight `HAVE`s (304 ids) every 250 ms, by their places
  in it (not the best paying first: that would take a list of the
  pool for each peer). One keeps its place while it's held, so all that
  stays is told, whatever a block takes out between two turns. (Until
  2026-12-30 it was in the order of the heap, in which one that goes
  moves another: a peer that connected as a block came wasn't told of some.)
  For each peer, the last 4,096 ids it was told of or
  told us of are kept, as 8 bytes of a keyed hash, with an index, so
  nothing is told twice (about 12 MB for 256 peers).
- **Asks' IDs** are the ask's room (1 byte) and 15 bytes of a keyed hash of how many
  asks there were, under a key only the node knows, as for blocks. A false answer bans
  the peer it's from, so nobody else is to be able to make one. (If they were a count,
  anyone could learn it by telling a node of an id and reading the ask that comes, and
  then have it ban another of its peers with one forged packet.)
- **Asking:** an id told of is asked of one peer that told it, all its parts at
  once, at 1 MiB/s. If that peer sends nothing for 2 s (half a second, if there's
  another to ask), hasn't sent all of it in 10, answers `NO_BLOCK` or goes, it's asked of
  another, and begun again: a transaction's parts all come from one peer. At most 32
  transactions are being fetched at once, 4 from any one peer: rooms of
  96 parts, 4.2 MB in all. At most 4,096 ids wait to be asked for, 64
  first told of by any one peer. Of a length below the smallest
  transaction (190 bytes), or above `--max-tx`, an id isn't asked for.
- **Who's asked [proposed, built 2027-01-02].** Anyone can be the first to tell of a
  payment, and then not give it. So peers that have given payments come first:
  - A peer is **trusted** once it has given one that the pool took. It's asked for as
    many at once as it has given, up to 4. Each time it doesn't give what it's asked for,
    or gives one that the state is against, that's halved, down to none.
  - What a trusted peer tells of is asked of it at once, whoever told of it before.
  - **The others** are asked only for what no trusted peer has told of, one payment at a
    time each. One that failed since it last gave anything is asked only for what nobody
    else has told of within a second. Together they have half of the 32 rooms at most,
    and half of the places to wait, an equal part each: 8 with 256 peers.
  - All that told of a payment are remembered, a bit for each, and asked in turn. So
    however many don't give it, whoever does is asked in the end.

  Until then the first 8 that told of a payment were remembered, and asked in the order
  they told. Ten connections that told of each payment first and gave none all but
  stopped them: [what the load test found](load-test.md#what-it-found).
- **The queue:** transactions' messages (`HAVE`, `TX_FRAGMENT`) go to the
  [mempool thread](#mempool-thread) by a queue of its own (1,024 packets), so they
  never crowd out blocks', nor wait for them. `GET_TX` is answered by the
  [serving thread](#serving-threads), as `GET_BLOCK` is, at the asker's pace, from the
  pool.

### Penalties

**Decided:** banned, with the usual steps (10 minutes, an hour, 6 hours, a
day), only for what an honest node never sends: a transaction that doesn't
read or isn't in its one order, one whose commitment isn't the id asked
for, a signature that doesn't hold, or parts that don't agree. Nothing for
a fee or an output below our rules (other nodes may set theirs lower), an
input that isn't there (it may have been spent in a block we haven't seen),
a full pool, a replacement that loses, or one already known. The cheap
checks come before the state and the signatures, so a refused transaction
costs little. But a peer that gives one that the state is against, or doesn't give one that
it told of, isn't [trusted](#relaying) as much after that, and is asked later than others.

### Mining from the pool

**Decided:** our miner takes the best paying first, as many as a block may
hold and its prover can prove in time. **Proposed:** `--mine-leaves`, by
default 3. It's how many leaves a block's proof may have
([the proof](proof.md#proving-transactions-before-the-block-is-known-agreed)):

- **The root's leaf,** which every block has: whole transactions, at most 16, of 15
  signers, 32 inputs and 64 outputs in all. It has none that change a name or spend from
  a policy.
- **Two for each 64 signatures more,** 256 inputs and 256 outputs: one that proves the
  transactions, and one that does to the state what they do. So a block has 1, 3, 5 or
  more leaves, and 2 is as 1.

A transaction that doesn't fit is passed over for the next, and the reward takes the
fees. The leaves are counted as the prover cuts them. The reward always has room.

**What spends from policies goes last in the block [built, 2026-12-28],** as it's proven
in leaves of its own: in the middle of the rest, each would end a leaf that has room to
spare. If the leaves before have no more room, what's left in the policies' leaves goes
to ordinary payments. A miner with `--mine-leaves 1` mines none that spend from
policies or change a name.

The miner chooses them itself, on its own thread, as it [begins a
block](#choosing-what-a-block-has). It has room for 1,024 changes, 192 policies and
4 MiB of transactions, made at startup: our prover is for small blocks, and a block of
more is any other miner's to make.

### The order of the work

1. The pool, with the relay rules and admission. (Done, on the chain thread;
   on a thread of its own since 2026-12-30.)
2. Taking blocks and undoing them: the pool and its shelf follow. (Done.)
3. `HAVE`, `GET_TX` and `TX_FRAGMENT`, the queue, and fetching. (Done.)
4. Our miner filling blocks from the pool. (Done.)
5. The wallet, in the node, and a test of nodes passing payments on and
   mining them. (Done: see [The wallet](transactions.md#the-wallet); run
   on the dev network, two nodes, a payment sent at one's prompt, mined
   and taken by the other.)

## Sync

A node that's behind, or new, has four things to do, in this order
(**Decided**):

1. **Header sync:** every header, from genesis to the tip of the chain of
   most work. A year of them is about 12.4 MB.
2. **The state** at the sync point, 144 blocks (a day) below the best
   header, checked against the state root in its header. Only if the node
   is 288 (two days) or more behind the best header: a new node with a
   chain that long, or one that's been away. Closer than that, the blocks
   are fetched, from genesis for a new node of a short chain. Twice 144, so
   a node that has just taken the state, 144 behind, isn't far enough
   behind to take it again. How: see [State download](#state-download)
   (**Decided**).
3. **Block sync:** the blocks after the sync point, or after our tip:
   fewer than 288, 60 MB to 576 MB. Each is checked and taken in turn.
   **Open:** how they're fetched (see below).
4. **Once synced:** a block every 10 minutes, 420 KB to 2 MB.

**Where it's kept.** The headers synced go to `sync.dat` (see [Chain
storage](#chain-storage)): the chain to the tip, above where it parts from
ours. While
it's there it's the chain header sync goes by, and a `TIP` of the header
after its last is taken onto it. The blocks are fetched along it. From a
state download the store is made anew: the headers below the horizon to
`headers.dat`, the rest to `blocks.dat` (with no blocks below the sync
point, so no reorg goes below it until 1,008 blocks are taken), the state
last. `sync.dat` stays until the blocks after the sync point reach its tip.
A sync that's cut short before the chain is linked begins again: the headers are cheap.

**Open: fetching blocks.** A block is split over the crew now, with each
section checked against hashes the `TIP` lists. Whether that stays, or the
header commits to the section hashes, or a block is split with no hashes and
checked whole (who sent a part that differs from a copy that holds is then
known, and banned), is to be decided with block sync.

### Header sync

**Decided, implemented** (`src/header_sync.rs`, through `src/fetch.rs`;
in the network thread). Down from the tip, never up from genesis.
Going up, the headers can't be held to the tip until they reach it: a liar
can send a branch that looks right header by header and never gets there.
(Bitcoin goes up, holding each header to its work, and still had to add a
pass that only counts the work before it keeps any.) Going down from a tip
that's proven, every header is held to the one above it as it comes.

1. **The tip.** A `TIP` of a chain claiming more work than ours: its work
   (about 3 ms), and that what its header states is how far the chain has
   come with it, by the next position the `TIP` says, so the chain's proof is
   of the header before it. The tip claimed to have the most work is synced;
   up to four are kept to sync after. A peer backs one tip at a time: its
   last `TIP`'s.
2. **Its block,** for the chain's proof in it (about 4 ms): the work of
   every header below the tip was done. The proof doesn't hold them to their
   targets or times; that's left to the headers. A tip is cheap to make
   (any height, any work claimed, one header's work at the easiest
   target), so one whose block doesn't come mustn't hold header sync up:
   once nobody connected claims it, it's let go; and if its block hasn't
   come in 60 s (`ANCHOR_WAIT`), it's let go and those who claimed it are
   doubted. A claim of a peer not doubted goes first, whatever the work a
   doubted one claims, both in which tip is synced and in which of the
   four kept gives up its room. Nobody is banned for it (our own way may
   have been down), and a peer is no longer doubted once a tip it claims
   has a block that holds. A block sent that doesn't hold bans its sender,
   as any does.
3. **Batches of 2,048 headers**, from the top down: the batch with the tip's
   `before` first, the heights from a multiple of 2,048 up to the next or
   the tip. Each is fetched as a block is (`fetch.rs`): from every connected
   peer that hasn't said it's not on that chain, split among them, paced, and
   taken over from a slow one. Batches above our tip are fetched up to four
   at a time; below it, one at a time, as ours is likely soon met.
   A chain can go while its headers are fetched: the peer that told of it goes
   over to another, and then nobody has it. So it's let go once nothing of them
   has come for 60 s (`HEADERS_WAIT`), if another tip is waiting, or if every
   peer connected has said it isn't on that chain. (With neither, our own way
   may be down, and it's waited for.) While another is waiting, a batch is to be
   whole within 10 minutes (`BATCH_WAIT`), so parts sent one a minute don't hold
   header sync for good. Those who claim it still are doubted, as above. And at
   any stage it's let go once our own chain has as much work as was ever claimed
   for it.
4. **Each header is checked as it's linked**, from the top of a batch down.
   It's the one whose id the header above names, or it's false: its part's
   sender is banned, and what that peer sent and wasn't checked is dropped,
   in every batch, and asked of others. A batch below one not yet linked
   waits for it. As a header is linked, the one 11 above it is held to its
   rules: its height, its target (from the header below it), what it claims
   its work comes to against that, and its time against the 11 below. Its
   work is added up.
5. **Done** at the first header that's ours, at its height (genesis at the
   least): the chains are the same below it. The headers above it not yet
   held to their rules are, with ours below. The chain's work is ours to
   there and what was added up. Whoever claimed more is banned. If it's more
   than ours, the headers kept are the chain (`Chain::synced`); if not,
   they're dropped.

A header that breaks its rules, a linked header whose height isn't its
place, or a chain that doesn't begin with our genesis, isn't a chain: all
that told of it are banned, and what was kept of it goes.

**`GET_HEADERS` (13)** is laid out as `GET_BLOCK` is: the block's id is the
tip's, and the height the batch's first, a multiple of 2,048. Its parts are
`HEADERS` (14): 5 whole headers each (1,180 bytes), the last part fewer, so
each can be checked by itself; 410 parts at most. A peer not on the chain
to that tip answers `NO_BLOCK`.

**Kept:** in `sync.dat` (see [Sync](#sync)), in the order they're linked, the highest
first.

**Measured** in the simulator (`fetch::tests`), 10,000 headers (2.4 MB),
from genesis, at 10 Mbit/s and 50 ms to each peer:

| Peers | Took |
|---|---|
| 4 | 1.0 s |
| 3 | 1.3 s |
| 2 | 1.5 s |
| 3, and one at 1 Mbit/s, 300 ms, 1% lost | 1.7 s |
| 3, and one that sends every part false | 1.2 s, the liar banned |
| 2, the liar and the slow one | 2.1 s |
| 1,000 headers, one peer at 56 kbit/s, 2 s, 10% lost, down for five minutes | under 7 minutes |

## Configuration

**Decided, implemented** (`src/config.rs`). Every option is a command-line
flag (`tabminer --help` lists them). They can also come from config files,
named on the command line with `@<file>`:

```text
# node.conf
--listener 0.0.0.0:8080
--peer 203.0.113.5:3737
--peer 198.51.100.7:3737
--data-dir /var/lib/tabminer
--debug
```

- **One option per line, as on the command line**, so options copy between
  the two; short flags work too. The value is the rest of the line, so a
  path may contain spaces, and one pair of quotes around it comes off, as
  a shell would take them off. Nothing else is special: no escapes, and `#`
  starts a comment only at the start of a line. Blank lines are skipped,
  and so is a UTF-8 byte order mark.
- **Files are read in the order named.** An option set twice across the
  files, or twice in one, is an error that says where both are, except
  `--peer` and `--seed`: their values from every file add up.
- **The command line overrides the files**, wherever the files are named:
  `--listener 0.0.0.0:8081` on the command line beats `--listener
  0.0.0.0:8080` in a file. On the command line itself, a repeated option's
  last value wins. `--peer` and `--seed` add to the files' values.
- **Relative paths are from the current directory**, in files as on the
  command line.
- **Not in files:** `--help`, `--version` and `@<file>` (files can't load
  other files). `--help` and `--version` on the command line read no file.
- **Errors say where,** like a compiler's: `node.conf:3: --listener expects
  an address like 0.0.0.0:3737`. The location is kept beside the error,
  not inside its code, so `Code` stays flat.
- **Limits are checked once everything is read,** so the command line can
  fix a file's combination (e.g. raise `--max-peers` above a file's
  `--max-outbound-peers`).
- The startup log lists the files read (`config_files`).

## Logs

**Decided, implemented** (`src/config.rs`, `src/logger.rs`).

| Log | Default file | Sync | Written by |
|---|---|---|---|
| main | `main.log` | yes: shared, behind a lock | every thread: the reader, the timer, ... |
| request | `request.log` | no: one owner, no lock | the request-log thread |
| stat | `stat.log` | no | the stat thread |

- **Options per log:** its path (`--main-log`, `--request-log`,
  `--stat-log`), `--<log>-max-age` (default 1 hour) and `--<log>-max-size`
  (default 1 MiB). Sizes take `K`, `M` or `G` (powers of 1,024), e.g. `10M`;
  ages take `s`, `m`, `h` or `d`, e.g. `30m`. A log's age is by the wall
  clock, so time asleep (a laptop's lid shut) counts; a clock set back
  begins it again. Whether a log is sync is fixed
  by the code, not configurable.
- **Where a log goes**, in order of precedence: its own path; else
  `<--logs-dir>/<name>.log`; else `<--data-dir>/<name>.log`. Relative paths
  are relative to the current directory.
- **The data directory** (`--data-dir`) defaults to Bitcoin Core's
  conventions: `~/.tabminer` on Linux, `~/Library/Application
  Support/Tabminer` on macOS, `%LOCALAPPDATA%\Tabminer` on Windows. It's
  created at startup if missing, readable by its owner only (mode 0700 on
  Linux and macOS). One that exists keeps the permissions it has.
  `--logs-dir`, by contrast, must already exist.
- **What a log can't be** (**Decided**: the node stops with an error). A
  directory, or a file in a directory that doesn't exist. Anything else that
  isn't a regular file, like `/dev/null`, or a link, even to a regular file:
  rotating the log would rename it, for the whole system if the node runs as
  root. Another log's file, since
  each would rotate it away from the other. The node's own `.lock` or
  anything in `state/`. Two nodes given the same `--logs-dir` aren't caught:
  give each its own.
- **What's in the data directory:**
  - `.lock`: locked (std's `File::try_lock`) for as long as the node runs, so
    a second node given the same data directory fails to start
    (`DataDirInUse`) instead of overwriting this one's state. It's an OS
    lock, so it goes when the process does, however that ends; the empty
    file stays.
  - `state/`: one file per kind of state, so each can be laid out for its
    own access pattern: `peers.dat` (the [address
    book](#address-book-peersdat)), and the chain's `headers.dat`,
    `blocks.dat` and `state.dat` (see [Chain storage](#chain-storage)).
  - `wallet.dat`: apart from the state, so it's easy to back up (see [The
    wallet](transactions.md#the-wallet)).
  - The logs, unless `--logs-dir` or a log's own path puts them elsewhere.
- **What goes where:** debug messages go to the main log and stderr
  (`log_all`); other messages, like a failed send, go to the file only
  (`log`). For now nearly everything is debug; later, events like receiving a
  block will be in the second group. At startup the node writes its whole configuration to the main log
  and stderr, then any warnings (e.g. that `--debug` is set, or that the listener is on a loopback address, from which peers or seeds beyond this machine can't be reached: Linux refuses those sends with "Invalid argument") and "Server is
  ready! [Started in N ms]": N is all the time from the moment "Server
  starting up at" gives to that line, whatever it went on, a password typed
  included. On stderr, `WARNING` is red unless the
  `NO_COLOR` environment variable is set (see <https://no-color.org>); the
  file always gets plain text.
- **After "Server is ready!", nothing goes to stderr without `--debug`**
  (**Decided**), except a panic, which goes to both: every message the running node writes uses `log` (the main
  log only), unless it's a debug message. No test checks this (unit tests
  throw stderr away, and capturing it would slow them), so it's kept by
  review: a new message uses `log` unless it's behind `--debug`.
- **Nothing an attacker sends can write to disk without limit**
  (**Decided**): the request log only has lines for senders whose address
  is proven, and their rates are limited (see
  [Liveness](#liveness-ping-and-pong)). Without `--debug`, the main log only
  gets error lines (a failed send or receive), each kind at most once a
  minute, with a count of the ones held back, and a line when our address
  becomes known or changes (which takes two of the peers we chose
  agreeing); and when it mines, mining's lines (ready, a line a block, and
  why it stopped, if it does): a block every 20 s or so. Deleting old archives is left
  to the operator (e.g. a cron job): archive names sort by time, and the
  write rate is bounded.
- **`--disable-request-log`** turns the request log off: no file, no queue
  and no thread. The stat log still counts requests. The other two logs are
  small and always on.
- **`--verbose-request-log`**, for debugging, gives the request log a line
  for every packet that comes or goes, on any thread, with its bytes in hex,
  so what came can be sent again (see [load testing](load-test.md)). It's
  the one option with which strangers' packets are written to disk, so the
  node warns as it starts. The lines have a queue of their own, of whole
  packets (12 MB at the default length), in place of the 24-byte entries'.
  **Without it none of that's made** (**Decided**): the reader, the timer
  and the network thread look once a packet at an `Option` that's `None`.
- **The request log** (`src/request_log.rs`) has a line for each packet the
  reader acts on from a sender whose address is proven: a PING it answers, a
  PONG it accepts, a HELLO echoing our challenge (completing a handshake, or
  from a peer that restarted, at most once a minute per peer), a `RESET` it
  acts on, a `GET_PEERS` it answers, a `PEERS` it asked for, and an
  `ANNOUNCE` with something within the sender's allowance. Introductions are answered but not logged,
  since anyone can forge one. Dropped packets (floods, bad headers,
  strangers, wrong IDs, over the per-peer limits) aren't logged. The line is `ip:port TYPE N ->
  RESPONSE LATENCY`, e.g. `127.0.0.1:3738 PING 1 -> PONG 11us`. The latency
  runs from the reader waking up with the packet to handing the entry over.
  - The reader hands entries to the request-log thread through a fixed-size
    queue (`--request-log-queue`, default 8,192) without waiting. If the
    queue is full, the entry is dropped and counted in the stat log
    (`LogDropped`).
  - **The request-log thread polls** (**Decided**): every 100 ms it writes
    everything queued, then sleeps for the rest of the 100 ms. It never
    waits on the queue, so the reader never has to wake it: handing over an
    entry is a few atomic operations, with no lock and no system call
    (measured: no `futex` calls in any thread over 1,000 answered `PING`s).
    The cost is that lines are written up to 100 ms late, and the thread
    wakes 10 times a second even when idle. The queue must hold 100 ms of
    entries, so the default 8,192 covers up to about 80,000 a second.
  - The line is stamped when the request-log thread writes it, not when the
    packet arrived.
  - Entries are 24 bytes (32 per queue slot, with the channel's counter),
    so the default queue is 256 KiB. Later, a rare
    entry that needs a whole packet (e.g. a block, about once every 10
    minutes) can carry it in a heap allocation made for just that entry, so
    the queue's slots stay small.
  - **Later:** the sender's peer state (`peer=`), and the packet's data in
    debug mode.
- **The stat log** (`src/stats.rs`, **Decided, implemented**): counts of
  what the node did. Every interval (`--stat-log-interval`, default 10
  seconds) a line for that interval; every 6 intervals (a minute, by
  default) the totals since startup under a header; and the first summary
  at startup. Lines are on whole intervals from startup by the wall clock,
  so time asleep counts: the line after a gap covers all of it and says how
  long (`3610s ending 01:00:30:`), and the uptime counts it. A clock set back
  is gone on from where the last line was.

  ```text
  Uptime: 0:01:00           Requests___Packets____AvgLatency(us)_Peers__Inbound_Seeking_SendErrors_LogDropped_Held___PeerDrops_AddrIn___AddrNew
  [2026-12-16 03:52:30:428] 1,983      66,689     3,765.0        4      2       0       0          0          0      0         12       3
  ---------------------------------------------------------------------------------------------------------------------------------------------
  10s ending 03:52:40:      25         25         243.7          4      2       0       0          0          0      0         0        0
  ```

  | Column | Meaning |
  |---|---|
  | `Requests` | packets acted on (one request-log entry each) |
  | `Packets` | all packets received, including dropped ones |
  | `AvgLatency(us)` | average from the reader waking with a packet to handing its entry to the request log; `-` if no requests |
  | `Peers` | connected peers, now |
  | `Inbound` | of those, ones that connected to us |
  | `Seeking` | fixed peers, dialed addresses and seeds we're introducing ourselves to, not yet connected |
  | `SendErrors` | failed sends, reader and timer |
  | `LogDropped` | request-log entries dropped because its queue was full |
  | `Held` | error lines held back by throttling (once a minute per kind) |
  | `PeerDrops` | connections dropped, for silence or a `RESET` |
  | `AddrIn` | addresses taken from `ANNOUNCE`s, within each peer's allowance |
  | `AddrNew` | of those, new to the address book (each passed on in turn) |

  - **Summaries are cumulative** (their latency is weighted by requests);
    interval lines are just that interval. The three peer columns are the
    current counts in both.
  - **Exact times:** each line is due at an exact multiple of the interval
    from the start, however long writing the last one took.
  - **Counted with atomics, no lock:** a counter only the reader writes
    (packets, requests, latency, log drops) is bumped with a plain load and
    store, as cheap as an ordinary write, so the reader's per-packet path
    gains no locked instruction. Counters the timer writes too (send
    errors, held lines, dropped peers) use `fetch_add`, only on those rare
    events. The stat thread reads them all without stopping either thread.
  - **The peer columns are atomics too,** so the stat thread never takes
    the peer table's lock. The table keeps its counts of connections there
    rather than in itself, changing them only with its lock held, on
    connects, state changes and drops (never per `PING` or `PONG`), so a
    plain load and store is enough. A line written while a fixed peer moves
    between connected and introducing may be off by one, for that line.
  - **Its own thread, locking nothing,** with a weak handle on the counters,
    so it exits once their owners are gone (in tests): the server with its
    peer table, then the timer at its next tick. Writing a line doesn't
    allocate.
- **The lock:** the reader takes the main log's lock only when it writes a
  line. Without `--debug` that's rare events, so the per-packet path doesn't
  lock; with `--debug` it's every packet, which is fine for diagnosing.

## Threads

A new design is up for review: [Threads, and the node under load](threads.md). What
follows is as the node is now, and as it was planned before.

```
            ┌──────────────── reader thread ─────────────────┐    ┌── timer thread ─┐
UDP ───────►│ recv_from (blocking) → check header            │    │ once a second:  │
socket      │   HELLO, PING, PONG: handled here              │◄──►│ introductions,  │
            │   everything else: worker = SipHash(id) % N    │    │ PINGs, expiry   │
            └──────┬──────────────────────────────┬──────────┘    └─────────────────┘
                   │ packet copied by value (try_send; drop + count if full)
                   ▼                              ▼
            ┌─ worker 1 ─┐       ...       ┌─ worker N ─┐  owns its messages:
            └─────┬──────┘                 └─────┬──────┘  reassembly, retransmit
                  └──────────────┬───────────────┘         requests, budgets, checks
                                 ▼
                       ┌── state thread ──┐   sole owner of chain/mempool;
                       └──────────────────┘   applies results in order
   ◄──►: the peer table, shared behind one Mutex held for nanoseconds
   replies: any thread calls send_to on its own copy of the socket
```

Today, beside the reader, the timer, the stat and the request-log
threads: a **network thread**, which owns the chain, and a **chain thread**, which
applies blocks to it ([Network and chain threads](#network-and-chain-threads)); a
**mempool thread**, which owns the pool ([Mempool
thread](#mempool-thread)); a **serving thread** and its four **disk readers**
([Serving threads](#serving-threads)); and unless `--no-mine`, a **miner thread** (see
[Mining, for trying the node out](#mining-for-trying-the-node-out)). And there are
**the prover's threads** (`src/par.rs`), one fewer than the machine has, which sleep but
for the moments a thread divides its work among them: the miner's proving, the [leaves a
block changes](#state-tree), and the pieces of a [state being taken](#state-download).
One thread has them at a time; another that asks meanwhile does its work itself. The
workers and the state thread drawn above were the first plan; [threads](threads.md) has
the one it's built by.

### Mining, for trying the node out

**Decided (2026-12-27):** a node mines unless `--no-mine`, paying its
wallet's address 0 (so `--no-wallet` needs `--no-mine`). With `--no-mine`
there's no miner thread, and none of the memory proving takes.
Mining starts a miner thread as the node starts. It makes the provers once, on the
prover's threads (some 8 s, and about 4.9 GB at the most), and then makes blocks one
after another:
each with the reward to the address, proven, its nonce found, written, and
then checked as any block is (`block_check`, the proof with it) before it's
applied to the state. Each is logged to the main log. Measured on 12
threads: a block every 20 s or so (proven in 19 to 20 s, its work 60 to
240 ms), 417 to 419 KB each.

The [network thread](#network-and-chain-threads) tells it each time the tip moves
(`mining::Post`): the tip's header, the times before it, and what our own leaves are.
That's a few hundred bytes. The miner reads and chooses all else itself, as
[below](#choosing-what-a-block-has). The block it makes it hands back
(`mining::Exchange`, behind a lock taken a few times a block), with the leaves it
commits to, to be checked and taken as any block is, and told of to peers. If it's told
of another tip while it chooses or searches for the nonce, it stops and begins on that.
If it's told while it proves a block, it finishes, and lets that block go, as it's of an
old tip. It isn't told to mine while a block is applied, while the blocks of a chain of
more work come, or while a state is taken; but it is while one's only been told of (see
[Following a chain](#following-a-chain)).

A block this node made that isn't one is a bug: it's logged, and mining
stops. So does a tip whose block's proof isn't one.

#### Choosing what a block has

**Implemented** (`src/choosing.rs`), on the miner's own thread, by [views of the
chain](threads.md#how-the-others-read-the-chain-while-its-written) of its own:

- **When:** as the miner begins a block, not as the tip came. So the block has what the
  pool took in up to then.
- **What it reads,** all at once, from the state after the tip and the tip's block: the
  state's hash and next position, and the path there, where the reward goes
  (`mine::AtTip`); the outputs that the transactions chosen spend, and the paths of all
  that the block changes; and the chain's proof in the tip's block, which it goes on
  from as it was received, as another node's would be. The block is made of that copy
  (`mining::Job`), so nothing of the chain is held while it's proven.
- **The transactions** are [the pool's](#mining-from-the-pool), and the
  [leaves](aux-leaves.md) are our own as they were when it was told of the tip, with the
  transactions' stamps.
- **If the state is after another block by then,** it makes nothing, and waits to be
  told of the next tip. It always is: whatever moves the state, a block taken or undone,
  has the network thread tell it again.
- **If the chain can't be read,** the chain stops, as when any thread can't.

Measured (a laptop, 2026-12-30), with a full pool of 16,500 payments: choosing takes 40
to 60 ms, and telling the miner less than 0.05 ms. Until then the network thread chose,
and was held 42 to 52 ms at each block.

### The dev network, for trying the node at scale

**Implemented** (`src/dev.rs`), only in builds with the `dev` cargo feature
(and the crate's own tests): a build without it has none of this, and a node
of the main network is held to everything it always was. A node is of the
dev network only when told `--network dev`; the options below are refused
otherwise.

- **Its first header** differs from the main network's: it began at the
  start of 2025, its target is the easiest there is, and it may begin with a
  state of many outputs, its root and next position in the first header and
  in where every chain's proof begins (`Reach`). Everything else is the main
  network's: the work, and the network blocks are proven of, so the proofs'
  names are too, and **blocks are proven for real** (unless told `--no-proofs`). No node of either takes
  a block of the other.
- **The first outputs** (`--debug-fill-outputs <n>` or
  `--debug-genesis-outputs <n>`) are made from their numbers alone, one every
  5 positions (about as many pieces as a chain of as many outputs has), the
  same in every node told the same `<n>`. With `--debug-fill-outputs`, the
  node writes them to its state as it starts, once (a node stopped while
  writing them won't start again: its state is half made). With
  `--debug-genesis-outputs`, it works out only their root, a piece and a
  list at a time as the state is sent, never holding them; it then takes the
  state from a peer at a sync point (see [State download](#state-download)).
  Both log the root, and how long it took.
- **A node whose state isn't its tip's** (one with only the root) asks for
  no block, and takes none it's told of, until it's taken a state: no block
  could go onto it. Only the dev network has such a node.
- `--debug-sync-every <k>`: sync points `k` blocks apart (1 to 144), so a
  state is taken after a few blocks rather than 288. Every node of a dev
  network is to be told the same.
- `--blocks <h>`: mine to the height `h`, and no further (not with `--no-mine`).
- `--no-proofs`, for load tests: blocks are taken whether or not the chain's
  proof in them is one, all else of them checked as ever, and mined with
  bytes of a proof's size in its place. The node warns as it starts. Nodes
  that weren't told it take none of these blocks, and ban who sends them, so
  it's all of a dev network's nodes or none.
- `--debug-block-every <time>`: mine no block sooner than this after the last
  (with `--no-proofs`, 10 s if it isn't given; not with `--no-mine`).
- `--debug-fill-blocks <n>` (with `--no-proofs`; at most 100,000): the node makes
  a chain of `<n>` blocks as it starts, once: each of its reward alone, ten
  minutes after the one before by its time, from the start of 2025. They're the
  same in every node told the same. A node still gives out the last 1,008, so those
  are as long as with a proof, and their work is done; of those before it gives
  only the headers, whose work is for the chain's proof to state, so it isn't
  done. Nor does each wait for the disk. So a year of them takes about a minute
  to make.
- `--debug-full-blocks` (with `--no-proofs`, and `--debug-fill-outputs`): each of those
  blocks is as full as one may be, and so is each that the node mines, for as long as it
  runs. It spends 25,402 of the first outputs, from all over the state and each once, and
  makes as many. Once all of those are spent, it's the turn of the ones those blocks made,
  and so on: so the state stays as large as it was. Those mined have a full slot of stamps
  too.

**The full sync test** (`tests/scale.rs`, `a_fresh_node_takes_a_large_state`)
runs two nodes, each its own process, at 127.0.0.1: one writes the first
outputs and mines 6 blocks, its sync points 2 apart; then a new node, with
only the root, takes the state at 4 from it, by the chain's proof, and the
blocks 5 and 6. It fails if the new node takes another state, or a block
below the point, or doesn't reach the tip, or goes over a memory bound
(`TABMINER_SCALE_MEMORY_MOST`, 488 MB of 2^20 bytes: the 512 MB we say one needs). It reports, as `SCALE` lines, how
long writing the state, the root, mining, taking the state and syncing took,
each node's disk, and the most memory each had (`platform::memory_of`). CI
runs it at 2 million outputs for every push, and every night on every
platform at 180 million (`scale.yml`).

**The full blocks test** (`tests/scale.rs`, `full_blocks_are_applied_on_a_large_state`)
runs two nodes likewise, without proofs, both with the same first outputs in their
state: one makes ten full blocks as it starts, and the other takes them from it. It
fails if the other doesn't take each in turn, if one isn't full, or over the memory
bound. It reports how long the other took to apply each, which every node also logs
(`Took block …, applied in 0.612 s`): from having the block's bytes and its proof
checked to having all of it on the disk. On a laptop, at 2 million outputs, that was
0.33 s half the time (2026-12-31, with outputs of 44 bytes: 31,499 spent a block). CI
runs it at 2 million outputs for every push, and
every night on every platform at 180 million. (The storage benchmark,
`tests/store_bench.rs`, times the state alone, with blocks of other kinds too, and
undoing them.)

**The long run** (`tests/long_run.rs`) is of nodes that run on, for as many hours as it's
told: to see that nothing grows, and nothing gets slower. One node mines a full block
every 10 seconds, and another follows it. Now and then that's killed, and started again a
few blocks later; and now and then a new node comes, takes the state and the blocks from
it, follows for a while, and goes. It fails if one of them stops, has another block than
the miner, or falls more than 5 behind; if the memory of one that follows grows by more
than 8 MB, or passes what we say one needs; if its files still grow once it has the 1,008
blocks it keeps; or if a block takes three times as long to apply in the end as it did at
first. CI runs it for 5 minutes for every push, and for 5 hours every week (`long.yml`),
which is some 1,500 blocks.

**The header sync test** (`tests/scale.rs`, `a_new_node_syncs_a_year_of_headers`)
runs two nodes likewise, without proofs: one makes a chain of a year of blocks
(52,560), and a new node syncs its headers, takes the state at the sync point, and
the blocks after it. It fails if the new node syncs to another tip, takes a
block below the point or misses one after it, or goes over the memory bound. It
reports how long making the chain, the headers, the state, the blocks after it and the
whole sync took, and disk and memory as above. On an x86-64 laptop, both nodes on it: the headers (12 MB)
in 0.1 to 0.2 s and all of it in about 3 s, or 1 to 1.4 s and 6 s when the OS drops
many packets. CI runs it for every push, and every night on every platform.

**The channels test** (`tests/channels.rs`) runs three nodes, and payment channels
between wallets that are peers of them: see
[Channels between real nodes](policies.md#channels-between-real-nodes).

### State download

**Implemented** (the network thread fetches it: `src/keeper/take.rs`, by
`src/fetch.rs`; the [chain thread](#network-and-chain-threads) puts it in:
`src/lot.rs`). It follows (`tmp/z`) closely: the
state goes in fixed pieces of the tree, each checked on its own; any synced
peer serves it, from its live state and a record of what's changed since;
and what's taken goes to a file of its own, put in place when it's whole.
Where it differs, it says why.

**When** (as decided above). When the best header is 288 (twice
`SYNC_EVERY`) or more above our tip, or the chain of most work parts from
ours below the oldest block we can undo, but within 1,008 blocks of our tip
(a deeper fork is refused, its blocks too, and logged once: see [Chain
storage](#chain-storage)). Otherwise the blocks are fetched. A block of
ours on that chain isn't one to undo: once a node has taken the state, it
fetches the blocks after the point. 288 is in the protocol, not a flag: a
node with a lower one would take the state again just after taking it.

**The sync point.** Every 144th block (`SYNC_EVERY`): the highest multiple
of 144 that's at least 144 below the best header. So it's 144 to 287 below,
and a node that has just taken it isn't 288 behind. *Differs:* the reference
syncs to exactly 144 below the tip (`--sync-point`). With points on a grid,
every server serves the same one, and each keeps what that takes for one
point at a time (below). So `--sync-point` goes, and 144 is part of the
protocol. For a fork below what we can undo, if that point isn't above
where the chains part, it's the highest multiple of 144 on the new chain;
if there's none, nothing is taken yet. (So the store never makes itself at
a point whose header is its own.)

**Trust.** Header sync has already held every header to a tip whose chain
proof was checked, and that proof covers every block below, the state of
each included. So the sync point's header is trusted as it is: its `state`
is the root of the tree at it, and its `statement` binds the next position
(`Reach`). Nothing else of the block at the sync point is needed. (The
reference fetches that block's proof; ours is the tip's, already checked.)

**What's sent: parts of the tree, by place, not pages.** A page's layout is
each node's own business, and page numbers aren't the same from node to
node, so the tree is cut at fixed heights instead: 41 (the whole tree, the
top), 35, 29, 23, 17 and 11, six apart. A unit is the part of one of those
heights at an index, and is one of two forms, by how many outputs the part
has at the point (**Decided** 2026-12-27):

| Form | When | Holds | Most |
|---|---|---|---|
| piece | the part has at most 2,048 outputs (always, at height 11: it has 2,048 places) | its outputs: a count (2 bytes), then each output's place in the part (as many bytes as its height takes: 2 at 11, 3 at 17 and 23, 4 at 29, 5 at 35, 6 at 41) and its 56 bytes | 126,979 bytes |
| list | it has more | the hashes of its 64 parts six levels down | 2,049 bytes |

- Each unit begins with a byte saying which (0 a piece, 1 a list). The top
  is the next position at the point (8 bytes) and the roots of the names
  and the slots there (32 each), then its piece or list: so at most 127,051
  bytes, 93 parts.
- **What's sent goes by the outputs, not the positions.** A unit has as many
  outputs as a piece can, however far apart they are: so the download is
  about 50 bytes an output (at 180M outputs, about 9 GB), whether the chain
  has used 200M positions or 1.9 trillion (as full blocks would for 1,007
  years). With fixed pieces of places, as the reference has, a chain whose
  outputs are spread thin would be sent as millions of nearly empty pieces,
  and the lists of them would grow with every position ever used: our first
  version (heights 34, 22 and 10, pieces of 1,024 places) did, which at full
  blocks would have made the download and the lists grow without bound.
  Outputs arranged to make it worst (each list's parts just over a piece's
  worth, spread over 64) cost more units, not more bytes: about 9.6 GB at
  180M outputs.
- **Which form follows from the state,** so every node sends the same bytes
  for a unit, and two peers' units fit together. A server finds which by
  reading at most 2,049 outputs of the part, however many it has. A
  receiver takes either form where it's valid (a list is always valid, as
  its hashes come to the part's): a peer that sends lists where pieces are
  due only makes more units.
- Only what's below the next position is sent: a list stops at the last part
  that begins below it, and the rest are empty, with hashes known; a piece
  has no output at or past it.
- A part whose hash is that of an empty part is never asked for.
- Each unit is checked against the hash its parent unit gave it, the top
  against the header's `state` (with the names' and the slots' roots it
  carries: `H44(outputs || H38(names || slots))`). So a bad unit is caught
  when it's in, and costs only itself.
- *Differs:* the reference sends every piece's root in one blob checked
  whole, from one peer: about 28 MB at 180M outputs, and it has no room for
  roots past 64 MB, about 2.1 billion positions. That's a flaw of the
  reference's: a bad blob is caught only when it's all in, and is fetched
  whole again from another peer; and past those positions it stops. Ours
  are units of at most 100 KB, each checked as it comes, from any peer.
- The receiver makes its own pages from the outputs, so it never takes
  another node's layout.
- On the wire, a list is its parts' hashes in order, exactly as many as
  begin below the next position; a piece is its count, then its outputs by
  place, each place above the one before it. All else is refused.
- **The next position comes with the top** (**Decided** 2026-12-24), as
  the reference's comes with its roots: the receiver needs it to hold each
  list to its length, and to apply the block after the point. The header
  doesn't hold it as it is, only in its `statement`, so the top's is held
  to that: one hash, of it with the header's height, state and header
  before (`Reach`), before the rest of the top is taken. 8 bytes and one
  hash a download.
- **Implemented** (`src/state_unit.rs`: units, their forms and the
  receiver's checks; `State::unit` reads one at a point, from the live tree
  and the pasts, allocating nothing). Served (`GET_STATE`, below), and
  asked for by the network thread.

**The names and the slots** (**Decided** and **Implemented** 2026-12-27, the
slots as they are now 2026-12-28: `src/state_unit.rs`, `src/past.rs`,
`src/state.rs`, `src/state/take.rs`). The state is three trees: the outputs,
the names, and the blocks' slots (see [Policies](policies.md#the-slots)); a
header's `state` is of their three roots.
So the names and the slots are sent too, as units of their own trees:

- **The roots come with the outputs' top,** held to the header's `state`
  with the outputs' root that top comes to. Then the names' top and the
  slots' are asked against the roots it gave.
- **The names** go as the outputs do: units of heights 127 (the whole
  tree), 121, … down to 7, six apart; a piece if the part has at most 512
  names (a name's place, as many bytes as its height takes, 16 at the top,
  and its 128-byte record: at most 73,731 bytes), else a list of the
  hashes of all its 64 parts (there's no next position: none is known
  empty). A part of height 7 has 128 places, so it's always a piece. Which
  form follows from the state, so every server sends the same bytes.
  Grinding names to crowd a part costs units, not bytes.
- **The slots** go the same way: units of heights 16 (the whole tree of
  65,536 slots) and 10; a piece if the part has at most 1,024 (each slot's
  place, 2 bytes, and what it keeps, 76: at most 79,875 bytes), else a list
  of the hashes of its 64 parts. A part of height 10 has 1,024, so it's
  always a piece. So a chain of up to 1,024 blocks has its slots in one
  piece; a longer one a list and as many pieces as it has begun, 64 at the
  most.
- **Taking them:** the names taken begin as the live names, sharing every
  page, as the outputs do, and the same rule holds: a change to either
  never frees a page the other has. The slots taken likewise. The swap is
  when the three trees' hash is the header's `state`; what goes then is the
  live names and slots and the pasts' trees, freed a batch at a time with
  the rest.
- **Serving them at a point:** a past also keeps (in the names page, not
  the root record) the names' and the slots' roots at its point; each
  name changed since, with its record there (zeros for one revealed since:
  no record is zeros), only in the latest past before the block, from what
  it had before the first block that changed it; the hash at the point of
  each part of the names (heights 7 to 121) a block after it changed, in a
  tree of its own of 32-byte hashes; and the slots' top at the point as it's
  sent, with each piece of them as it was there, once a block after it
  changes one, each in a page of its own (at most 80 KB). (A block writes its
  own slot and takes the commitments out of at most five, so few pieces
  change: one or two between points.) A name's record at a point is the first
  past's from its on, by height, that has the name, else the record now:
  names are only ever taken out by undoing the block that revealed them,
  so every name at the point is there now. A piece of the names is read
  from the live names, skipping those revealed since (at most 5 a block),
  so it reads no more than a piece's worth and those.
- **Sizes:** at most about 264 million names in 1,007 years (5 reveals a
  block), about 38 GB to send at the very most; the slots, 5.1 MB, which is
  all there ever is of them. A past's
  names are bounded by the blocks since its point: under full blocks of
  updates (about 12,200 a block), a past of 288 blocks keeps about 500 MB
  of records and about 3 GB of hashes, as the outputs' would under full
  blocks of spends.

**Fetching.** Each unit is asked of one peer, `GET_STATE` (the sync point's
block id, the unit's tree, height and index, and runs of parts, as
`GET_BLOCK` asks), and answered in parts of 1,378 bytes, `STATE`.

**`GET_STATE` (15)** (**Implemented**: `src/packet.rs`; served by
`src/serve.rs` from `store::Reader::unit`, at the pace asked, as blocks are):

| Offset | Size | Field |
|---:|---:|---|
| 0 | 22 | header: `id` a new random request ID, chosen by the asker |
| 22 | 16 | the responder's challenge |
| 38 | 32 | the sync point's block id |
| 70 | 1 | the unit's tree: 0 the outputs, 1 the names, 2 the slots |
| 71 | 1 | the unit's height: of the outputs 41 (the top), 35, 29, 23, 17 or 11; of the names 127, 121, … 7; of the slots 16 or 10 |
| 72 | 16 | the unit's index among those of its height, little-endian: below 2^(the tree's height − height) |
| 88 | 4 | the rate to send at, in bytes a second |
| 92 | 2 | the most packets to send back to back |
| 94 | 1 | how many runs follow: 1 to 16 |
| 95 | 4 each | a run: its first part (2), and how many parts (2) |

A unit that isn't one of a tree's is refused. A unit is at most 93 parts
(127,051 bytes), so a run past that is refused. **`STATE` (16)** is a part of the unit's bytes as
`BLOCK_FRAGMENT` is of a block's: `seq` the part, `count` how many, 1,378
bytes but for the last. A unit is never empty (a piece has its count; a
unit of the outputs past the point's last output is never asked for, and
isn't served; their top always is).
The responder serves a point it keeps a past of; else it answers
`NO_BLOCK` at once. When all its parts
are in it's checked whole; a bad one is a strike against its sender, and is
asked of another peer. A peer that doesn't serve that point answers
`NO_STATE`, so the asker knows at once. It's a `NO_BLOCK` packet (the same
type, which already answers blocks and headers), so there's no new type for
it. (The reference doesn't answer, and
lists that as open.)

- The crew: each unit is asked of one connected peer at a time, the least
  busy, as a block with no list is (`src/fetch.rs`): first of those whose tips are of our
  chain of headers. So a bad unit is all of one peer, and that peer is banned. A peer that
  answers `NO_STATE` isn't asked again for any unit of that point, till it tells of
  another tip of our chain: it may have it by then. One that goes quiet is let go, and
  another asked.
  (Until 2027-01-01 any peer was asked, and each again for each unit. Beside 60 that
  hadn't the state, one that had took 9.8 s in the simulator to give what it gives
  alone in 1.3; now it takes no longer.)
- Top-down: the top, then, depth-first, each part where what's taken
  differs from its list. Up to 256 units at once, in rooms for units of
  their own (`fetch::UNIT_ROOMS`), beside the blocks'. Any but one of
  height 11 may come as a list, so one of those is asked beside others only
  if what's yet to fetch has room for its 64 parts and those of every other
  asked that may be a list (room for 16 lists' parts), and alone if not. So
  what's yet to fetch stays bounded: 1,376 parts, made at startup.
- A part empty at the point is emptied in what's taken, a batch a commit, up
  to 4 each time the chain thread is given a lot (below). So is one where
  what's taken has more than 2,048 outputs, before its piece is put: so
  putting a piece never reads more than a piece's worth of what's there. A
  lot with more than that to empty comes back as it is, and is given again.
- **Many small units at once, bounded by bytes.** A piece is about 19 KB
  as the scale test's are (410 outputs), 100 KB at the most; a list 2 KB.
  So a unit's room holds no bytes of its own: they're in a pool of 8 MiB
  shared by the rooms, in chunks of 4 parts, taken as its parts are asked
  and given back as its length is known and as it's done. A unit whose
  length isn't known is first asked for as many parts as units have been
  coming in, and a half more; the rest, if any, next. Up to 64 asks for
  units are out to a peer, the window (two round trips of what's to come,
  as for blocks) saying how many; a unit waits for its room in the pool if
  there isn't any. In the simulator, 1,024 pieces of 12 KB over ways of
  100 Mbit/s: from one peer 50 ms away, 17.6 s with three asks a peer and
  16 rooms of 128 KB (each ask counted as a whole unit's most), 1.8 s now;
  100 ms away, 34.7 s and 2.7 s; from eight, 3.5 s and 0.58 s, and 6.6 s
  and 1.3 s. (The first second or so is the rate rising, as for a block.)
  At 256 rooms and a 100 ms way, that's up to about 2,500 pieces a
  second, more than the chain thread puts in.
- Rooms and the pool are made at startup: 8 MiB, and under 1 KB a room.
  Nothing allocates while a state is taken (tested from the top to the
  blocks after).
- While a state is taken, no blocks are fetched nor `TIP`s' blocks taken,
  and mining is off (the node is syncing). If the point goes on (the best
  header passes the next multiple of 144 plus 144), the units asked are
  let go and the new point's top asked: what's taken goes on toward it.

**Where it's taken: in `state.dat` itself, beside the live state**
(**Implemented**: `src/state/take.rs`, with `Beside` in
`src/state_tree.rs`). No second file, and nothing copied. The rules (**Decided** 2026-12-24): no
transaction that grows with the state or with a reorg's depth, so a synced
node's store is never held for long; and every cost (the download, the
writes, the disk) grows with how far the state at the point differs from
ours, not with the state's size.

- **Two trees.** The state's file keeps, beside the live state, the tree
  being taken at the point (its height, block id and next position). It
  begins as the live tree: the same root, every page shared. The page file
  never changes a page in place, so nothing is copied.
- **A lot of pieces a commit.** Units that have come wait in a **lot**
  (`src/lot.rs`), and the chain thread puts them in the taken tree together
  in one commit, which writes only the pages they change: up to 32 pieces,
  or what's come once nothing more is asked, or after the first has waited
  100 ms. A lot with a list in it goes at once, as what's to be fetched next
  depends on that. So the disk syncs a lot's, not a piece's: at 180M
  outputs there are 88,000 pieces or more, and a commit is two syncs. A power cut
  loses at most two lots, which are fetched again.
- **Two lots:** one is filled as the other is put in, so units are asked for
  and read meanwhile, and the network thread does all else it does. What
  comes while both are full waits in its room, and is taken once one is put
  in.
- **Measured** (a laptop, 10M outputs, 2026-12-30), beside the network thread
  putting them in itself, as it did: taking the state 9.6 to 9.8 s, where it
  was 10.0 to 10.6 s. What's asked at the prompt meanwhile, half within 0.07
  ms and all within 12 ms, where it was 8 ms and 37 ms. On a disk made slow
  (20 ms a sync), half within 0.2 ms, where it was 100 ms. The network
  thread's longest step is 3.7 ms.
- **Pieces are checked a lot at a time, on the prover's threads**
  (`par`). As a piece
  comes it's only read (laid out as a piece is, in order, below the next
  position), and its room freed. As the lot is put in, every piece's hash is
  worked out at once, one piece a part; one that isn't its list's isn't
  put, but fetched again, and the connection that sent it all, if one did,
  is banned. A list is held to its hash as it comes, and to what's taken by
  the chain thread, which says what parts of it differ.
- **One rule for both trees:** a change to either never frees a page the
  other still has. A tree's layout depends only on its outputs, so a shared
  page is the one at the same place in both, and that's one look down a
  path.
- **The live chain goes on** meanwhile: blocks are applied and undone,
  pasts are kept, and its points are served, until the swap.
- **What's left is where the taken tree differs from the lists:** top-down,
  a part whose hash the taken tree already has is done. So a restart, a new
  sync point (the best header passes the next multiple of 144 plus 144)
  and a reorg below the point while it's at it all go on from what's there,
  with nothing fetched twice. A node that's behind, or on the other side of
  a reorg, fetches only what's changed between our state and the point; a
  new node, everything.
- **The lists aren't kept.** After a restart, those still needed are asked
  for again: a few MB at 180M outputs (at most about 180 MB, were they
  arranged to be the most), and fewer, since the parts already right are
  skipped.
- **A server still on the other chain answers `NO_STATE`,** since units are
  asked by the point's block id: no strike for being on another branch.

**The swap,** when the taken tree's hash is the header's `state`
(`Store::swap`, **Implemented**):

1. One commit of `state.dat`: the taken tree becomes the live state, at
   the point's height and id, with no undo records and an empty past there
   (so the node serves the point it took). The old tree, the old undo
   records and the pasts go on a list to free. This is the moment it's
   swapped.
2. The rest of the store is made from `sync.dat`, which is synced to the disk
   before any of this (`sync_file::Reader`), by steps that can each be done
   again: the final headers (to 1,008 below the point) are appended to
   `headers.dat`, a run at a time with one sync each; the heights below them
   go from `blocks.dat`; and the point's last 1,008 headers go to
   `blocks.dat` in one commit, headers only, no blocks (`GET_BLOCK` for one gets
   `NO_BLOCK`). (One at a time, they took about 2,000 syncs: 11 to 26 s on CI's
   Windows machines, 2026-12-31.) After a power cut, opening the store finds the state's tip
   isn't in `blocks.dat`, and makes the rest again, mending the end of
   `headers.dat` first: from the first header that isn't whole or isn't the
   chain's.
3. `headers.dat` is never cut back: a chain we go over to parts from ours
   within 1,008 blocks of our tip (a deeper one is refused), so every final
   header we have is on both. Those below where `sync.dat` begins are ours.
4. What's on the list to free goes a batch at a time (`State::tidy`), with
   commits of their own: never all at once. (Of the old tree, only the
   pages the new one doesn't share.) If there are blocks to apply, one goes
   between each batch and the next. Mining goes on meanwhile. A new state
   can't be taken until it's all gone.
5. `sync.dat` stays: the blocks after the point are fetched along it, as
   block sync does now, and it goes once they reach its tip.
6. The chain thread does the swap, and reads `sync.dat` by itself. **Nothing
   is written to that file meanwhile:** a `TIP` that comes isn't heard (peers
   tell of theirs again, every 30 seconds and as they hear of ours), a batch
   of headers waits in its room, and header sync goes on after. All else goes
   on.

**Giving up.** If the chain the point is of isn't the one of most work any
more and none is to be taken, the taken tree goes on the list to free. The
live chain never stopped.

**A reorg below the sync point soon after.** A node that has taken the
state has undo records only from its point up: none at first, 1,008 after
a week. So a chain of more work that parts from ours below the point but
within 1,008 blocks of our tip is taken as above, at the new chain's
point. Deeper than 1,008 blocks, it's refused, as any is (see
[Chain storage](#chain-storage)).

**Serving: the state as it was at the sync point.** `state.dat` keeps only
the live state, so each node keeps, in `state.dat`, a **past** for a sync
point: what's changed since it. **Implemented** (`src/past.rs`, kept by
`src/state.rs`; served by `src/serve.rs`).

- **The outputs spent since it** that were there at it (their place below
  its next position), by place, until the next past's point: a spend is kept
  once, by the latest past before its block. The outputs at the point are
  those live now below its next position, and those spent in its past and
  the later one, since a place is never used twice.
- **The hash at the point of every part** (of heights 11, 17, 23, 29 and
  35) **a block after it changed,** written by the first block that
  changes it, from the hash before. Any other part's hash is what it is now.
- So a piece is read from the live tree and the past, a few pages; a list,
  from the live tree's node pages, with the past's hashes in place of those
  that have changed.
- It's kept as blocks are taken, in the block's transaction: a block adds
  what it spends; undoing a block takes that out again.
- Both are trees on the state tree's pages, laid out as it is, but with no
  hashes worked out (they'd be most of the cost, and nothing uses them).
- **A reorg** (to the deepest, 1,008 blocks): undoing the block at a point
  drops its past. Taking the new chain's block at that height starts the
  past of the new point there, empty, as the tip reaching a point does, and
  the blocks after fill it. So right after a reorg, a node serves the new
  chain's point. A point below the fork keeps its past.
- **Two at a time:** the past of the point being served, and of the next,
  which begins empty when the tip reaches it. At 288 above a point, the
  next is the one served, and the old one goes.
- A node that has just taken the state begins a past at the point it took
  (`State::begin_past`): what it has is the state there.
- *Differs:* the reference keeps spent outputs in its live tree, marked
  dead, for the 1,008 blocks it can undo, with each block's old piece hashes
  in its undo record, and makes a view of a height from them when asked
  (limited to a few views every 8 s). Ours costs only what's changed in at
  most 288 blocks, and there's nothing to make when asked.
- **The cost to a node:** each block also writes what it spends to the
  latest past, and the hashes of parts it changes for the first time to
  each; the disk the outputs spent in up to 288 blocks take, below the undo
  records' (1,008 blocks of the same). Measured (`tests/store_bench.rs`, 2M
  outputs, both pasts begun just before, so nearly every part a block
  changes is new to them): a full block of payments 15% longer to take
  (1.36 s to 1.57 s), one of spends 12%, and the first after a restart
  about 1 s more, with the pasts' pages not in memory; the file 394 MB in
  place of 346. Serving is paced as blocks are.

**Sizes.** An early chain's state is a few KB: the top alone, as a piece,
up to 2,048 outputs. At 180M outputs, about 9 GB however many positions
the chain has used: from about 88,000 pieces (packed) to 5.6 million (each
of a list's parts just over a 64th of a piece), and a few MB of lists.
About 16 minutes from one server at the reference's pace, less from more.

**Decided** (2026-12-24):

1. The grid of sync points, every 144 blocks, in the protocol in place of
   `--sync-point`, with reorgs to the deepest (1,008 blocks) handled as
   above.
2. Pasts on servers, not the reference's dead outputs and views.
3. The units: each from one peer and checked whole. (**Decided**
   2026-12-27, in place of heights 34, 22 and 10:) heights 41, 35, 29, 23,
   17 and 11, each a piece if it has at most 2,048 outputs and a list of
   its 64 parts if not, so what's sent goes by the outputs, not by the
   positions the chain has used.
4. `NO_STATE` for a point not served, on the `NO_BLOCK` type.
5. The state is taken in `state.dat`, beside the live state and sharing its
   pages, a batch of pieces a commit, with the live chain going on until one
   commit swaps them; what goes is freed in bounded batches. No copy of the
   state, and no long transaction: copying it for a reorg would be a cost
   that grows with the state, and a long hold on a synced node's store would
   be a way to attack it.
6. The lists aren't kept on disk: they're asked for again after a restart.
7. A fork deeper than 1,008 blocks is refused (the horizon is a
   checkpoint): it stops a rewrite of history, and leaves no reason to try
   one, since it would only split the network.

### Network and chain threads

**Decided, implemented** (`src/networking.rs`, with its logic in `src/keeper.rs`; and
`src/chain.rs`). The network thread owns the chain: the store, `sync.dat`, header sync
and fetching. The chain thread applies blocks to the store and undoes them, which
takes seconds for a full one, and puts in the pieces of a [state being
taken](#state-download). It does nothing else. (Until 2026-12-30 they were one.)

The reader hands the network thread the messages of these (`TIP`, `BLOCK_FRAGMENT`,
`HEADERS`, `NO_BLOCK` and the like) from connected peers, by a queue of 2,048 packets
(about 3 MB, made once; what doesn't fit is dropped, and asked for again). It
sends through its own copy of the socket.

- **The store is handed over** to the chain thread with one thing to do: apply the
  next block, or undo the last; put in a lot of a state being taken, or swap that in, or
  free some of what went. It comes back, by the same queue as packets do, with
  what came of it. So there's never more than one thread that could write it, nor a
  lock. Meanwhile the network thread goes by what it knew of the chain before (`Known`:
  the last headers, their work, and how far the state comes).
- **Peers:** the peer table's connected ones, copied under its lock every
  250 ms, and when a packet comes from an address it has no slot for (no
  more often than every 50 ms). A peer whose challenges changed (it
  restarted) is a new one. A `TIP` must carry our challenge to the sender.
- **The chain it goes by** is the store's, and above where `sync.dat`
  begins, `sync.dat`'s: header sync keeps there a chain of more work, or
  the headers after the store's tip, told of in `TIP`s.
- **Blocks along it** are fetched in turn, from the first that isn't the
  store's: as many at once as there are rooms (`--fetch-rooms`), and held as
  they come, one more than that. None is asked for that there will be no room to
  hold. Each is held to its header, and its chain's proof checked, as it comes; the
  one after the store's tip is then applied, and those held after it, one at a time.
  Where the chain parts from the store's, the store's blocks are undone back to there
  once those of the other's that are here make more work, or are as many as there's room
  for, or all; never more than `MAX_REORG`. With the last block, `sync.dat` goes.
- **Which chain a `TIP` is held to:** that one; or, if its header is after the last
  block we have, or that chain's blocks have stopped, only as far as there are blocks
  (`Ours::here`).
- **A block is passed on before it's applied** (see [Following a
  chain](#following-a-chain)): up to 4 of them are read by the serving thread from
  where they're held.
- **A block mined here** is taken as any is, if it's after the tip and we're to mine
  (see [Following a chain](#following-a-chain)).
- **`TIP`s:** of the last block passed on, to each peer as it connects, to all when
  that changes, and to all every 30 seconds; and back to a peer whose `TIP`
  claims less work, at most once a second (`ANSWER_EVERY`). None of the
  first header, which has no block.
- **What needs the store itself waits for it:** beginning to take a state, which comes
  before the next block is applied. And the miner is told of the next tip once that's
  applied.
- **It never waits for the disk.** What it writes itself (`sync.dat`, leaves, parts of a
  file) it doesn't sync.
- **What's asked at the prompt** of the chain, the peers and aux leaves is answered here,
  by what was known of the chain before: so it doesn't wait for a block to be applied.
  What's asked of the wallet, the state or the pool is the [wallet
  thread](#wallet-thread)'s to answer.
- **Its wait** is on the queue, for as long as nothing is due, at most
  250 ms.
- A read or write of the chain's files that fails, on either thread, stops the chain,
  as it can't go on: it's logged, and the node goes on without one.

Its memory, made at startup: the rooms and the blocks held, 4 MB a room
(16 MB by default); two rooms more (4 MB); one more block held; and a block's room
besides. Following a
chain allocates nothing, from the headers synced to the blocks taken
(tested). Logged to the main log: each block taken, each mined, blocks
undone. With `--debug`, the parts of blocks and of batches aren't logged as
they come, as other packets are: a block is up to 1,463 of them.

### Files thread

**Decided, implemented** (`src/filing.rs`). It does what waits for the disk, so that the
network thread doesn't: a sync takes a millisecond on a good disk, and 10 ms or more
beside the chain thread's, or on a slow one.

- **It writes the node's small files,** each whole: the index of held files, the list of
  those refused, our own
  leaves and our follow rules. (The wallet's is written the same way by the [wallet
  thread](#wallet-thread), which can wait for the disk itself.) The network thread writes
  one out in memory. The files thread puts that in a file beside it, syncs it, and
  renames it over the old one. So after a power cut there's what was there before, or
  what's there now.
- **One write of each at a time.** What changes meanwhile goes with the next, so however
  often a file changes, and however slow the disk is, there's one to write. With the rest
  held to one at a time too, its queue (7) has room for all there can be, and the network
  thread never waits to put something there.
- **An answer at the prompt that says something was changed** comes once that's on the
  disk. The network thread does other things meanwhile, and what's asked after it is
  answered after it.
- **A write that fails** is told of, in the main log and with the answer, and what was
  changed stands for as long as the node runs. It's tried again each minute, and as soon
  as something else changes.
- **It writes stamps,** all that a block brings at once. One that can't be written is
  made again at the next tip.
- **A file that's been fetched** is synced and then named as one held, up to 1 GiB. It's
  held, and said to be, only then.
- **It removes files:** what nothing holds any more, a fetch that came to nothing, and an
  old `sync.dat`. Each has another name from the moment it's to go, so what comes in its
  place isn't taken for it. What a stop of the node leaves goes as it starts again.

As the node stops, the thread does what it was given before it ends.

**Measured,** the network thread's longest step before this and after, beside a program
that writes as the chain thread does (a laptop, 2026-12-30):

| | Before | After |
|---|---|---|
| Blocks that pay the wallet, 200 of them (its file was written here then) | 3.8 to 4.6 ms | 0.2 to 0.4 ms |
| A file of 64 MB fetched | 44 to 47 ms | 2.0 to 2.2 ms |
| And let go of | 5 ms | 0.1 ms |

### Mempool thread

**Decided, implemented** (`src/mempool.rs`). One thread owns the pool: it takes in
the transactions that peers tell of, checks them, keeps them, and tells other peers.
It never waits for a block to be applied. Meanwhile it goes on holding
transactions to the state as it was just before that block.

- **It gets** `HAVE` and `TX_FRAGMENT` from the reader, by a queue of its own of 1,024
  (about 1.5 MB), and `NO_BLOCK`, which goes to the network thread too, as it may answer
  either's ask. The wallet's own payments come by the same queue from the wallet thread,
  which waits for the answer.
- **It has its own way to the chain's files,** a view of them after the last block
  applied, as the disk readers have.
- **It follows the chain by itself.** It looks which block the state is after, and
  goes there from the last one it followed: down to where the two chains part, if they
  do, and up through the blocks. Being woken only makes it look sooner.
- **Long work is done a few at a time:** a block's payments go 128 at once, about a
  millisecond; what spends much is [held to the state](#the-pool) 32 lookups at once; and
  so is what waits for a block. Then it looks for packets again. What comes meanwhile was
  held to the state after the block, so it isn't touched by what's left to do.
- **For that moment** the pool still has what the block took, which may stand in the
  way of what comes: an update of a name, when the block has the one before; or
  anything, if the pool is full. Those wait, in the room for what comes early, till
  it's done.
- **If the tip moves again before it's done,** it goes on from where it is. What came
  in between may have been held to a block that's since been undone, so it's held to
  the state again.
- **If there's no way there,** as when the state was taken from peers, the pool begins
  anew.
- **Mining waits for it:** the miner is told of a tip once the pool has followed it
  there, so that it chooses from what the next block can have.
- **An error** reading the chain's files stops the network thread as one of its own does,
  and this one with it.

Measured (a laptop, 2026-12-30), as for the serving threads below: 30 payments a second
from 241 peers, with a full block four times a minute. The time is from a payment being
told of to the node telling others of it; new ones are told of every 250 ms, so half of
that is waiting for the next `HAVE`.

| Payments passed on | On the chain thread | On the mempool thread |
|---|---|---|
| Half within | 0.13 s | 0.13 s |
| 99 of 100 within | 1.54 to 1.62 s | 0.25 s |
| All within | 2.08 to 3.51 s | 0.25 s; 2.07 s in one run of two |

That's as it is with nearly empty blocks (all within 0.25 s). The one payment that took
2.07 s was asked for as a block's parts were coming in. No answer reached the node, so
it asked again after its 2 s.

### Wallet thread

**Decided, implemented** (`src/wallet_thread.rs`; how it finds its way along the chain is
`src/follow.rs`, which the mempool thread uses too). One thread owns [the
wallet](transactions.md#the-wallet), and answers what's asked at the prompt of it, of the
state and of the pool. (With `--no-wallet` it answers of the last two.) It waits for no
block to be applied, and nothing in the node waits for it.

- **It follows the chain by itself,** as the mempool thread does: by a view of its own,
  from the last block it followed to the one the state is after, undoing and following
  the blocks between. It looks each second, and before it answers.
- **It reads the whole state** when the wallet is made again from its words, or no block
  kept leads to where the chain is, as when a state was taken from peers. It reads 16,384
  outputs at a time, each lot in a view of its own, and follows the chain in between. So
  no view is held for long, which would make the state's file grow; the prompt is
  answered meanwhile; and what a block spends or makes as it reads is right in the end.
  - Meanwhile `balance`, `outputs`, `names` and `status` say what's been found so far, and
    how much has been read. What would spend is refused till it's done.
  - If the node stops first, it begins again.
- **What was spent before the wallet read the state** isn't known to it, as the state only
  has what's unspent. If the block that spent it is undone, it's unspent again: so for
  such a block, what it spent is looked for in the state at the tip it's going to. The same goes for
  names it handed on.
- **It writes its file itself,** and waits for the disk: before an answer that says
  something was changed is given. When only the last block followed is new, a minute at
  most later. A write that fails is told of, with the answer and in the main log, and
  tried again each minute.
- **Its payments** go to the mempool thread, which answers. Once a second it notes which
  the pool has let go. Those that a block undone had are given to the pool again, and all
  of them as the node starts.
- **What the network thread needs of it** is which payments send stamps, and which block
  each is in, as that finds their proofs. It's told as that changes, with the block it's
  as of: if that isn't on the network thread's chain, it waits till it's told anew, or its
  own tip moves.

It allocates nothing for a block that doesn't touch the wallet (tested). Room for a block
and for what it spends is made at startup, 4 MB; none with `--no-wallet`.

**Measured** (a laptop, 2026-12-30, 2 million outputs in the state): the prompt asked
`status`, `balance` or `pool` every 50 ms for 80 s, of a node given four full blocks and
30 payments a second:

| | Before | After |
|---|---|---|
| Half answered within | 0.7 ms | 0.7 ms |
| 99 of 100 within | 2.6 ms | 2.8 ms |
| The longest | 1.0 s, as a full block was applied | 40 ms, as the wallet went through one |

A wallet reading the whole state while full blocks are applied (`tests/store_bench.rs`):
0.25 s at the longest, no 16,384 outputs over 3.2 ms. The blocks took no longer for it,
and the state's file grew by less than what they added to the state. **To measure:** the
same at 180 million outputs, which CI's storage benchmark does.
### Serving threads

**Decided, implemented** (`src/serving.rs`, by the rules of
[Serving](#serving)). Peers are answered whatever the node is doing: a
full block takes it over a second to apply, and undoing many for a reorg takes
minutes. So what peers ask for doesn't go by it.

- **The serving thread** gets the six messages that ask for something
  (`GET_BLOCK`, `GET_HEADERS`, `GET_STATE`, `GET_TX`, `GET_LEAVES`, `GET_FILE`)
  from the reader, by a queue of its own of 2,048. Each is 159 bytes at the most, so
  that's under 400 KB. It has its own copies of the socket and of who's connected,
  so it waits for no other thread. Each ask must carry our challenge to its sender.
- **Transactions are in memory,** in the pool's room, and it reads them there. The
  lock on that is held by the mempool thread only while one transaction is put in or
  taken out.
- **The rest is on the disk,** and is read by four **disk readers**, each a
  block or a piece at a time. The serving thread hands them what to read and
  where to, goes on with others, and sends what they bring. To say at once that a
  block isn't there, it reads the few small pages that say which are.
- **Each has its own way to the chain's files,** a view of them as they were after
  some block, whatever is being written (see
  [threads](threads.md#how-the-others-read-the-chain-while-its-written)). The last
  1,009 headers, which a reorg changes, are kept in memory for them.
- **An error** reading the chain's files stops the network thread as one of its own
  does, and serving with it. If a leaf or a file can't be read, it's logged and
  answered `NO_BLOCK`.

Measured (a laptop, 2026-12-29): 30 payments a second from 241 peers, with a full
block four times a minute, 2 million outputs in the state. Before, each `GET_TX` that
came as a block was applied waited for that.

| `GET_TX` answered | On the chain thread | On the serving thread |
|---|---|---|
| Half within | 0.15 ms | 0.11 ms |
| 99 of 100 within | 17 ms | 10 ms |
| All within | 2.05 s | 36 to 45 ms |

Its memory: 23 MB for what's read, as before, and about 6 MB more in all.

### Reader

**Decided.** One thread, kept simple: its work per packet is small and fixed,
it never waits on anything except the socket (no full queues; the peer
table's lock is held for nanoseconds and almost never contended, see
[Timer thread](#timer-thread)), never allocates, and keeps no per-message
state.

1. **Receive** with a blocking `recv_from` and **no timeout**, so an idle node
   uses no CPU. With a single socket this *is* the event loop: no epoll,
   kqueue or Windows-specific code, and no `unsafe`. The receive buffer is
   64 KiB, bigger than any IPv4 UDP packet, so every packet arrives whole,
   with its sender, on every platform, and the size check drops those over
   1,400 bytes. (With a smaller buffer, Unix silently cuts a packet short
   while Windows fails the receive and std loses the sender.)
   *(Implemented.)*

   The reader keeps **no timers of its own** (**Decided**). Most of its
   time-based state is evaluated lazily, when a packet arrives: whether a ban
   has expired, or a token-bucket rate limit topped up from the time since
   the sender's last packet. Work that must happen even when nothing
   arrives, like resending an unanswered HELLO, is done by the
   [timer thread](#timer-thread). Workers keep their own timers.
2. **Check the header** without keeping any state: length ≥ 22, known
   `version` and `type`, `count ≥ 1`, `seq < count`, and `count` within the
   limit for the type.
3. **Count what a peer sends for other threads** (**Implemented** 2027-01-01,
   `Peers::on_message`): their queues are shared by all peers, so one that sends ever more
   would crowd the others out. Each connected peer may send 20,000 messages a second, and
   512 at once (half the shortest queue); what's beyond that is dropped here, and isn't a
   reason for a ban.
   - Counted are those that carry our challenge: `TIP`, `HAVE`, all the `GET_…`,
     `FOLLOWS`, `FOLLOWERS`, `HAVE_LEAVES`. One that carries another is dropped here too,
     so nobody can use up a peer's allowance by sending in its name.
   - What answers an ask (parts, `NO_BLOCK`) carries that ask's ID, which only the thread
     that asked can check, so it isn't counted: a peer gives parts as fast as it can.
   - The rate is far above what's needed. The most measured is about 4,600 asks a second,
     of a node taking a whole state from one on the same machine; and the threads behind
     the queues still answer everybody at 60,000 a second of any kind. From one peer at
     100,000 they didn't always (up to 1 answer in 16 was lost).
   - Strangers have nothing passed on; what the reader answers itself is limited by kind
     (see [Liveness](#liveness-ping-and-pong)). There's no count by IP.
4. **Answer by itself** only requests that meet all of these (**Decided**):
   - fixed, small cost (no allocation, no waiting);
   - no shared state beyond fixed-size tables, such as the peer table under
     its short lock;
   - a response no bigger than the request, so forging a victim's address
     gets no amplification.

   `PING`, `HELLO` and `GET_PEERS` qualify. `GET_PEERS` only does because it's
   padded to the size of the largest possible reply.
5. **Route** everything else to worker `SipHash(id) % N` (**Decided**). The
   hash uses std's `RandomState`, keyed randomly per process, so an attacker
   can't pick IDs that all land on one worker; it costs about 12 ns per ID.
   Blake3 was considered: it would work but is a full cryptographic hash and
   doesn't exist yet. Switching later is a one-function change.
6. **Hand off** by copying the packet from the reader's stack buffer into the
   queue's slots with `try_send` on a std `sync_channel` (**Decided**). The
   channel allocates its slots once, at creation. Sending and receiving are
   atomic operations; it takes a mutex only to wake a thread that is asleep
   waiting (checked in std 1.100.1's source). If a queue is full, the packet
   is dropped. UDP can lose packets anyway, and the reader must never wait.
   (Whether production counts such drops is part of the open question on
   monitoring.)

**Known trade-off:** two large messages can hash to the same worker and be
processed one after the other. If load tests show this matters, the reader
can keep a small fixed-size table assigning each active ID to the least-busy
worker.

### Workers

**How many workers.** **Decided:** configurable, defaulting to the number of
**physical cores** minus one, and never fewer than one. Leaving a core free
means the reader always has one; a reader scheduled out is the realistic cause
of drops.

- **Physical cores, not hardware threads.** The dev machine has 6 cores with 2
  threads each, so the default is 5 workers, not 11. Two threads on one core
  share its execution units, so counting them would put two busy workers on
  the core the reader is meant to have.
- **std only reports logical CPUs** (`available_parallelism()` returns 12 on
  the dev machine), so counting physical cores needs a small per-platform
  function (in `src/platform.rs`):
  - Linux (all architectures): count the distinct
    `/sys/devices/system/cpu/cpu*/topology/core_cpus_list` entries. Checked on
    the dev machine: 6.
  - macOS: `sysctl hw.physicalcpu`.
  - Windows: `GetLogicalProcessorInformationEx`.
  - If detection fails, fall back to `available_parallelism()`.
- **Respect the CPUs the process may actually use.** sysfs shows every core on
  the host, even inside a container limited to 2 CPUs, while
  `available_parallelism()` honors CPU affinity and container CPU limits. So
  the default is the smaller of "physical cores − 1" and
  "`available_parallelism()` − 1".
- **Proposed:** a `NodeConfig::workers` setting, with a `-w, --workers <n>`
  command-line flag to override the default.

Each worker owns all state for the messages routed to it, so it needs no
locks:

- tracking which fragments have arrived (a bitmap: 183 bytes for the
  largest block);
- asking for missing fragments, retrying, and expiring abandoned messages,
  using its own timers (the worker waits on its queue with a timeout);
- per-transfer budgets and checks (see [Security](#security-model));
- dropping fragments for IDs the node hasn't agreed to receive, so a flood of
  made-up IDs costs a queue slot and a lookup but never creates state;
- later, streaming large messages straight to disk with positioned writes
  (`FileExt::write_at` on Unix, `seek_write` on Windows). **Deferred** until
  the storage module exists.

Messages with `count == 1` take the same path and are complete on arrival.

### State thread

**Proposed.** Workers do checks that don't need shared state in parallel. A
single thread owns the chain and applies results in order. (The mempool has a thread
of its own: see [Mempool thread](#mempool-thread).) Every
piece of mutable state has exactly one owning thread; data moves between
threads as messages.

### Sending

**Decided.** `UdpSocket::send_to` takes `&self`, so each thread that needs to
reply uses its own copy of the socket (`try_clone`), with no locks in our
process.

## Security model

### What random IDs protect against

| Attacker | Can do | Mitigation |
|---|---|---|
| **Off-path** (can't see traffic) | Forge source addresses | Can't guess 128-bit IDs, so can't inject into transfers |
| **On-path** (ISP, router, same LAN) | Read IDs, forge packets with any source address, drop packets | Dropping can't be prevented by any transport, so denial of service is a given. The goals below keep injection from being worse than dropping. |

### Goals

1. **Injecting packets must do no more harm than dropping them.** No
   amplification: one forged packet must not waste a whole 2 MB transfer.
2. **No damage that lasts or spreads**: no permanent bans, and no bans passed
   to other nodes, based on evidence that could have been forged.

### Decision: no transport cryptography (for now)

**Decided.** Integrity comes from content: blocks and transactions are
verified by their hashes (Blake3), and transactions carry their own
signatures. Bitcoin's peer-to-peer protocol worked the same way, with no
transport authentication or encryption, from 2009 until BIP324 added optional
encryption in 2023.

What this gives up: an on-path attacker can disrupt connectivity (as they
always could); control messages such as announcements and requests are
unauthenticated, so they rely on rate limits; and observers can see all
traffic.

### Alternatives considered

| Option | Why not now |
|---|---|
| **Sign every packet** | Not post-quantum with Ed25519. Expensive to check: measured 31 µs to sign and **85 µs to verify** (OpenSSL, dev machine), so about 11,800 packets/s per core, or about 7.6 cores for 1 Gbps. Junk signatures cost us 85 µs each to reject and the attacker nothing. 64 bytes per packet. |
| **Sign each message (post-quantum)** | ML-DSA signatures are 2.4–4.6 KB, so even a signed announcement doesn't fit in one packet. |
| **Session MAC** (ML-KEM-768 key exchange, then keyed Blake3 tag per packet) | Post-quantum, a one-round-trip handshake that fits in our packets (1,184-byte key, 1,088-byte ciphertext), cheap per-packet checks, and safe bans. But it needs ML-KEM, Keccak/SHAKE and Blake3 implemented by us, a replay window, a session table, and a 50-byte header. **Kept in reserve** if real attacks or load tests justify it. Pre-release, adding it would just mean changing the header (see [Versioning](#versioning-pre-release)). |

### Amplification: per-chunk checks

**Proposed, deferred.** If a block's header commits to the Blake3 hash of its
body, Blake3's tree structure ("Bao") lets a receiver verify each 1 KiB piece
as it arrives, using a small set of extra hashes (about 0.4–6% extra,
depending on granularity). A forged fragment then costs a re-request of one
or two fragments, not the whole message. Until then, a message that fails its
hash is fetched again from a different peer.

Note: 1,378-byte fragments don't line up with Blake3's 1,024-byte chunks, so a
chunk can only be checked once both fragments it spans have arrived (**Open**:
whether to align them).

For blocks, the section hashes a `TIP` carries do this without a change to
the header: see [Fetching](#fetching).

### Per-transfer budgets

**Decided.** A single bad packet never leads to a ban.

- The worker counts **every byte received for an ID**: duplicates, fragments
  that fail checks, everything.
- The budget is **3 × the message's announced size** (`count` × 1,378),
  based on that message, not on the maximum block size, so a one-packet
  transaction doesn't get a 6 MB budget.
- Honest retransmits under 10–20% packet loss cost roughly 1.1–1.25×, so 3×
  leaves plenty of room; load tests can tighten it.
- Going over the budget: abandon the transfer, ban the sender (below), and
  fetch from another peer.

### Bans

**Decided.** Bans escalate but are always temporary, capped at 24 hours
(**Decided** 2026-12-25). "Permanent" means repeatedly hitting the cap.
Implemented in `bans`, kept by the peer table (`Peers::ban`):

- **Schedule** (`bans::STEPS`): 10 minutes for the first offense, then 1
  hour, 6 hours, and 24 hours, the cap. Another offense while the record is
  kept, until a day after its ban ends (`bans::KEPT`), is the next step;
  then the record is forgotten, and the next offense is the first again.
- **Who:** an IP address, any port. On our own machine or network (a local
  address), the address and its port, as a test network has every node on
  one IP.
- **What it does:** the peer is dropped at once, as a `RESET` drops it (a
  fixed peer goes back to introducing, a dialed address or seed is let
  go, an inbound peer's place in the limits is freed). Till the ban ends its
  `HELLO`s are dropped, introductions and answers alike, so it can't
  connect; it isn't dialed, as an address from the book or a seed; and a
  fixed peer isn't introduced to. The main log says so: "Banned 1.2.3.4:3737
  for 10 minutes: it sent what isn't".
- Kept in a fixed-size table (`bans::BANS`, 1,024 records), made at the
  start; when it's full, a new ban takes the place of the record forgotten
  soonest. Not saved to disk: a restart forgets every ban.
- Operators can still ban permanently by hand (not done yet).

Why not permanent automatic bans:

- without transport authentication, we can't prove who actually sent the bad
  data, so a brief on-path attack would cause permanent damage;
- tricking a node into dropping its honest peers ("eclipse attacks") is a
  classic attack on blockchain nodes;
- IP addresses are shared (carrier-grade NAT, mobile, cloud) and reassigned;
- determined attackers switch IPs cheaply.

Precedent: Bitcoin Core replaced automatic bans with in-memory
"discouragement" in 2020 (PR #19219), and in 2024 made any misbehavior lead to
immediate discouragement (PR #29575). Permanent bans there are manual only.

### Threat review (current message types)

**Reviewed after cookies, per-peer limits and request-log limits**, and
updated for `GET_PEERS` and `PEERS`. What attackers can still do with the
types implemented (fragments are dropped until implemented).

**Attackers who forge source addresses** are reduced to reflection:

| Attack | Result |
|---|---|
| Forged introductions aimed at a victim | One same-size HELLO back to the victim per packet: reflection, no amplification. They could send the victim the same traffic directly. |
| Filling the handshake slots | Not possible: with cookies, a forged introduction stores nothing. |
| Forged `PING`, `PONG`, `RESET` or HELLO echo from a connected peer's address | Dropped: each must carry a challenge the attacker never saw. A forged `RESET` can't disconnect anyone. |
| A forged introduction "from" a connected peer, to knock it offline | Changes nothing. The real peer gets our answer and drops it; hijacking would need the peer's challenge. |
| Using `PING` for reflection | Same as introductions: a stranger's 30-byte `PING` gets a 22-byte `RESET`, so reflection without amplification. Nothing is stored. |
| Using `GET_PEERS` for amplification | Not possible: it's only answered for a connected peer carrying our challenge, up to 3 times per connection, and padded to 1,400 bytes, so the `PEERS` is never bigger. |
| Faking a short round trip (to be kept when others are let go) | Not possible: a `PONG` must repeat its `PING`'s random nonce, so it can't be sent ahead of the `PING`. |
| Forged local addresses (`10.x`, `127.x`) to dodge the per-address limits | Can't complete a handshake: the cookie goes to the forged address, which the attacker can't receive. |
| Hash flooding our tables | std's `HashMap` uses SipHash with a random key per process. |

**A botnet with real IPs:**

| Attack | Result |
|---|---|
| Filling the inbound slots | Of little use: one of them goes for each that comes; see [Inbound eviction](#inbound-eviction). |
| Loading the reader's CPU | Possible, as with any flood. An introduction costs us about 4 µs (cookie, lock, `sendto`) against about 1.5 µs for a packet we drop, so it's the most effective packet to send, but this is still a bandwidth-scale attack, for the network level (firewall rate limits, XDP, upstream protection). Measured: an x86-64 laptop answers about 250,000 introductions a second. A riscv64 server, where a send takes about 0.25 ms, would manage about 4,000 (calculated), roughly 2 Mbit/s of them. **Decided: no cap on answers to strangers.** It would protect the peers we have by shutting out new ones, and floods are for the network level. |
| Writing to disk | Bounded: only proven, rate-limited packets are request-logged (at most about 15 lines a minute per connection, about 4 KB/s or 350 MB a day with every slot taken by bots; reconnecting over and over can roughly double that, for now), and main-log errors are throttled. |
| Crowding out the others' messages | Not possible from a few peers: each may have 20,000 messages a second passed on to the other threads, a third of what those take with everybody still answered. See [Reader](#reader). |
| Exhausting memory | Not possible: every table and queue is fixed at startup, and nothing that peers send allocates after that, blocks, payments, files and stamps included. The memory is used at startup too, not just reserved, so it stays flat. [What a node takes](#memory) has the figures, and what keeps it so. |
| Filling the request-log queue | Not possible at a few entries a second. |
| Getting more than its share of answers | Not possible: per-peer limits (one `PING` per 12 seconds, one `PONG` per `PING` of ours, up to 3 `PEERS` per connection or restart, and restarts counted once a minute); the rest is dropped unanswered, or answered with a `RESET` no bigger than what it answers. |
| Poisoning the address book | Limited: an outbound peer we asked can add 228 untried addresses an hour (`PEERS`), or by reconnecting, and any connected peer 10 at once and then one per 10 seconds (`ANNOUNCE`). Untried addresses are kept apart from tried ones, so they neither push them out nor hide them, aren't shared in `PEERS`, and are forgotten after 3 failed dials. A connected peer can get its own address in tried by vouching for it, but only the one it's connected from, and only 2 per IP and 32 per /16, however often it reconnects. Fixed peers and anchors keep their slots. Buckets are still to come. |
| Lying about our address (in `PEERS`) | Limited: it takes 2 of the outbound peers we chose, in different /16 networks, and more of them than agree on the true one. A wrong address would be advertised (if it has our port), and not dialed while it lasts. Nothing is erased, and `--external` rules it out. |
| Spreading made-up addresses through gossip | Bounded: each node passes an address on at most once a day, only if it's new to its book, and only within the sender's allowance; made-up addresses then die after 3 failed dials at each node that tries them. |
| Cutting us off from the network (eclipse) | Hard: fixed peers have reserved slots, anchors are reconnected first after a restart, the dialer prefers addresses we've connected to (or that were vouched for), and connects to one per /16, so taking every slot needs machines in as many networks as there are slots, and most of what's in our book. |

**Out of scope or later:** attackers on the path (no transport
cryptography, by decision); nodes behind a load balancer that rewrites
source addresses, where every peer could appear to come from one public IP
and hit the per-IP limit (a deployment caveat); and the future types:
block and transaction fragments (data
floods; see [Per-transfer budgets](#per-transfer-budgets)).

### Memory

**[agreed 2027-01-01]** A node that doesn't mine takes all its memory as it starts, and no
more after that, whatever comes: so if a machine has enough for a node to start, it has
enough for it to run.

**[agreed 2027-01-02] What we say a node needs is 512 MB,** on every system, if it doesn't
mine and has the default settings. That's the node alone: the system needs its own, and
what it keeps of the node's files in memory isn't in it. That's what's free anyway, and the
more there is, the quicker a large state.

Measured on Linux x64, idle, 3 seconds and 15 seconds after the start:

| | |
|---|---:|
| By default | 394 MB |
| `--no-wallet` | 389 MB |
| `--pool-size 32MiB` | 256 MB |
| A seed: `--max-peers 1024 --max-outbound-peers 64` | 455 MB |

And the most a node had that took a state of 180 million outputs, about what Bitcoin has,
and the blocks after it, without a wallet (the full sync, `scale.yml`):

| | |
|---|---:|
| Linux x64 | 384 MB |
| Windows x64 | 382 MB |
| Windows arm64 | 369 MB |
| Linux arm64 | 443 MB |

Linux on arm64 has some 60 MB more from the start, as it backs each thread's stack of 2 MiB
with one page of that size, so all of it is there and not just what's used. **[open]** The
stacks were made 64 KiB shorter so that no such page fits (`panic_log::STACK`), but it still
does: what the system adds to guard a stack is probably as long there. The tests print where
a node's memory is, and fail if a node that doesn't mine has over 512 MB. On macOS they ask
for a node's footprint (`platform::memory_of`), which counts memory the system has compressed.
What's resident doesn't, so where memory is short, a node seems to have less than it has.

**What needs more than that** is a state several times Bitcoin's, as it takes 1 MB for each
GB (below).

Nearly half of it is for the payments that wait for a block: `--pool-size` is what to lower
on a small machine.

Asking the system for memory only sets addresses aside: it gives a page when something's
first written to it. So large rooms are written once as they're made (`src/touch.rs`), or the
node would grow as they fill, by 6.4 KB a payment. CI's load tests fail if a node has over
8 MB more at its peak than as the load began (`--grown`, [load test](load-test.md)). And
tests count what's allocated while blocks, payments, a state, files and stamps come: nothing.
The full sync (`tests/scale.rs`) fails if a node that took headers, a state and proven blocks
has over 8 MB more than one that nobody connects to. So nothing is to be made when it's first
wanted, as the 16 MiB that checking a header's work takes once were.

What does take more, by design:

- **The state's index,** about 1 MB for each GB of state.
- **Mining:** the prover's rooms.
- **What the operator does:** a command at the prompt, and leaves, stamps and files of
  their own. It's given back.
- **More leaves and files than the default rules take**
  ([aux leaves](aux-leaves.md#in-memory)).

### Inbound eviction

**Implemented** 2027-01-01 (`src/evict.rs`). A bot that completes the handshake from a
real address could keep its place by showing minimal life: a `PING` every 25 seconds, or
an answer to ours. The limits per address (2 per IP, 8 per /16) mean that filling the 240
inbound places takes addresses in at least 30 /16 networks, which any real botnet has. Done
to every public node at once, it would leave new nodes nowhere to connect. And a
neighbour in the same /16, or behind the same NAT, could do it to one node with 8
connections, or 2.

So when a stranger completes a handshake and there's no place for it, another is let go,
rather than the newcomer refused. Bitcoin Core does this too; its rules change between
versions, but the shape is stable. Of what's full it's the narrowest that counts: if the
stranger's IP has all it may have, one of its own goes; or of its /16; or else of all. Only
inbound peers are let go, never one that we dialed, or a fixed one.

1. **Who's gone silent goes first:** no `PING` of its, nor a `PONG` to ours, for 90
   seconds (three in a row lost). The longest silent, if there are several.
2. **Who came less than a minute ago stays** (`LEAST_STAY`). Else each that comes at a busy
   node would push out the last, before it has had as much as a list of peers; and one host
   could have us let go and take on peers as fast as it can connect.
3. **Those whose worth is expensive to fake stay,** one in 30 of the places for each of
   these (8 of 240; 1 of a /16's 8 or an IP's 2):
   - who last gave its share of a **block** that held and was new to us, and who last gave
     a **payment** new to us. They can't be made up (a block takes proof of work, a
     payment coins and signatures), and who passes on others' is of use to us, whoever
     it is;
   - who answers our `PING`s **soonest**, which can't be faked from far away;
   - who's been here longest of each of **a few /16 networks**, picked by a hash with a key
     made at the start, so attackers can't know which.

   (The last two only if all places are taken: those of one /16, or one IP, hardly differ
   in them.)
4. **Of those left, the half that's been here longest stays,** so a botnet has to hold its
   connections for a long time to compete.
5. **The newest goes, of the /16 that most of the rest are from.** Crowding in from one
   network mostly costs the crowder its own places.

Who's let go is told with a [`GOODBYE`](#liveness-ping-and-pong), so it dials another at
once. If all are safe (an IP's two both gave us something, say), the stranger is refused.

Choosing looks at every inbound peer and sorts them, under the peer table's lock, and
allocates nothing: about 45 µs for 240 of them, and 190 µs for 960 (measured). That's at
most once a minute for each place; and if nobody could go, nobody's looked for again for
a second. Tests in `src/peers.rs` have someone with a new address in another /16
eight times a minute for a day: none of the 100 that were there before is let go, nor
who came later and gives blocks or payments; and every one that comes gets a place.

**Not protected: peer lists.** A `PEERS` message is cheap to fabricate, and
rewarding it would let a botnet earn protection by spamming addresses,
which is also how address books get poisoned. Addresses learned from peers
get Bitcoin-style bucketing by source network instead, and the outbound
peers we choose ourselves are at most one per /16 (fixed peers are exempt).

## Chain storage

**The deepest reorg is 1,008 blocks, a week** (`state::MAX_REORG`). It's one
number for three things that must agree:

- **How many blocks the state can undo:** each of the last 1,008 has an undo
  record. So a branch that forks deeper than that below our tip is refused,
  whatever its work: the horizon is a checkpoint. (A node that has taken the
  state lately has fewer records; a fork within 1,008 but below them is
  gone over to by taking the state again: see
  [State download](#state-download).)
- **The horizon:** a header 1,008 blocks below the tip is final. No reorg
  can reach it, so it can be appended to `headers.dat` for good, and every
  other block and header at its height can go.
- **What a node keeps of the recent chain:** the blocks and headers of every
  branch above the horizon, and nothing older.

A node that has been away for longer than that, and finds the network's
chain forks below its horizon, has to sync the state again.

**Implemented** (`src/store.rs` ties them together), but for sync. Three
files in `<data dir>/state/`, and a fourth while syncing:

- **`headers.dat`**: the header of every block from genesis up to the
  horizon (1,008 blocks, a week, below the tip: the undo records' window),
  which no reorg can reach, so the file is only ever appended to. After a
  16-byte head (magic `TABHEADS`, format version 1, zeros), header N is at
  16 + N × 236 (`src/headers.rs`). As a block is applied, the header that
  has just passed the horizon is appended and synced; only then does the
  height below it go from `blocks.dat` (the last final height stays there:
  see below). After a crash between the two, the file's length shows what's
  missing, and opening appends it from `blocks.dat`; a last header that
  isn't the one in `blocks.dat` was cut short, and is written again.
  Orphans below the horizon aren't kept: nothing can need them. If
  a chain that forks below the horizon wins, the state has to be synced
  again anyway, and the file is replaced whole, like `peers.dat`.
- **`blocks.dat`** (`src/blocks.rs`): recent headers from every branch, and
  their blocks, by height and id, on a page file. The heights kept are a
  window of 2,016 from the lowest (down to the horizon, and as far again
  above the tip, for a node catching up), with at most 64 headers at a
  height, of all branches. One more, and the oldest goes with its block,
  in the same commit: a header put is always of the chain the store goes
  on to, which has no other at that height, so what goes is another
  branch's, fetched again if it's ever wanted. (Until 2026-12-26 a header
  past 64 wasn't kept, and the chain thread stopped: a miner of most of the
  work going back and forth between branches could fill a height.) So its
  memory is
  fixed, about 50 KB, however long the chain or many its branches. The root
  record has the lowest height, and a list page with each height's page;
  a height's page has its headers, each with a reference to its block's
  list of pages, or zeros until the block has come. A block is one page
  (pages are at most 8 MiB; the list lets the unit tests' small pages hold
  one too). Each change is one commit, a run of headers too. Blocks are fetched only for a branch
  with more work than ours. A reorg writes nothing to `headers.dat`: the
  new branch is here, and its tip is committed with the state. As a height
  passes the horizon, every block and header at the height below it goes
  from here. The last final height stays: a reorg can go back to it (no
  further: the store's undo stops there), and its block has the chain's
  proof that a miner goes on from. A block is at most about 2 MB, its proof
  (about 419 KB, at most 440,746 bytes) included.
- **In memory:** the best chain's headers from the horizon to the tip, 1,009
  of them (238 KB, fixed), with the chain's work to each, so
  a reorg is worked out without reading the disk; the work to the horizon
  is added up from `headers.dat` as the store opens (a read of the file,
  12.4 MB for a year of the chain), and below it a header's work is added
  up again when it's asked for, which only the end of a header sync does; rebuilt from `blocks.dat` at startup, walking back from the tip,
  whose id is in `state.dat`'s root record, with the tip before each block
  in its undo record. The threads that serve peers have a copy, with their
  ids. Nothing in memory grows with the chain's age.
- **`state.dat`**: the unspent outputs, 56 bytes each (address 32,
  value 8, memo 16; see [Transactions](transactions.md)), in a sparse binary hash tree by position, and the
  undo log. A new output takes the next position, and positions are never
  used again. An output's height isn't stored: no rule needs it. That a
  block doesn't spend its own outputs follows from the proof showing that
  what it spends was in the state before it. A spent output is deleted from
  the tree at once and kept whole in the undo log, with what else it takes
  to serve the state as of any block in the window.

- **`sync.dat`** (`src/sync_file.rs`; **implemented**): while a node syncs, the headers
  of the chain it's syncing to, above where it parts from ours (see [Sync](#sync)). A
  96-byte head (magic `TABSYNCH`, format version 1, the lowest height `from`, the height
  `turn`, the tip's height, the chain's work to the tip, the tip's id, and the first 8
  bytes of the BLAKE3 hash of those), then the headers, 236 bytes each: from `turn` down
  to `from`, and after them from `turn` + 1 up.
  - **In the order they come.** The headers come from the tip down, and are kept so in
    `sync.new`. When they're the chain's, the head is written and the file is named
    `sync.dat`. A header after its tip goes at the end. So nothing is put in order
    again, however long the chain is. If another chain parts from it higher up, the
    fewer headers are copied: those that are only the new one's, or those both have.
  - **Nothing is synced to the disk as it goes.** After a power cut, some of what was
    written last may not be there. So as the file is opened each header is held to the
    one above it, whose `before` is its id, and the tip to the head: the chain is as far
    as that's so, and what's above is synced again. (A year of headers is read and
    hashed in about 40 ms.) A head that isn't whole lets the file go, as a sync cut short
    is.
  - **It's synced once,** before a state is swapped in along the chain, as the store is
    then made from it.
  - It goes once the store's tip is its tip, or isn't on it: it's named `sync.old`, and
    the [files thread](#files-thread) removes it. A file of its name that isn't one isn't
    let go: it's an error, as for the others.

  **Up to 16 headers after our tip are kept in memory
  alone:** for a node that has caught up that's all there ever is, so it waits for no
  disk as a block is told of. With more, they go to the file. (If the node stops
  before it has their blocks, it's told of them again.)

The order for a block: write it and its header to `blocks.dat`, and sync;
then the new tree and its undo record, and sync; then the state's root
record, with the new tip, and sync. That last one is the commit. After a
power cut before it, the block is in `blocks.dat` but not the chain's: a
branch's block, as any other. Then the header that passed the horizon is
appended to `headers.dat` and synced, and last the height below it is
pruned from `blocks.dat`. Opening checks the files agree: the tip is in
`blocks.dat`, each header names the one below, the first is this network's
(`StoreFileProblem::OtherNetwork` otherwise), and a missing or cut-short
final header is put right. Tested with the power cut at every write and
sync of each file as a block is added at the horizon, torn writes too.

### Page file

`src/page_file.rs`; `blocks.dat` and `state.dat` are each built on one.
It holds pages of 1 byte to 8 MiB that are never changed once written, and
two root records that take turns; the newer valid one is the state. A change
writes new pages and what changed of the free-space map, syncs, writes the
root record over the older one, and syncs. So a change is on disk whole or
not at all, whenever the power goes.

- **Checksums** (BLAKE3) are kept with the reference to a page, not in it, so
  everything is checked from the root record down. That finds damage, and
  also a write the disk lost, where an older page is still in its place.
- **A failed sync stops all writing** until the file is opened again: the OS
  may have dropped the data and report success the next time.
- **A damaged root record** means going back to the one before, as after a
  power cut. With both damaged, or a bad page, the node stops.
- **Free space** is saved with every commit, so a restart is quick however
  the node stopped, and needs no clean shutdown. The map has a bit for each
  512 bytes, in pages of 4 KiB that each cover a region of 16 MiB. A region
  starts with two places for its page (the first region's come after the root
  records), and a commit writes each page that changed to the place the state
  on disk doesn't use. Opening reads the root records and the map: 3.3 MB for
  a file of 13 GB. Tests compare the map with a walk from the root.
- **Two areas**: small pages that say where others are have regions of their
  own. There are few of them, and a block needs many, so scattered over the
  file they'd cost a hard disk another pass over all of it. A region is of the
  area that first uses it, until it's empty again.
- **Reading while it's written**: another thread can hold the last commit's root
  record and read all that it reaches, whatever is committed after (a view, see
  [threads](threads.md)). What a commit frees isn't used again while someone
  reads a version from before it.
- **Memory**: four write buffers of 1 MiB, two for each area, and four bits for
  each 512 bytes of the file (13 MB for 13 GB), taken and used once at opening, with room for the
  file to grow by 1 GiB. A transaction allocates only when the file grows
  past that, once for each GiB.
- **The list of the map's pages** is in pages of its own, each for 512
  regions (4 KiB, for 8 GiB of the file), with two places at the start of
  the first of those regions, as a map page has. A commit writes only the
  list pages of the regions it changed, each to the place the state on
  disk doesn't use, and then the top of the list: a page with a reference
  to each list page (16 bytes for each 8 GiB). So the list never limits
  how large the file grows, and what a commit writes of it doesn't grow
  with the file. (It was one page, so a file could reach only 16 TiB, and
  each commit wrote all of it.)
- **The most a file can be** is 512 TiB, as a page's reference has 5 bytes
  for where it starts; a write past that fails, the file left as it was.
  The largest state there can be, every output of full blocks to the last
  left unspent (about 1.9 trillion), is about a quarter of that.
- **Reading ahead** (`src/read_ahead.rs`): a block changes tens of thousands
  of pages all over the file, and reading them one after another is mostly
  waiting. So threads read them first, many at once, as soon as the pages
  above say where they are. They only bring them into the OS's memory: the
  pages are read again when needed, and checked then, so nothing depends on
  the threads. Writing waits for reads too: the OS keeps files in blocks (4
  KiB, or 16 on a Mac), and reads one it doesn't have before writing part of
  it. So writes wait in a buffer while the threads read those blocks, and go
  out when the next buffer is full.
- **What it relies on**: that a sync does what it says, and that a power cut
  during a write harms nothing outside the bytes being written.

Root record (512 bytes at 0 or 4096, little-endian): magic (0..8), format
version 1 (8..12), payload length (12..16), sequence number (16..24),
checksum, the first 16 bytes of BLAKE3 of the rest of the record (24..40),
reference to the top of the list of the map's pages, zeros before the first
commit (40..56), payload (56..512). The top has a reference to each page of
the list, in order; each list page, but the last, is for 512 regions, and
is at one of its two places. The list has 8 bytes for each region: the first
8 of BLAKE3 of its page of the map, with the lowest two bits of the first byte
replaced: bit 0 by which place is current, bit 1 by the area (0 for ordinary
pages, 1 for those that say where others are). Reference to a page (16 bytes): where it
starts, in units of 512 bytes (5), its length in bytes (3), the first 8 bytes
of BLAKE3 of its contents.

### State tree

`src/state_tree.rs`, on the page file `state.dat`.

**The hash of the state** is part of the protocol: headers commit to it, and a
block's proof shows how it changed. It's the root of a binary tree with 2^41
places, one for each position. All hashes are BLAKE3, keyed with a number for
each use (`src/domain.rs`: 4 bytes little-endian, then zeros):

- a place with an output: the hash of its 56 bytes, with key 1;
- a place without: 32 zero bytes;
- a node: the hash of the two below it, left then right, with key 2.

**On disk** (each node's own business), the outputs are in pages:

- A **leaf** has the outputs of the largest part of the tree with 1 to 64 of
  them, each with its place in that part. So pages stay well filled where most
  outputs are spent, and the layout depends only on which outputs there are.
- A **node** has a part with more, in up to 16 slots, with the hash and page of
  each leaf or node in them. Nodes are in the page file's second area.

A block's changes are made in one go over the tree, by position; each page is
written once, and nothing is allocated.

**The leaves are made ahead of that, on threads** (`src/state_tree/ahead.rs`). Nearly
all of a block's time goes on them: each is read, held to its checksum, has its edits
made, and gets a new page, checksum and hash. None waits on another; only the nodes above
do. So the way to the edits is walked first, a level of nodes at a time, for the leaves
that will change, and their pages are read ahead. Then those leaves are made, 512 at a
time, on up to eight of the prover's threads. The update goes over the tree as it would
without them, and takes each as it comes to it. So it's still one thread that writes, in
the same order, and the file is the same, byte for byte (tested). A leaf that's split, or
joined with another, or whose edits can't be made, the update does itself: so it's also
where what's wrong is found.

There's room to look ahead through 65,536 edits at a time. All of a full block's of payments
are about 50,000. A block may have up to 262,500, if nearly all it does is spend: it's made
as several changes, one after another in the same transaction, each by position. What comes
of it is the same (tested), and only the few nodes above them all are written more than once.

### Applying and undoing blocks

`src/state.rs`. Each is one transaction on `state.dat`, so a power cut
leaves the state before or after it.

- **Applying** takes the positions a block spends (in order), its outputs, and
  the hash its header says the state has after it. If that's not the hash,
  nothing changes. It takes only blocks marked as verified, which the proof
  check will do; until there is one, nothing from the network gets here.
- **Undoing** gives back the state before the last block, and checks its hash.
  The last 1,008 blocks can be undone. Each has a record of the outputs it
  spent, the next position before it, and the hash of the state before it. The
  block after the 1,008th drops the oldest.
- Both read the tree's pages ahead: the nodes a level at a time, then all the
  leaves at once, each lot in the order it's in the file. And both make the leaves
  on threads: see [State tree](#state-tree).
- Records are written and read a page of 4,096 outputs at a time, so memory
  doesn't depend on what a block spends.

Serving the state as of an earlier block, for sync, needs more than the
records hold: see the pasts in [State download](#state-download)
(**Decided**).

## Signatures

**Decided: SPHINCS+ with BLAKE3** (`src/sphincs.rs`), as standardized in
FIPS 205 (SLH-DSA), with a parameter set of our own: see
[below](#our-parameters-and-labels). Transactions use it.

- **Sizes:** public key 32 bytes, secret key 64, signature 6,208. So a
  signature takes 5 packets.
- **Security:** 128 bits, against quantum computers too, resting on nothing
  but the hash function.
- **Not the standard:** BLAKE3 in place of SHAKE256, and our own sizes, so
  other SLH-DSA software can't check our signatures.
- **Testing:** the parameter set is a type parameter. With SHAKE256 and
  NIST's 128s, the code is checked against NIST's vectors for
  SLH-DSA-SHAKE-128s, which covers all that the two share. Ours is checked
  against a second implementation, written apart from it from FIPS 205's
  pseudocode and the label below (`src/sphincs_check.rs`); the slow part,
  making a key the long way, has its own CI job.
- **Speed** (dev machine, one core, portable code): 250 ms to sign, 0.06 ms
  to verify, so about 16,000 a second; 66 ms to make a key. Signing is meant
  to be rare; each node verifies.
- **Context:** each signature is bound to a short string saying what it's
  for, so one made for one purpose can't be used for another.
- **Not yet:** secret keys aren't wiped from memory after use, and how they're
  stored is the wallet's (see [The wallet](transactions.md#the-wallet)).

### Our parameters and labels

**Decided, built.** Smaller than 128s, and each hash keyed so that it takes
fewer BLAKE3 compressions.
[The proof](proof.md#smaller-sphincs-signatures-agreed) has why, and the
security.

| | 128s, as now | Ours |
|---|---|---|
| Trees | 7 layers, 9 high | 3 layers, 11 high |
| FORS | 14 trees of height 12 | 10 trees of height 14 |
| Chains (`w`) | 35 of 15 steps (16) | 68 of 3 steps (4) |
| Signature | 7,856 bytes | 6,208 bytes |
| Compressions to check one | about 2,424 | about 549 |
| Signatures a key | 2^64 | 2^30 |

The message's digest is 23 bytes: 140 bits for FORS, 22 for the tree, 11 for the
leaf.

**Every hash is keyed.** FIPS 205 hashes the public seed (16 bytes), a 32-byte
label of where the hash is (`ADRS`), and then the input. Ours puts the seed and
a 16-byte label in BLAKE3's 32-byte key, so the input is all the data there is.
The label holds the same fields as `ADRS`, each in the bytes its largest value
needs, lowest byte first:

| Bytes | Field | Largest value |
|---|---|---|
| 0 | Layer | 2 |
| 1 | Type, as in FIPS 205 | 6 |
| 2–3 | Key pair, or FORS's leaf | 2^11 - 1 |
| 4–7 | Tree in the layer | 2^22 - 1 |
| 8–11 | Chain, or height in a tree | 67 |
| 12–15 | Step in a chain, or node at that height | 10 × 2^14 - 1 |

So the label is four 32-bit words as BLAKE3 reads its key, each field within
one: a proof's table that hashes at a place puts its fields in the key as they
are, with no bytes to move.

So no two hashes have the same key unless they're the same hash, as with
`ADRS`. FIPS 205 does the same for its SHA-2 sets, in 22 bytes. A test
checks, for every hash of making a key and signing, that the bytes a label
leaves out are nothing. A slow one keeps every label of a key and three
signatures, and checks that no two places share one.

| Hash | Input | Compressions |
|---|---|---|
| A step in a chain, a FORS leaf, a secret value | 16 bytes | 1 |
| Two nodes of a tree | 32 bytes | 1 |
| The ends of a key's 68 chains | 1,088 bytes | 18: two BLAKE3 chunks |
| The roots of the 10 FORS trees | 160 bytes | 3 |

Keyed BLAKE3 also never gives what an unkeyed hash elsewhere in the network
does, as a flag tells them apart.

The proof's table of hashing takes a hash of two chunks, for a key's chain
ends: its list has the counter.

With SHAKE256, the code goes on doing exactly FIPS 205's 128s, which NIST's
vectors test. Ours are tested against a second implementation (`src/sphincs_check.rs`).

## Shutdown

**Decided: crash-only.** The node has no shutdown path and no signal
handling: it stops when the process is killed (Ctrl-C, `SIGTERM`, a crash),
and correctness comes from always being able to recover from that.
`quit` or `exit` at the prompt is the same: `exit(0)`, at once.

- **A panic stops the whole node,** whichever thread it's on (`panic =
  "abort"` in `Cargo.toml`; `src/panic_log.rs`), after a line in the main log
  saying which thread and where. Otherwise only that thread would stop: a
  node without its timer looks alive, but sends no `PING`s and loses its
  peers. A panic is a bug, and a restart is safer than going on in a state
  nobody planned for. So run the node under something that restarts it, like
  systemd.
- **The block store must be crash-safe (ACID)** anyway, because power loss,
  out-of-memory kills and panics happen regardless. A separate clean-shutdown
  path would be rarely exercised, while the crash path is exercised every
  time.
- **Nothing else needs a clean shutdown.** Log lines are written with one
  unbuffered `write` each, so a kill loses none. UDP has no connections to
  close; peers find out from a `RESET` when we're back, or time out. The OS frees the socket and the data
  directory's lock. The peers file is replaced whole, by a rename, so a kill
  leaves the last one written; at most one interval's changes are lost.
- **Unit tests stop the reader with a `TEST_STOP` packet.** The type and the
  check exist only under `cfg(test)`, so normal builds can't contain them. The
  test helper re-sends it until the server thread exits, since UDP can drop a
  single packet. A packet is what stops it because the reader sleeps in
  `recv_from`, and only an arriving packet wakes it. Integration and load
  tests run nodes as separate processes and kill them, the same as
  production.
- **The other threads need no stop signal.** The timer thread holds only a
  weak handle on the peer table, so it exits at its next tick once its
  server is dropped. The stat thread holds only a weak handle on the
  counters, so it exits at its next interval once the server and the timer
  are gone. The request-log thread exits once the reader's end of its queue
  is dropped. In a node none of this happens, so they run until the process
  is killed, like the reader.

## Current implementation

| Piece | State |
|---|---|
| IPv4-only listener in `NodeConfig`, with `ListenerIsIpv6` error | done |
| `NodeConfig::log`: the server creates its own logger | done |
| Data directory: `.lock` held while running (a second node on it fails with `DataDirInUse`); `state/` created at startup | done |
| Address book: every connection we make adds or refreshes an address, an anchor while connected (inbound peers' addresses stay out); saved to `state/peers.dat` by the timer every `--peers-write-interval` (default 1 min) if changed, via temp file, fsync and rename, with a checksum; loaded at startup, halting on an invalid file | done |
| Dialer: fills free outbound slots from the address book, one a tick (anchors first, then a tried one of 16 random picks, or any); gives up after 3 unanswered introductions; backs off after failures; notices dialing ourselves, with nothing lasting coming of it | done |
| Address book: forgetting (30 days unseen, 3 failures never connected, 10 failures with no success in a week); replacing entries when full (untried never pushes out tried; anchors never pushed out) | done |
| `GET_PEERS` / `PEERS`: asked per outbound connection, again every 5 seconds while unanswered (3 times at most), padded to 1,400 bytes; answered up to 3 times per connection with the asker's address as we see it and up to 228 tried addresses (picked hourly, or as more become tried); answers' addresses added untried, filtered | done |
| Our address: learned once 2 outbound peers' `PEERS` agree, advertised (to outbound peers once connected, to all daily; again to all if it changes) only if no NAT rewrote the port; `--external` to give it; every agreed address treated as ours (never dialed); logged when known; a node's own announcement of the address it's connected from makes it tried (vouched), so it's shared | done |
| `ANNOUNCE`: our address (see above); addresses new from an `ANNOUNCE` passed on to 2 random peers in batches of up to 10 (at 10 waiting, or every 30 seconds); per-peer allowance of 10 at once, then one per 10 seconds; `AddrIn`/`AddrNew` in the stat log | done |
| Seeds: `tabernacle1.root.sx:3737`, `tabernacle2.root.sx:3737` built in, `--seed` (or `none`) instead; looked up at startup (IPv4, up to 16); all dialed when short of `--enough-peers` (default 8) other outbound connections for a minute (at once on an empty book); let go at enough, each once told our address (a minute at most); never in the address book; `--peer` takes names too, and a seed has some, in case it loses its book | done |
| `--peer` entries renamed fixed peers (were "seeds") | done |
| Outbound peers count, and are tried, only once they show they took us; a node with no room answers with a `RESET` | done |
| At most one outbound connection per /16 (fixed peers and seeds exempt); at most 2 vouched addresses per IP, 32 per /16 | done |
| Address book: Bitcoin-style buckets | later |
| Config files (`@<file>`): one option per line as on the command line, read in order, the command line overriding them; an option set twice in files is an error (except `--peer` and `--seed`); errors give the file and line | done |
| `Server::bind`: UDP socket, precise bind errors (`ListenerAddressInUse`, `ListenerAddressNotAvailable`, `ListenerPermissionDenied`) | done |
| `Server::run`: blocking reader loop with no timeout; drops packets over 1,400 bytes, received whole into a 64 KiB buffer; checks every header and drops bad ones; ignores Windows' ICMP resets; logs what it receives, sends and drops with `--debug` | done |
| `PING` answered with `PONG` by the reader, for connected peers only, with no allocation | done |
| `RESET`: sent for a `PING` or a `TIP` from an address with no entry; a connected peer's `RESET` drops the connection, and a fixed peer is introduced to again | done |
| `GOODBYE`: sent once for a connection dropped on purpose (a seed let go, a peer banned); a connected peer's, carrying our challenge, drops the connection | done |
| `PING` nonce (8 random bytes, from a pool the timer fills before locking) that the `PONG` must repeat; `PING` and `PONG` exactly 30 bytes | done |
| Round trips recorded from `PONG`s (latest and smallest, pinger only) | done |
| Ponger's probe: a `PING` when the pinger's is overdue (40 seconds after the last), so a pinger that forgot us answers with a `RESET` | done |
| `PING` every 25 seconds, to keep NAT mappings alive (was 2 minutes) | done |
| `RESET` for a connected peer's `PING` without our challenge (its view is out of date); every proven restart accepted, request-logged once a minute; restart simulation test (160 cases) | done |
| `HELLO` handshake, `--peer`, `--max-peers` (default 256), the shared peer table, the timer thread (introductions with backoff, `PING`s, expiry), strangers limited to `HELLO` | done |
| Logs: main, request and stat configured (path, max age, max size, `--logs-dir`, `--data-dir` with Bitcoin-style defaults); the main log is sync and shared by the reader and timer; startup configuration logged; debug lines to the file and stderr | done |
| Request log: a line per packet acted on, written by its own thread from a fixed-size queue (`--request-log-queue`), drops counted; every packet with its bytes, from every thread, with `--verbose-request-log` | done |
| Stat log and its thread: a line per interval (`--stat-log-interval`, default 10 s), a summary every 6; counters and the peer table's connection counts as atomics, so the stat thread locks nothing (no locked instruction on the reader's path) | done |
| Packet counters (packets, bytes, oversized, bad headers): **unit tests only** (`cfg(test)`), so tests can tell when packets have arrived. Normal builds have none | done |
| `TEST_STOP` (unit tests only) | done |
| Fuzz tests of the peer table, packets, peers files, and options (`cargo test --lib fuzz -- --ignored`), in a CI job of their own with a new seed each run; a short one of the peer table in every test run | done |
| A panic on any thread is logged and stops the node | done |
| SPHINCS+ signatures (FIPS 205, 128s) with BLAKE3, tested with SHAKE256 against NIST's vectors; signing tests in a CI job of their own | done, not used yet |
| Storage benchmark (`tests/store_bench.rs`): opening the state and applying full blocks at 180 million outputs, in a CI job of its own; the real state, with its hashes and undo records; every night on all platforms at 100 million | done |
| Storage tests at full size (`slow_store_…`), in a CI job of their own; `cargo test` does a little of each | done |
| The dev network (`dev`, the `dev` feature): a first header of many outputs, written or only their root, sync points closer, mining to a height, blocks without proofs (`--no-proofs`); and the full sync test (`tests/scale.rs`), a new node taking a state from another by the real proof, in CI at 2 million outputs and every night at 180 million on every platform | done |
| The full blocks test (`tests/scale.rs`): a node with a large state takes full blocks from another that made them as it started (`--debug-full-blocks`), and says how long each took to apply, in CI at 2 million outputs and every night at 180 million on every platform | done |
| The long run (`tests/long_run.rs`): a node that mines full blocks for as long as it runs (`--debug-full-blocks`), one that follows it and is killed now and then, and new ones that come; for 5 minutes in CI, and for 5 hours every week | done |
| The header sync test (`tests/scale.rs`): a new node syncs a year of headers from another that made them as it started (`--debug-fill-blocks`), in CI and every night on every platform | done |
| Payment channels between three nodes of the dev network, made of policies as other wallets would (`tests/channels.rs`), with blocks proven and not, in a CI job of their own: see [Policies](policies.md) | done |
| Reading pages ahead (`read_ahead`) | done, used by `state` |
| A block's leaves made ahead, on threads (`state_tree::ahead`): the same file, byte for byte, as without | done, used by `state` |
| Transactions (`transaction`), what a block's do together (`block_body`), new coins (`coins`), and the networks' nonces (`network`): see [Transactions](transactions.md) | done, not used yet |
| Page file (`page_file`, `space_map`): transactions on disk whole or not at all; tested with a power cut at every write and sync, failed writes and syncs, and damage; a fuzz test in the fuzz job | done, not used yet |
| State tree (`state_tree`): the state's hash, and changing it; tested against the definition, and with a fuzz test in the fuzz job | done, not used yet |
| Applying and undoing blocks (`state`), tested with a power cut at every write and sync, and with a fuzz test in the fuzz job | done, not used yet |
| `headers.dat` (`headers`): the final headers at fixed places, appended and synced; only whole headers count, and the store drops a last one that's wrong after a power cut (tested at every write and sync, torn or not); nothing allocated after opening | done: tested |
| `blocks.dat` (`blocks`): recent headers of every branch and their blocks, by height and id; a window of 2,016 heights, 64 headers at a height, the oldest let go for one more; each change one commit; pruned below a height, its space freed (tested against a model, by fuzzing, at a power cut at every write and sync of each change, and with damaged pages); nothing allocated after opening | done: tested |
| `store`: `headers.dat`, `blocks.dat` and `state.dat` kept in step, in that order; the tip in `state.dat`, and the tip before each block in its undo record; put right when opened; undo to the last final header and no further; the miner's chain kept and gone on with at each start | done: tested (power cuts at every write and sync of each file), and run (mined, stopped, started again) |
| Sync | next |
| `packet` module: the 22-byte header (big-endian), parsing with checks on length, version, type, `1 ≤ count ≤ max for the type` and `seq < count`; building headers; type names for logs | done |
| `count` limits: single-packet types must have `count = 1` | done |
| `count` limits for block fragments: at most 1,463 (`packet::MAX_BLOCK_FRAGMENTS`, from `block_bytes::MOST`) | done |
| `count` limits for transaction fragments | after the maximum size is decided |
| `blake3` module: hash, keyed hash, key derivation and output of any length, four side by side where they don't wait on one another; portable, no allocation, no `unsafe`; passes all 35 official test vectors in all three modes | done |
| `field` module: GF(2^128) for the proofs; the carry-less product by `PCLMULQDQ` or `PMULL` where the processor has it, tested bit for bit against the portable one | done, not used yet |
| `multilinear` module: polynomials by their values on the cube; `eq` and its table, folding a variable, the value at a point; no allocation | done, not used yet |
| `transcript` module: Fiat–Shamir challenges from BLAKE3 in hash domains 7 to 11, absorbing framed by length, grinding; no allocation | done, not used yet |
| `code` module: the Reed–Solomon code of the commitments, by the additive transform (Lin, Chung and Han), with folding as in FRI-Binius; no allocation | done, not used yet |
| `merkle` module: trees of hashes over a word, in hash domains 12 and 13; opening several leaves together, and checking them; no allocation after a tree takes its room | done, not used yet |
| `sumcheck` and `alg` modules: the sumcheck of sums of products, with and without weights, and of a sum of bits kept as words; its verifier written over any arithmetic; no allocation after setup | done, not used yet |
| `product` module: grand products of several tables at once, on a tree of products checked by a sumcheck a level; no allocation | done, not used yet |
| `circuit` module: circuits of 32-bit rows (AND constraints over XORs and rotations, field products, the bus), written once and run for the constraints or for the row; BLAKE3's compression as one; no allocation in making or checking rows | done, not used yet |
| `par` module: the prover's threads, started once as the node starts; work divided among them with no allocation and no lock, the caller waiting for every part; all of the proof's long loops use it | done, not used yet |
| `commit` module: committing to a multilinear polynomial by the code and Merkle trees, and opening it at a point (BaseFold, as FRI-Binius has it), with a second, smaller polynomial joining where the first is folded to its size, and work for the challenges where the level needs it; no allocation after setup | done, not used yet |
| `weights` module: a circuit's checks as sums over the bits of a row's words, for whoever proves, and at a point for whoever checks; no allocation after setup | done, not used yet |
| `switch` module: ring switching (Diamond and Posen), from a claim about a polynomial's bits to one about its elements, which the commitment opens; no allocation | done, not used yet |
| `argument` module: the proof that tables satisfy their circuits and that what they send on the bus is what they receive, all brought down to one opening of the rows' commitment, the programs' joining it; the verifier written over any arithmetic; no allocation after setup | done, not used yet |
| `reach`, `block` and `block_proof` modules: how far the chain has come, the root of a block's proof that states it before and after the block, and every table of a block's proof gathered from its transactions, the paths of its changes and the header before; a block proven in about 5 s and 2.4 GB on 12 threads | done, not used yet |
| `machine`, `hashes` and `recursion` modules: a proof checked by two tables, the machine's operations and the hash table's compressions, laid out once from the proof's shape and then made of each proof with no allocation | done, not used yet |
| `node` module: proofs that check proofs, the wrap of a leaf, the step from a node by a leaf and the join of two nodes, held to a set of names | done: wrap, step and join fit nodes of 2^19 and 2^16 rows; tested |
| `list` and `ahead` modules: transactions proven before their block is known, in parts that put what they do on a hashed list, for a proof that knows the block to do ([proof.md](proof.md)) | done: gathered, proven, wrapped and joined; and used by our own miner for all that its first leaf hasn't room for |
| `doing` and `part` modules: what such a list says, done to the state in a leaf of a block, which a tie (`node`) holds to the proof of the list | done: tested, and proven in a chain's proof of blocks known only after their transactions were proven |
| `chained` module: a chain's proof, a leaf at a time, the first wrapped and each block's first after it a step, the rest wrapped, tied and joined, one after another or many at once; in one room for every leaf and node | done: proven and checked at the main network's level, at most 4.7 GB, or 5.3 GB for blocks of more than one leaf; the main network's names built in, so whoever only checks lays nothing out, and whoever proves lays out each step the first time a leaf of its kind is taken (mining starts in about 3 s, not 12 to 15); the proof's bytes (`proven`), 417 to 424 KB, at most 440,746 |
| `genesis` module: the network's beginning, as the reference has it, all in one file: when it began, the first target (7 zero bits, where the difficulty starts) and, apart from it, the floor (6 zero bits, the easiest it may go), the first header's miner's bytes and nonce (to be a Bitcoin block's hash; zeros until then), the work, and the first header's mix, kept so no node does its work; the network's identity; the rules blocks are held to. `network::MAIN`'s nonce is its | done: tested |
| mining unless `--no-mine`, and the `mining` module: a miner thread that makes a block after each tip the network thread tells it of, and hands it back to be taken as any block is; for trying the node out | done: tested, and run (a block every 18 to 20 s, 4.9 GB) with a second node following |
| `wallet`, `wallet_thread`, `console`, `phrase`, `address`, `scrypt` and `aead` modules: the wallet in the node, which follows the chain on a thread of its own (see [Wallet thread](#wallet-thread)), and the prompt on its own thread, which signs; 12 words, `tab1…` addresses, the file under a password | done: tested, and run on the dev network with two nodes, a payment sent, mined and taken (see [The wallet](transactions.md#the-wallet)) |
| `mine` module: making a block after the tip, of transactions and the reward: its header without proving (the state after it from the paths of its changes), the proof (the block's leaves, each a step of the chain's), the nonce search, and its bytes; `StateTree::path` and `mine::Paths` give each change's path as the state is when it's made | done: tested, with two blocks mined, proven and taken in a slow test; the network's beginning and mining in the node to come |
| `block_check` module: whether a block after the tip is one to take: its bytes, the header following the tip, its statement, its work, the chain's proof, and then the state, cheapest first and nothing changed until the last | done: tested; nothing allocated; every block taken goes through it |
| `block_bytes` module: a block as it's sent and kept, `[header][inputs][outputs][operations on names][secrets shown][proof]`, with a count of the inputs in 3 bytes and of each of the others in 2 and the proof the rest; the header's body hash of what it spends and makes, held to before anything else | done: written and read with nothing allocated, at most 2,015,991 bytes; tested |
| `worked` module: a header's work as the proof's tables (the text and the cache read as memories, the items, their steps, the mixing), the reference's | done, not used yet |
| `header`, `target` and `work` modules: a block's header (the reference's, 236 bytes) and the checks of one that follows another; targets by `aserti3-2d`; the memory-hard work, from the text in `resources/` and a 16 MB cache, items of 256 steps | done, not used yet |
| `items` module: the proof's tables of a block's items, heads, signers, inputs and outputs, a row an item: the logic's registers a thread through them, each row held to its rule; each hash asked of the compression table, each signer of the signature table, each input's and output's change of the change table | done, not used yet |
| `items::policies` and `locks` modules: the proof's tables of policies, a row a way that's shown, an output it binds and a key it lists, and SHA-256 of a secret at a round a row | done: held to the plain code, and proven; the pool and the miner to come (see [policies](policies.md#order-of-work)) |
| `change` module: the proof's table of changes of the names and of the slots, a row a level of the tree: from the leaf before and the leaf after, beside the same nodes, to the root before and after; each change asked for by an item, and the roots a thread from one change to the next, in any order | done |
| `shared` module: the proof's table of changes of the outputs, all together, a row for each node of the tree that changes; each change asked for by an input or output, and one of the root's comes out | done |
| `logic` module: a block's rules item by item, as the proof's tables are to hold them: the registers one item leaves for the next, what each signer asks to be signed, and what each input and output changes in the state | done, not used yet |
| `signed` module: the proof's table of signatures of transactions, a row each, which checks a signature as `sphincs` does and asks the compression, WOTS+ and climb tables for its parts; says the key and the message on the bus. One signature proven in 0.18 s on 12 threads, checked in 2.9 ms | done, not used yet |
| `climb` module: the proof's table of climbs of trees, FORS and XMSS, a row a level, each hash asked of the compression table, the root said on the bus; held row by row, with no program; no allocation after setup | done, not used yet |
| `wots` module: the proof's table of WOTS+ keys, each from a signature of a message, at a layer: 273 rows of chain steps and the ends' one hash, every hash asked of the compression table, the key said on the bus; held row by row, with no program; no allocation after setup | done, not used yet |
| `compression` and `ask` modules: the table of BLAKE3 compressions that every other table asks to hash for it, matched on the bus by the list that says each; keyed hashes of any length gathered as BLAKE3 does them, a compression a block or parent; no allocation after setup | done, not used yet |
| `rand` module: OS entropy seeding a Blake3 CSPRNG with fast key erasure | done |
| Blocks between nodes: `TIP`, `GET_BLOCK`, `BLOCK_FRAGMENT`, `NO_BLOCK`; fetching by measured rate and round trip, never giving up; serving paced; a network thread and a chain thread; see [Blocks between nodes](#blocks-between-nodes) | done: the messages (`packet`), fetching (`fetch`, with a simulator), serving (`serve`), and the threads (`networking` with `keeper`, and `chain`); two nodes on one machine, one mining and one following; how blocks are fetched in block sync still open |
| The mempool on a thread of its own, whatever block is being applied: `mempool`, with `pool` and `relay`; see [Mempool thread](#mempool-thread) | done: it follows the chain by itself, and a full pool is as quick as an empty one |
| What waits for the disk, on a thread of its own: `filing`; see [Files thread](#files-thread) | done: our leaves, follow rules, stamps and fetched files; the wallet thread writes its own; the network thread syncs nothing |
| Serving on threads of its own, whatever block is being applied: `serving`, `links`, and readers of the store, the pool, leaves and files; see [Serving threads](#serving-threads) | done, by a queue of its own and four disk readers |
| Header sync: down from a proven tip, `GET_HEADERS` and `HEADERS`; see [Header sync](#header-sync) | done (`header_sync`, through `fetch`), kept in `sync.dat` (`sync_file`), served from the store (`serve`), in the network thread |
| Workers, routing | later |
| Bans: temporary, escalating, of an IP, in the peer table; see [Bans](#bans) | done (`bans`, `peers`) |
| Budgets, retransmission | later |
| Per-chunk checks, streaming to disk | deferred |

## Open questions

1. **Maximum block size and maximum transaction size**: decided, a block
   by its bytes (see [Size limits](#size-limits)), a transaction 128 KiB for
   relaying (see [the relay rules](#the-relay-rules)).
2. **Byte order.** Proposed: big-endian, which the header code already uses.
3. **Message types and payload formats**: what `HELLO` carries besides
   its echo. (Blocks are [decided](#blocks-between-nodes), and
   transactions [proposed](#transactions-between-nodes).)
4. **Connections**: a peer that forgets us now tells us with a `RESET`,
   prompted by our `PING` or, if we're the ponger, our probe (decided,
   implemented).
   (Decided: [inbound eviction](#inbound-eviction), stateless handshakes with cookies, the connection limits, and
   the timing in [Connecting](#connecting-hello).)
   - **Peer exchange**: how many addresses `PEERS` sends and which ones, and
     how the address book resists poisoning.
5. **Retransmission**: window size, how missing fragments are reported,
   timers, and pacing.
6. **Fragment payload rule.** Proposed: every fragment except the last carries
   exactly 1,378 bytes. Related: whether to align fragments with Blake3's
   1,024-byte chunks for per-chunk checks.
7. **Workers**: queue capacity. (The count is decided: physical cores minus
   one by default, configurable.)
   - **Monitoring.** Which counters production needs (for example packets
     received, dropped for full queues, oversized, bad headers) and how they
     leave the process, since load tests run nodes as separate processes and
     can't read in-process memory. Options include a periodic stats log line
     or a stats message. Until then, counters exist only in unit tests.
8. **Flood control**: decided and implemented for each peer (see
   [Reader](#reader)); nothing is counted by IP.
9. **Bans**: decided and implemented (see [Bans](#bans)). Still open:
   banning by hand.
10. **Pong handling**: the reader counts a `PONG` as hearing from the peer,
    checks its nonce, and records its round trip (decided, implemented).
11. **NAT traversal**: not discussed yet. Peers behind NAT can't receive
    unsolicited packets. Notes so far:
    - **Restarts behind NAT keep their address**, normally: a NAT's mapping
      belongs to the inside address and port, not the process, so a node
      restarting on the same port reuses it. A public address changes
      rarely (ISP reassignment, router reboot, mobile networks), and then
      it's simply a new peer; the old entry times out. Not handled
      specially.
    - **Idle timeouts:** NATs drop a quiet UDP mapping, often after 30
      seconds to 2 minutes. Handled: `PING`s every 25 seconds keep every
      connection's mappings fresh (see
      [Liveness](#liveness-ping-and-pong)). Still open: reaching a node
      behind NAT that hasn't connected out to us first.
