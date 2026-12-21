# tabminer network protocol

Status: **draft**, 2026-12-20. Written from the design discussion; nothing
here is final until reviewed.

Each decision is marked:

- **Decided**: agreed in discussion.
- **Proposed**: suggested, not yet confirmed.
- **Open**: needs an answer; see [Open questions](#open-questions).

## Goals and constraints

- **Peer-to-peer node** for a blockchain. Blocks are about 2 MB at most and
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
  and Windows in CI. All OS-specific code lives in `src/platform.rs`, and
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
| Delivery | Not guaranteed. Lost fragments are recovered by the protocol itself (a "mini-TCP": a window of fragments in flight plus requests for missing ones). | **Decided** in principle; details **Open** |
| Socket receive buffer | OS defaults; no `setsockopt`. Revisit only if load tests show drops. | **Decided** |

### Why OS default buffers, for now

Measured on the dev machine (Linux x86-64, loopback):

- The default receive buffer (212,992 bytes) holds **92** packets of 1,400
  bytes, or **221** small ones. The kernel charges about 1 KB per packet in
  bookkeeping.
- A reader that never pauses keeps up with about **330,000 packets/s**.
  Drops happen only when the reader stops reading while packets keep arriving.
- Expected load: transactions average 125–250 KB/s (under about 7,000
  packets/s even if every transaction arrives from 8 peers). Blocks are about
  1,522 fragments each. If sent unpaced at 1 Gbps, a block arrives in about
  16 ms and the buffer covers only about 1 ms of reader stall. **Paced** with
  a window of, say, 64 fragments, at most about 64 packets wait per transfer,
  well within the default buffer.

So the protocol's window, not the socket buffer, keeps bursts small. On
Linux, per-socket drops show up in `/proc/net/udp`. If the buffer ever does
need raising: `setsockopt(SO_RCVBUF)` is about 25 lines of per-platform code,
and on Linux it is capped by `net.core.rmem_max`, which the stock kernel sets
to the same 212,992 bytes, so operators would also need to raise that sysctl.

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
| Block | about 2 MB (**Open**: exact value) | ⌈max / 1,378⌉, e.g. **1,522** for 2 MiB |
| Transaction | **Open** | ⌈max / 1,378⌉ |
| Single-packet messages | 1,378 B | 1 |

## Message types

**Proposed** initial set:

| Value | Type | Packets | Handled by | Purpose |
|---:|---|---|---|---|
| 1 | `PING` | 1 | Reader, replies with `PONG` | Liveness. *(Implemented.)* |
| 2 | `PONG` | 1 | Reader | Reply to `PING`: header only (22 bytes), with the `PING`'s ID so the sender can match it. Never bigger than the `PING`. *(Implemented: sent; received ones are dropped until the node sends its own pings.)* |
| 3 | `HELLO` | 1 | Reader | Introduce yourself and prove your address is real; see [Connecting](#connecting-hello) |
| 4 | `GET_PEERS` | 1, padded to 1,400 bytes | Reader, replies with `PEERS` | Ask a connected peer for addresses of other peers |
| 5 | `PEERS` | 1 | Reader | Up to 229 peer addresses |
| 6 | `BLOCK_FRAGMENT` | 1..max | Workers | Part of a block |
| 7 | `TX_FRAGMENT` | 1..max | Workers | Part of a transaction |
| 255 | `TEST_STOP` | 1 | Reader, which exits its loop | **Unit tests only** (`cfg(test)`); see [Shutdown](#shutdown). Normal builds treat 255 as an unknown type. |

**Open**: announcing blocks and transactions, requesting them, and reporting
missing fragments and acknowledging, including their payload formats and
which thread handles each.

### Connecting (HELLO)

**Decided.** UDP source addresses can be forged, so a single HELLO proves
nothing about where it came from. So the handshake echoes each side's random
value back. That value is the HELLO's own header ID (random and fresh for
every HELLO), so the payload is just the 16-byte `echo`:

```
A → B   HELLO(id = a,  echo = 0)
B → A   HELLO(id = b,  echo = a)   A now knows B's address is real
A → B   HELLO(id = a2, echo = b)   B now knows A's address is real: A is connected
```

Each side remembers the ID of the HELLO it sent, to check the echo.

- **All three are the same size**, so a forged source address gets no
  amplification. That lets the reader handle HELLO itself, with IDs and
  connection state kept in its fixed-size peer table.
- **Attackers who can't see the traffic can't complete it**, since they never
  see the other side's ID. Someone on the path still can, which is the same
  limit as everything else (see [Security](#security-model)).
- **Connected** means the handshake completed. Unknown senders may only send
  `HELLO` and `PING`; everything else from them is dropped.
- **Open**: what else HELLO carries, such as the sender's chain tip, so peers
  can decide whether they need to sync.
- **Who to connect to** (**Decided**): seed peers from a repeatable
  `-p, --peer <ip:port>` option (IPv4 only, like `--listener`). The node sends
  `HELLO` to each when it starts.
- **Peer limit** (**Decided**): configurable `max_peers`, default **256**, with
  a `--max-peers` option. For comparison, Bitcoin Core's current default is
  200 connections (8 full-relay and 2 block-relay-only outbound, the rest
  inbound); for many years it was 125. Each table entry is tens of bytes.
- **Half-finished handshakes** (**Proposed**): their own table of the same
  size, with entries expiring after a few seconds, so a HELLO flood can never
  push out connected peers.
- **Persistence** (**Decided**): the peer table lives in the reader's memory
  for now; saving it comes later with the data store.

### Timer thread (TICK)

**Decided:** a separate thread that wakes once a second and checks whether
anything is due. The first job is resending HELLOs that got no reply.

**Proposed:** the timer thread only *wakes* the reader; the reader does the
work. Handshake state is in the reader's peer table, and having the timer
thread change it directly would mean a lock on every packet.

- The timer sends an internal `TICK` packet to the reader's own socket over
  loopback. The reader accepts it only from the timer's exact address (a
  socket the timer binds on 127.0.0.1 at startup). Kernels drop packets from
  the network that claim a loopback source, so nobody outside the machine can
  forge one.
- To keep an idle node quiet, the reader sets an atomic flag only while
  something is due, such as a HELLO awaiting a reply. The timer still wakes
  every second, but only sends `TICK` when the flag is set, so an idle reader
  never wakes.

### Peer exchange (GET_PEERS / PEERS)

**Proposed. Deferred until the data store exists**, since the address book
needs it. Until then the reader drops both types.

- A `PEERS` reply is bigger than a minimal request, which would let a forged
  request aim a larger reply at a victim. So `GET_PEERS` must be **padded to
  the full 1,400 bytes**, and a `PEERS` reply is never bigger than that. This
  keeps it within the reader's rule and lets the reader answer itself. QUIC
  uses the same trick for its first packet. Peer exchange is rare, so the
  padding costs little.
- The reader only answers `GET_PEERS` from connected peers.
- `PEERS` payload: a 2-byte entry count, then entries of 6 bytes (4-byte IPv4
  address, 2-byte port). At most 229 fit in one packet.
- **Open**: how many addresses to send, and which ones. Peer-list poisoning,
  where an attacker floods your address book with their own nodes to set up
  an eclipse attack, is a classic problem; Bitcoin's address manager spreads
  addresses across buckets by source network to resist it.

## Threads

```
            ┌──────────────── reader thread ────────────────┐
UDP ───────►│ recv_from (blocking) → check header            │
socket      │   ping/pong: answer here                       │
            │   everything else: worker = SipHash(id) % N    │
            └──────┬──────────────────────────────┬─────────┘
                   │ packet copied by value (try_send; drop + count if full)
                   ▼                              ▼
            ┌─ worker 1 ─┐       ...       ┌─ worker N ─┐  owns its messages:
            └─────┬──────┘                 └─────┬──────┘  reassembly, retransmit
                  └──────────────┬───────────────┘         requests, budgets, checks
                                 ▼
                       ┌── state thread ──┐   sole owner of chain/mempool;
                       └──────────────────┘   applies results in order
   replies: any thread calls send_to on its own copy of the socket
```

### Reader

**Decided.** One thread, kept simple: its work per packet is small and fixed,
it never waits on anything except the socket (no locks, no full queues), never
allocates, and keeps no per-message state.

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
   has expired, a token-bucket rate limit topped up from the time since the
   sender's last packet, and half-finished handshakes expired when their
   table slot is needed. Work that must happen even when nothing arrives,
   like resending an unanswered HELLO, is triggered by the
   [timer thread](#timer-thread-tick). Workers keep their own timers.
2. **Check the header** without keeping any state: length ≥ 22, known
   `version` and `type`, `count ≥ 1`, `seq < count`, and `count` within the
   limit for the type.
3. **Count per source IP** for flood control, in fixed-size tables allocated
   at startup that evict old entries (details **Open**).
4. **Answer by itself** only requests that meet all of these (**Decided**):
   - fixed, small cost (no allocation, no waiting);
   - no shared state, or only the reader's own fixed-size tables;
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

- tracking which fragments have arrived (a bitmap: about 190 bytes for a
  2 MiB block);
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
single thread owns the chain and mempool and applies results in order. Every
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

**Decided.** Bans escalate but are always temporary, capped at 6–24 hours
(**Open**: the exact cap). "Permanent" means repeatedly hitting the cap.

- **Proposed** schedule: 10 minutes for the first offense. Another offense
  while the record is active escalates the ban (e.g. 1 h, 6 h, then the cap).
  The record decays after a period of good behavior.
- Kept in a fixed-size table that evicts the oldest entries, like the reader's
  other tables. Not saved to disk, or saved with expiry times.
- Operators can still ban permanently by hand.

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

## Shutdown

**Decided: crash-only.** The node has no shutdown path and no signal
handling: it stops when the process is killed (Ctrl-C, `SIGTERM`, a crash),
and correctness comes from always being able to recover from that.

- **The block store must be crash-safe (ACID)** anyway, because power loss,
  out-of-memory kills and panics happen regardless. A separate clean-shutdown
  path would be rarely exercised, while the crash path is exercised every
  time.
- **Nothing else needs a clean shutdown.** Log lines are written with one
  unbuffered `write` each, so a kill loses none. UDP has no connections to
  close; peers just time out. The OS frees the socket.
- **Unit tests stop the reader with a `TEST_STOP` packet.** The type and the
  check exist only under `cfg(test)`, so normal builds can't contain them. The
  test helper re-sends it until the server thread exits, since UDP can drop a
  single packet. Integration and load tests run nodes as separate processes
  and kill them, the same as production.

## Current implementation

| Piece | State |
|---|---|
| IPv4-only listener in `NodeConfig`, with `ListenerIsIpv6` error | done |
| `NodeConfig::log`: the server creates its own logger | done |
| `Server::bind`: UDP socket, precise bind errors (`ListenerAddressInUse`, `ListenerAddressNotAvailable`, `ListenerPermissionDenied`) | done |
| `Server::run`: blocking reader loop with no timeout; drops packets over 1,400 bytes, received whole into a 64 KiB buffer; checks every header and drops bad ones; ignores Windows' ICMP resets; logs what it receives, sends and drops with `--debug` | done |
| `PING` answered with `PONG` by the reader, with no allocation | done |
| Packet counters (packets, bytes, oversized, bad headers): **unit tests only** (`cfg(test)`), so tests can tell when packets have arrived. Normal builds have none | done |
| `TEST_STOP` (unit tests only) | done |
| `packet` module: the 22-byte header (big-endian), parsing with checks on length, version, type, `1 ≤ count ≤ max for the type` and `seq < count`; building headers; type names for logs | done |
| `count` limits: single-packet types must have `count = 1` | done |
| `count` limits for block and transaction fragments | after the maximum sizes are decided |
| `blake3` module: hash, keyed hash, key derivation and output of any length; portable, no allocation, no `unsafe`; passes all 35 official test vectors in all three modes | done |
| `rand` module: OS entropy seeding a Blake3 CSPRNG with fast key erasure | done |
| `HELLO` handshake, `--peer`, `max_peers`, peer tables, timer thread, unknown-sender rule | next |
| `GET_PEERS` / `PEERS` | with the data store |
| Workers, routing | after `HELLO` |
| Flood counters, budgets, bans, retransmission | later |
| Per-chunk checks, streaming to disk | deferred |

## Open questions

1. **Maximum block size and maximum transaction size**, which set the `count`
   limits.
2. **Byte order.** Proposed: big-endian, which the header code already uses.
3. **Message types and payload formats**: announcing and requesting blocks
   and transactions, reporting missing fragments and acknowledging, and what
   `HELLO` carries besides its echo (e.g. the sender's chain tip).
4. **Connections**: how long a connection lasts without traffic, how
   `HELLO`s are rate-limited, and how many times an unanswered `HELLO` is
   resent before giving up. (The peer limit is decided: 256 by default.)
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
8. **Flood control**: what is counted per IP, the limits, and table sizes.
9. **Bans**: first duration, escalation steps, the cap (6 or 24 h), decay
   period, table size, and whether to save them.
10. **Pong handling**: does the reader only count pongs, or record round-trip
    times for the peer?
11. **NAT traversal**: not discussed yet. Peers behind NAT can't receive
    unsolicited packets.
