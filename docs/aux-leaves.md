# Aux leaves: design

Status: agreed, 2026-12-27, and implemented (the
[order of work](#order-of-work)): `src/aux_tree.rs` (the tree, answers,
proofs), `src/aux_own.rs` (our miner's leaves), `src/aux_kept.rs` (what's
held, and why), `src/aux_get.rs` (fetching), `src/aux_follow.rs` (follow
rules), `src/aux_file.rs` (files: their trees, holding, fetching),
`src/aux_node.rs` (the node's aux state), `src/aux_console.rs` (the
commands), wired in `src/keeper.rs`.

This covers the leaves a miner can commit to in a header's `aux` field, how
nodes fetch, keep and serve them, and how they fetch the files a leaf may name.

**[agreed]** marks what has been settled.

## What it is, and what it isn't

A header has 32 bytes that are its miner's own, `aux` (`src/header.rs`). The
work is done over them, so nobody but the miner could have made them what they
are. Nothing in the chain's rules reads them, and neither does a block's proof,
which takes them in only as part of the header's hash.

- **Not consensus [agreed].** A block is valid whatever its `aux` holds. Nothing
  here changes the genesis header, the proof or the block format, and nodes with
  and without it run side by side. A node that doesn't know the new messages
  drops them without a word (`src/server.rs`), with no ban.
- **No meaning [agreed].** `aux` is the root of a tree of 32-byte leaves, and
  that's all this node knows. What a leaf, a subtree or a file is for (a
  consensus file for onion routing, a timestamp, a network's settings) belongs
  to whatever is built on top. Unlike the reference (`tmp/z/src/consensus.rs`),
  this node counts no votes and reads no file.
- **Opt-in only [agreed].** No node ever fetches leaves or files on its own. It
  fetches only what its operator asked for, by a one-off `aux get` or a follow
  rule, and it serves only what it holds.
- **Scales linearly [agreed].** What a node keeps grows with what its operator
  asks for and what its miner commits to, like the outputs set grows with use,
  and what it fetched under a rule expires on that rule's keep (see
  [Keeping](#keeping)). That's within the lifetime rule.

## The tree

A leaf is a **position** and a **32-byte value** **[agreed]**. A position is a
depth `d` and an index `i < 2^d`: the path from the root, one bit a level, the
first bit the highest of `i`.

- Depth is at most 32 **[agreed]**, so an index is 4 bytes.
- Positions are **prefix-free** **[agreed]**: no leaf lies on another's path. So
  leaves can sit at different depths, and a protocol can claim a whole subtree,
  such as everything under (4, 0), and lay out its own leaves inside.
- A branch with no leaf is an empty subtree, worth zero at every level: a node
  whose two children are zero is zero, not their hash **[agreed]**. That's
  what makes a depth-32 tree with a few leaves cheap to build and to check.

Hashing **[agreed]**, with two new domains (`src/domain.rs`):

- leaf = `H(AuxLeaf, value)`
- node = `H(AuxNode, left, right)`, unless both are zero
- `aux` = the root, or **zero when there are no leaves** **[agreed]**, so a
  header says at a glance that it has none. Every block mined so far has
  `aux` zero, so they all read as having none.

Leaves and nodes are hashed under different domains because leaves sit at mixed
depths: a node's hash must never pass for a leaf's, or someone could show an
inner node as a leaf.

**A proof** that a value is in a block is its position and the `d` hashes beside
its path, checked up to the header's `aux` **[agreed]**. Anyone holding the
header can check it, with nothing fetched.

## The miner's leaves

A miner holds a set of leaves, each with a kind and an on/off switch
**[agreed]**:

- **Standing:** in every block it makes until removed. For a consensus file, a
  network's settings and the like.
- **Once:** in every block it makes while switched on, and switched off when a
  block of its holding the leaf is in the chain. If that block is undone by a
  reorg, the leaf is switched back on **[agreed]**. For timestamps.

Any leaf can be switched off and on, or removed **[agreed]**. Removing a once
leaf cancels it: for when another miner's block already has it. The node knows
only about its own blocks, so finding out what other miners included is for a
tool outside the node.

A change counts from the next block the miner starts. The set is kept in the
data dir, so a restart keeps it **[agreed]**. The miner also keeps the leaves
of every block it made, as long as it keeps the block, so it can serve them: they
differ from block to block as once leaves come and go. A node keeps blocks back
to the horizon (`state::MAX_REORG`, 1,008 blocks, three weeks at 30-minute
blocks), so that's how long.

The once leaves under a subtree are laid out anew for each block, at one depth
under it: as few levels as there's room for them, in the order they were given.
One sits at the subtree itself, two one level down, three or four two levels
down, and so on. A leaf's place in a block is shown with it (`aux`), for its
proof.

## Fetching and serving

### Serving

Any node answers for what it holds **[agreed]**: the leaves of blocks it mined,
and whatever it fetched, whole blocks or single subtrees. For anything else it
answers `NO_LEAVES`. That's no fault: the asker asks its next peer. A node never
fetches on another's behalf.

So leaves spread as nodes opt in. Node 1 mines a block with a leaf; node 2
fetches it from node 1; node 3 can then fetch it from either. Before node 2 has
it, node 3's request to node 2 gets `NO_LEAVES`.

If nobody fetched a block's leaves, only its miner holds them, and they're gone
with it. A timestamp's owner keeps their own proof, so that's fine there; a
protocol that needs its leaves to last has its users follow them.

### Fetching, from the top down

A subtree is fetched the way state units are (`src/state_unit.rs`): from the top
down, each answer checked against a hash the asker already has **[agreed]**.

- `GET_LEAVES` asks for the subtree at a position of a block.
- If the subtree holds at most 32 leaves **[agreed]**, the answer is the
  leaves.
- Otherwise it's the 16 hashes 4 levels down **[agreed]**, and the asker goes
  down into each one that isn't zero.
- Each answer must rebuild to the hash the asker expected: the header's `aux` at
  the top, then the hashes of the answer above. A node takes only answers to its
  own requests, and bans a peer whose answer doesn't rebuild, as for a block that
  fails its checks.
- Each peer is sent at most 64 KiB of answers at once (`LEAVES` and `FILE`
  together), then 256 KiB a second: an ask past that isn't answered, and its
  asker asks another peer, as for one lost. (Not state serving's pace, which is
  for multi-part answers: an answer here is one packet.)

Either answer fits one packet, with no reassembly. A node can fetch a single
subtree alone: one under (4, 0) goes down from the root's hashes and never sees
the rest of the block.

### Files

A leaf's value may be the BLAKE3 hash of a file **[agreed]**. Whether it is
belongs to the protocol: timestamps never need their file on the network, a
consensus file does.

- **The hash is plain BLAKE3 of the file's bytes [agreed]**, not the chain's
  keyed hashing, so anyone can check it with `b3sum`.
- **Fetched by hash [agreed]:** `GET_FILE` goes down BLAKE3's own tree from
  the top, the same way as the leaves. Inner answers are chaining values, and
  the bottom answers are the 1 KiB chunks BLAKE3 hashes in, which fit a packet.
  Each is checked as it comes, so a bad part is caught at once and its sender
  banned. The first answer gives the file's length, so a file over the limit is
  skipped before any of it is fetched.
- **Held and served** like leaves: a node serves the files it holds, and answers
  that it hasn't any other.

As built:

- **A part** is a node of BLAKE3's tree: its first chunk and how many. The
  answer for a part is the chaining values of the parts 5 levels below it (or
  as far as chunks go), at most 32, so one packet; for a chunk, its bytes. The
  first ask is for the root, whatever it is (a count of 0), and every answer
  gives the file's length, so the shape of the tree is known from the first.
  A length that's false fails the checks: the values at the root only make the
  hash in the true shape, and a chunk's value covers its bytes.
- **Held** in the data dir's `files/`: the file, named by its hash in hex,
  and `HASH.tree`, the chaining values of its whole, aligned subtrees, about
  two a chunk (6% beside the file). So an answer is read, never hashed; the
  few nodes on the right edge that aren't whole are made of their children.
  `files.dat` says why each is held (added, fetched, followed to a height, or
  ours: named by a leaf of our miner's): a file goes when nothing holds it. What a crash leaves half done is let go of
  as the node starts.
- **Fetched** a part at a time, up to 8 asked at once, of the peers that
  haven't said they haven't it; each answer is checked as it comes and written
  in place (`HASH.part`), with the values it gave and made into the tree, so a
  file fetched whole needs no second pass. It's renamed when whole.
- **`file add PATH`** copies the file into `files/`, hashing it and making its
  tree as it goes, on the prompt's thread, so the chain thread never waits on
  it. `file get HASH [max=SIZE]` fetches one by its hash, at most 1 GiB unless
  it says. `file remove HASH` lets go of one held by either; `file` lists
  them.
- **Under a rule with `files`**, each leaf of a block under it, up to 32, is
  taken as a file's hash, once the block's leaves are fetched. One held already
  is held for the rule too (to the latest block's keep); the rest are fetched
  one at a time in what's left of the block's budget. Many leaves name no file:
  a file no peer has is given up on after 3 rounds, quietly.
- **Never fetched twice:** a file held isn't fetched again, whatever block
  names it. Nor is a subtree of leaves: what's held is found by its position
  and hash too, so a subtree a block has as another did (a standing leaf, say)
  is taken from what's held, not asked for. What's followed is let go of only
  once the rules' fetches have caught up with the tip, so what the new blocks
  have again is never let go of on the way.
- **Paced:** each peer is sent at most 64 KiB of answers at once, leaves and
  files together, then 256 KiB a second.

## Following

One setting covers both sides **[agreed]**: a node **follows** a subtree.

    aux follow DEPTH INDEX [files] [max=SIZE] [keep=BLOCKS]

Following a subtree means:

- **Fetch:** for each new block, fetch its leaves under the subtree, with
  retries, and keep them. With `files`, also fetch each file a leaf's value
  names.
- **Advertise:** tell each peer, once connected, what we follow (`FOLLOWS`).
  When we come to hold a block's leaves under a subtree, by mining or fetching,
  tell the peers that follow an overlapping one (`HAVE_LEAVES`) **[agreed]**. It
  says that we hold them, never what they are, so nothing arrives unasked. They
  fetch from us at once, rather than at their next retry.
- **Serve** what we fetched.

`max` is **one byte budget per block** for all the rule fetches **[agreed]**:
the leaves (37 bytes each) and the hashes on the way down, and with `files`, the
files too. A file is fetched only if it fits what's left; it's skipped and
logged otherwise. The default is 1 MiB, the reference's file limit: room for a
consensus file, or about 28,000 leaves. It's a node setting, not a chain rule: a
protocol whose users agree on 2 MiB files has them follow with `max=2MiB`.

`keep` is how many blocks what the rule fetched is kept for (see
[Keeping](#keeping)).

Retrying is bounded **[agreed]**: a leaf or file nobody publishes is asked for
a set number of times, then given up on. Polling stays as the fallback for peers
that don't advertise and for blocks from before the rule was made.

As built:

- A node has at most 4 rules, none overlapping another: a `FOLLOWS` carries
  them all. A rule at the position of one it has replaces it. Rules given with
  `--follow` hold for the run, over any kept one they overlap; `aux unfollow`
  of one of them is for the run too.
- A block is queued for each rule as it becomes the tip, once the node isn't
  syncing. When a rule is made, or the node starts, the last 8 blocks
  (`aux_node::BACK`) are looked at too: anything from before is for
  `aux get`. Each block's subtree is fetched once (a fetch given up on can be
  had again, by a `HAVE_LEAVES`); at most 64 wait, the oldest let go of.
- Rule fetches go one at a time, beside the operator's `aux get`. What's held
  already, by mining or another fetch, isn't asked for again: it's held for
  the rule too.
- A rule's fetch that finds leaves logs it; one that finds none says nothing.
  One stopped at `max` logs the leaves and bytes it took, and keeps them.

Examples:

- **Onion routing:** `aux follow 4 0 files`. The node fetches each block's
  leaf, the consensus file it names, and advertises both. What the file says is
  for the onion layer to read.
- **A timestamping service:** `aux follow 4 15`, to collect and serve every
  block's stamps.

With no rule, a node fetches nothing and advertises nothing **[agreed]**.

### Finding a protocol's nodes

A node whose peers follow nothing it follows hears nothing. So nodes pass on
who follows what **[agreed]**, in messages of their own: `HELLO` is exactly 38
bytes so that its answer is never larger than an unproven request, and `PEERS`
packs 228 addresses a packet, which entries carrying follows would cut to a few
dozen.

- **`FOLLOWS`:** a node's own rules, positions and whether it follows files,
  sent to each peer once connected and again when they change. First-hand.
- **`GET_FOLLOWERS` (depth, index):** which nodes do you know that follow this?
  Answered with up to about 200 addresses, from the `FOLLOWS` the answerer's own
  peers sent it.

This node answers `GET_FOLLOWERS` but never acts on it: it's for other nodes and
wallets to find a protocol's nodes and connect to them. It answers each peer at
most once a second, with its other connected peers' addresses, as it reaches
them; addresses on its own network only to an asker on it, as for `PEERS`. The
request is padded to the largest packet, so the answer is never larger. Each peer's follows sit
in fixed slots in the peer table, 4 a peer **[agreed]**, so nothing is
allocated.

## Keeping

**[agreed]**:

- **Under a rule:** `keep=N` keeps a block's leaves and files fetched under the
  rule for `N` blocks after that block (held while the tip is at most the
  block's height plus `N`); `keep=0` keeps them forever. A file is
  kept while any rule still needs it: one named by a standing leaf is named
  again in every block, so it stays as long as miners keep committing it.
- **One-off fetches and added files** (`aux get`, `file get`, `file add`): until
  removed (`aux drop`, `file remove`).
- **The miner's own leaves:** as long as the block: back to the horizon, 1,008
  blocks.
- **The files our leaves name**, given to `aux keep` or `aux once` by path:
  while the leaf is ours, on or off, then for 1,008 blocks after it's taken out
  or, for a once leaf, after the block it went in **[agreed]**. So a file
  committed anew each day doesn't pile up, and followers have time to fetch
  each. `file add` as well keeps one for good.
- **Unfollowing** stops fetching; what was fetched expires on the rule's keep.

The default keep is forever for leaves alone, 37 bytes a leaf; with `files`, a
keep must be given **[agreed]**.

An answer may be held for several reasons at once (mined, fetched, followed):
it goes when none holds it any more, so `aux drop` lets go only of what no rule
or block of ours still needs.

`aux list` shows everything held, what each takes and when it goes.

## Commands

At the prompt **[agreed]**:

| Command | Does |
|---|---|
| `aux` | our miner's leaves and our follow rules: each leaf's kind and state, and for once leaves the block it went into |
| `aux list` | everything held for others: blocks' leaves and files, why each is held (a rule, a one-off fetch, added), the bytes it takes and when it expires; and the total |
| `aux keep DEPTH INDEX VALUE` | a standing leaf |
| `aux once VALUE DEPTH INDEX` | a once leaf at that position |
| `aux once VALUE under DEPTH INDEX` | a once leaf at the first free position under that subtree, deeper as it fills |
| `aux off` / `aux on` / `aux remove` `DEPTH INDEX` | switch a leaf off, on, or take it out (cancelling a once leaf) |
| `aux get HEIGHT\|tip [DEPTH INDEX [files [max=SIZE]]]` | fetch a block's leaves, or one subtree's, once; with `files`, then the file the one leaf there names, unless it's held |
| `aux HEIGHT` | the leaves held for a block, or that none are |
| `aux proof HEIGHT DEPTH INDEX` | a held leaf's proof, up to the header's `aux` |
| `aux follow DEPTH INDEX [files] [max=SIZE] [keep=BLOCKS]` / `aux unfollow DEPTH INDEX` | follow a subtree, or stop |
| `aux drop HEIGHT` | let go of a block's leaves fetched by `aux get` |
| `file at HEIGHT\|tip DEPTH INDEX` | where the file is, in full, that the block's leaf there names |
| `file at DEPTH INDEX` | the same of every block whose leaves are held, the latest first |
| `file add PATH` | hold and serve a file |
| `file get HASH` | fetch a file by its hash, once |
| `file remove HASH` | let go of a file held by `file add` or `file get` |

`VALUE` is 64 hex digits, or else a path: the file's BLAKE3 hash is used
**[agreed]**. `aux keep` and `aux once` given a path hold and serve the file too,
as `file add` does **[agreed]**: held first, so it's there to fetch by the time
a block names it. It's a copy, by its hash: a file changed since is given again. Given its hash, a file isn't
held. A file whose name is 64 hex digits is written `./NAME`. Positions
that aren't prefix-free are refused.

Follow rules can also be given at startup, repeatably:
`--follow 4:0:files:max=2MiB:keep=1008` **[agreed]**. Rules and leaves set at the prompt are kept in the data dir.

## Messages

All are single packets **[agreed]**. Sizes are after the 22-byte packet header.

| Message | Carries |
|---|---|
| `GET_LEAVES` | block id (32), depth (1), index (4) |
| `LEAVES` | block id, depth, index, then either up to 32 leaves (depth 1, index 4, value 32 each) or 16 hashes (512) |
| `NO_LEAVES` | block id, depth, index |
| `FOLLOWS` | the sender's rules: up to 4, each depth, index and whether files |
| `GET_FOLLOWERS` | depth, index |
| `FOLLOWERS` | depth, index, then up to about 200 addresses (6 bytes each) |
| `HAVE_LEAVES` | block id, depth, index |
| `GET_FILE` | file hash (32), the part of its tree: first chunk (8), count (8; 0 for the root) |
| `FILE` | file hash, the part, its length (8), then chaining values or a 1 KiB chunk |
| `NO_FILE` | file hash, the part |

A `HAVE_LEAVES` for a block we don't know, or a subtree we don't follow, is
dropped.

## Order of work

**[agreed]**:

1. The tree, the miner's leaves and their commands, `aux get`, serving.
2. Follow rules and keeping, with `FOLLOWS`, `HAVE_LEAVES` and
   `GET_FOLLOWERS`.
3. Files.

Control from outside the node (a watched file or a local socket, so a tool
could switch off a once leaf another miner's block already holds) is out of
scope for this node **[agreed, 2026-12-27]**: the prompt is its control, and
tests simulate such a tool through it.

## Open questions

- Whether this node should ever connect to followers it learns of, rather than
  leaving that to other nodes and wallets: not for now.
