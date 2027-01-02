# Aux leaves: design

Status: agreed, 2026-12-27, and implemented (the
[order of work](#order-of-work)): `src/aux_tree.rs` (the tree, answers,
proofs), `src/aux_own.rs` (our miner's leaves), `src/aux_kept.rs` (what's
held, and why), `src/aux_get.rs` (fetching), `src/aux_follow.rs` (follow
rules), `src/aux_file.rs` (files: their trees, holding, fetching),
`src/aux_node.rs` (the node's aux state), `src/aux_console.rs` (the
commands), wired in `src/keeper.rs`.

The commands people use are in `src/share.rs`, and stamps in `src/stamp.rs`
([What it's for](#what-its-for)).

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
- **Some by default, and the rest opt-in [agreed, 2026-12-31].** Every node fetches and
  serves the files named under (4, 0) to (4, 14), and the stamps under (4, 15), unless
  it's told not to: or what's published wouldn't spread
  ([Followed by default](#followed-by-default)). Anything else it fetches only if its
  operator asked for it, by a one-off `aux get` or a follow rule; and it serves only what
  it holds.
- **Scales linearly [agreed].** What a node keeps grows with what its operator
  asks for and what its miner commits to, like the outputs set grows with use,
  and what it fetched under a rule expires on that rule's keep (see
  [Keeping](#keeping)). That's within the lifetime rule.

## What it's for

This node is the reference: it shows how the chain and its network work, for
developers to test with and build on. Aux leaves serve two uses, which want
opposite things **[agreed]**:

| | A shared file (onion routing's consensus file) | A timestamp |
|---|---|---|
| In blocks | every block, while it's current | one block, once |
| What's in it | public, spread to followers | private: only its hash leaves the machine |
| Who needs it | whoever uses that protocol | its owner |
| What lasts | nothing: old ones go | the proof, for good |
| Costs the network | an ask a block for each follower, and the file when it changes | 37 bytes at each node for a week, and its payment's fee if it was sent with one |

**Shared files:**

- `publish 4 0 consensus.txt`: our blocks name the file at (4, 0), and we serve
  it. Done again with a new file, that takes the old one's place.
- `follow 4 0`: fetch the file blocks name there whenever it changes, and serve
  it. Each is kept 100 blocks after the last block that names it, unless
  `keep=` says.
- `show 4 0`: what the last 100 blocks name there, how many name each, and
  where each file is. It counts and no more: which file to go by (what most
  blocks name, or who signed it) is for the software that reads it. One block
  shows only what its miner chose.

**Timestamps:**

- `stamp contract.pdf`: the document's hash goes in a block: whichever takes the
  payment it's sent with ([Stamps sent with transactions](stamps.md)). Or, with
  `mine` after it, the next one this node mines, free. The document is neither
  copied nor served.
- `verify contract.pdf` (or its hash): whether it's stamped, by the hash of what's in it
  now, and its proof. With `> contract.proof`, the proof is saved there, in place of
  nothing but another proof.
- `verify-proof contract.proof contract.pdf`: checks the document against a
  proof from anyone, and the proof against our chain's headers. The document's hash
  does in its place, for whoever has only that. Without the
  document it says only that something with that hash was stamped, and tells the
  path up to the block's `aux`: each hash as it's worked out, the one beside it,
  and where they are, an empty branch as `empty`.

A proof is text, and can be pasted in a mail; what's around it, and a mail's
quote marks, are passed over:

```
---Begin stamp proof---
tabminer stamp 1
hash HASH               the document's plain BLAKE3 hash
block HEIGHT ID         the block that has it
leaf DEPTH INDEX        where it is in the block's aux tree
beside HASH             DEPTH of them: the hashes beside its path, from it up
---End stamp proof---
```

Every node keeps every header, so that's all that's ever needed to check it. The
time it proves is the block's, as its miner set it within the chain's rules.
This node keeps each stamp it made for good (`stamps/` in the data dir), but
nobody else does: lost with the data dir, it can't be had again, nor from the
wallet's 12 words. It's kept as the block is taken; if a reorg undoes the block, the
leaf goes in another, and the stamp is made again. It's final 1,008 blocks after.

**Many documents, one leaf [agreed].** A service can stamp for others: it makes a
tree of their hashes, by the rules of [the tree](#the-tree), and its miner
stamps the root (`stamp ROOT mine`). Each document's proof then has two paths: first its
`leaf` and `beside` lines in the service's tree, and then those of the root in the
block's (up to 4 trees). The service can refuse to stamp, but not lie about when.
The service itself, and how it's paid, are outside this node.

**Where they go, by convention [agreed]:**

| Position | For |
|---|---|
| (4, 0) | onion routing's consensus file |
| (4, 1) to (4, 14) | any other protocol's; each can be split at depth 5 and below |
| under (4, 15) | timestamps |

Only the node's commands, its miner and its default rule know of it: `publish`
refuses what overlaps (4, 15), and `follow` takes it only without files, so a file
is never on a stamp's path. It's no rule of the chain, and
`verify-proof` takes a proof from anywhere in the tree, as the proof says where its
leaf is. `aux` works with any position.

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

A change counts at once: the miner drops the block it's on, once any proof it has begun
is done, and starts another. The set is kept in the data dir, so a restart keeps it
**[agreed]**. The miner also keeps the leaves of every block it made, as long as it
keeps the block, so it can serve them: they differ from block to block as once leaves
come and go. A node keeps blocks back to the horizon (`state::MAX_REORG`, 1,008 blocks,
a week at 10-minute blocks), so that's how long.

The once leaves under a subtree are laid out anew for each block, at one depth
under it: as few levels as there's room for them, in the order they were given.
One sits at the subtree itself, two one level down, three or four two levels
down, and so on. A leaf's place in a block is shown with it (`aux`), for its
proof.

## Fetching and serving

### Serving

Any node answers for what it holds **[agreed]**: the leaves of blocks it mined,
and whatever it fetched, whole blocks or single subtrees. For anything else it
answers `NO_BLOCK`. That's no fault: the asker asks its next peer. A node never
fetches on another's behalf.

So leaves spread as nodes opt in. Node 1 mines a block with a leaf; node 2
fetches it from node 1; node 3 can then fetch it from either. Before node 2 has
it, node 3's request to node 2 gets `NO_BLOCK`.

If nobody fetched a block's leaves, only its miner holds them, and they're gone
with it. A timestamp's owner keeps their own proof, so that's fine there; a
protocol that needs its leaves to last has its users follow them.

### Fetching, from the top down

A subtree is fetched the way state units are (`src/state_unit.rs`): from the top
down, each answer checked against a hash the asker already has **[agreed]**.

- `GET_LEAVES` asks for the subtree at a position of a block.
- If the subtree holds at most 2,048 leaves, the answer is the leaves: 76 KB at
  the most.
- Otherwise it's the 16 hashes 4 levels down **[agreed]**, and the asker goes
  down into each one that isn't zero.
- Each answer must rebuild to the hash the asker expected: the header's `aux` at
  the top, then the hashes of the answer above. A node takes only answers to its
  own requests, and bans a peer whose answer doesn't rebuild, as for a block that
  fails its checks.

A node can fetch a single subtree alone: one under (4, 0) goes down from the root's
hashes and never sees the rest of the block. (A block with few leaves has them all in
its first answer.)

### Downloading, as blocks are

An answer, of leaves or of a file, is a **piece**: many packets, fetched by what
fetches blocks and the state (`src/fetch.rs`) and sent by what serves them
(`src/serve.rs`). So each has all that they have:

- **At the pace of each peer's way,** measured as pieces come, with lost packets
  asked for again alone. No fixed rate holds it back; `--serve-rate` still holds all
  that a node sends.
- **From any peers that have it.** Many pieces are asked for at once (16 of a block's
  leaves, 32 of a file), each of one peer. One that answers `NO_BLOCK` isn't asked for
  more of that block or file, until all are asked again.
- **A few at a time.** A file, or all of a block's leaves, is sent to 8 peers at once
  (`--serve-peers`), and the others that ask wait their turn **[agreed, 2026-12-31]**. So
  a few have it whole early and send it on, as with blocks; otherwise everyone would have
  it late, and together.
- **What the chain needs goes first.** A node asks for blocks, headers and the state
  before pieces. A node serving sends a peer what it asked for of those before its
  pieces. Peers that ask for different things don't wait for each other.

Each is given up on only when every peer connected has said it hasn't it, or nothing
came for 20 seconds, so many rounds in a row, 10 seconds apart (8 when the operator
asked, and for a block's leaves under the rules; 3 for files a rule names; 2 for stamps
looked back for). What a rule fetches is asked of a few peers, more each time, and is on
the side between: see [Followed by default](#followed-by-default).

In the simulator, over a way of 100 Mbit/s and a round trip of 100 ms with one
packet in a hundred lost, from one peer (`leaves_and_files_come_as_fast_as_blocks`):

| | Just after a block came | A connection nothing came over yet |
|---|---:|---:|
| A few stamps | 0.1 s | 0.1 s |
| The most stamps followers take of a block, 1 MiB | 0.5 s | 1.4 s |
| A file of 1 MB | 0.4 s | 1.5 s |
| A file of 20 MB | 2.1 s | 2.9 s |

### Files

A leaf's value may be the BLAKE3 hash of a file **[agreed]**. Whether it is
belongs to the protocol: timestamps never need their file on the network, a
consensus file does.

- **The hash is plain BLAKE3 of the file's bytes [agreed]**, not the chain's
  keyed hashing, so anyone can check it with `b3sum`.
- **Fetched by hash [agreed]:** `GET_FILE` goes down BLAKE3's own tree from
  the top, the same way as the leaves. Inner answers are chaining values, and
  the bottom answers are the file's bytes, 64 KiB at a time.
  Each is checked as it comes, so a bad piece is caught at once and its sender
  banned. The first answer shows the file's length, so a file over the limit is
  skipped before any of it is written.
- **Held and served** like leaves: a node serves the files it holds, and answers
  that it hasn't any other.

As built:

- **A part** is a node of BLAKE3's tree: its first 1 KiB chunk and how many. The
  answer for one of up to 64 chunks is its bytes. For a larger one it's the chaining
  values of the parts below it, at most 1,024: of 64 chunks each, or if there would be
  more, of 65,536, and so on. So a file of up to 64 MiB takes one answer of values, and
  then its bytes.
- **The first ask** is for the root, whatever it is (a count of 0). Its answer begins
  with the file's length and proves it: a file of up to 64 KiB is all there, and for a
  larger one, after the values come its last chunk and the values that lead to it.
  (A chunk's value depends on its place in the file.) If the length were only said, a
  peer could say a false one, and those that said the true one would seem to lie.
- **Held** in the data dir's `files/`: the file, named by its hash in hex,
  and `HASH.tree`, the chaining values of its whole, aligned parts of 64 chunks or
  more (0.1% beside the file), made again as the node starts if it isn't as it should
  be. So an answer is read, and little of it hashed.
  `files.dat` says why each is held (added, fetched, followed to a height, or
  ours: named by a leaf of our miner's): a file goes when nothing holds it. What a
  crash leaves half done is let go of as the node starts.
- **Fetched** in pieces, each checked as it comes and written
  in place (`HASH.part`), with the values it gave and made into the tree, so a
  file fetched whole needs no second pass. Once whole it's synced and renamed, by the
  [files thread](protocol.md#files-thread), and held from then.
- **`file add PATH`** copies the file into `files/`, hashing it and making its
  tree as it goes, on the prompt's thread, so the network thread never waits on
  it. `file get HASH [max=SIZE]` fetches one by its hash, at most 1 GiB unless
  it says. `file remove HASH` lets go of one held by either; `file` lists
  them.
- **Under a rule with `files`**, each leaf of a block under it, up to 32, is
  taken as a file's hash, once the block's leaves are fetched. One held already
  is held for the rule too (to the latest block's keep); the rest are fetched
  one at a time in what's left of the rule's budget for the block. Many leaves name no
  file: one of zeros isn't looked for, and a file no peer has is given up on after 3
  rounds, quietly, with others fetched in between.
- **Never fetched twice:** a file held isn't fetched again, whatever block
  names it. Nor is a subtree of leaves: what's held is found by its position
  and hash too, so a subtree a block has as another did (a standing leaf, say)
  is taken from what's held, not asked for. What's followed is let go of only
  once the rules' fetches have caught up with the tip, so what the new blocks
  have again is never let go of on the way.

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
the leaves (37 bytes each) and the hashes between them, and with `files`, the
files too. The hashes above the subtree aren't counted: how many there are depends on
what else the block has, and nobody's file is to be skipped for what others put there.
A file is fetched only if it fits what's left; it's skipped and
logged otherwise. The default is 1 MiB, the reference's file limit: room for a
consensus file, or about 28,000 leaves. It's a node setting, not a chain rule: a
protocol whose users agree on 2 MiB files has them follow with `max=2MiB`.

`keep` is how many blocks what the rule fetched is kept for (see
[Keeping](#keeping)).

Retrying is bounded **[agreed]**: a leaf or file nobody publishes is asked for
a set number of times, then given up on. Polling stays as the fallback for peers
that don't advertise and for blocks from before the rule was made.

As built:

- A node has the 16 defaults, and at most 4 rules of its operator's besides those at the
  defaults' positions **[agreed, 2026-12-31]**, at any depth. None of the operator's
  overlaps another; one takes the place of the defaults it overlaps. A `FOLLOWS` carries
  them all, so 20 at most. A rule at the position of one it has replaces it. Rules given
  with `--follow` hold for the run, over any kept one they overlap, and so long as they're
  given: `unfollow` of one of them is for the run.
- A block is queued for all the rules as it becomes the tip, unless the blocks of a
  longer chain are coming, and the 7 before it with it. When a rule is made, or the node
  starts or was off, those from before are looked at too, one by one down from there:
  the last 100, or as many as the rule keeps if that's fewer; anything from before is for
  `aux get`. Each block's subtree is fetched once (a fetch given up on can be
  had again, by a `HAVE_LEAVES`); at most 64 blocks wait, and 1,024 files, those that
  would be fetched last let go of. While half as many wait, no more are looked back for.
- Rule fetches go one block at a time, for all the rules at once, beside the operator's
  `aux get`. What's held already, by mining or another fetch, or as the same
  leaves of another block, isn't asked for again: it's held for the rule too.
- For stamps it looks back over all the blocks it keeps them of.
- Peers are told of what's held of a block when it's new, or once some of it was fetched:
  a node that starts again, with all of it held, looks at 100 blocks and says nothing.
- What's held of a block, mined, fetched or followed, is one file, `leaves/ID.leaves`
  (`src/aux_kept.rs`): its answers, found and served with one read each.
- A rule's fetch that finds leaves logs it; one that finds none says nothing.
  One stopped at `max` logs the leaves and bytes it took, and keeps them.

Examples:

- **Onion routing:** the file at (4, 0), which nodes follow by default. The node fetches
  each block's leaf, the consensus file it names, and advertises both. What the file says
  is for the onion layer to read.
- **Every block's stamps:** followed by default too, at most 1 MiB a block, each
  kept 1,008 blocks. `follow 4 15 keep=BLOCKS max=SIZE` changes that, and
  `unfollow 4 15` stops it; both are kept over a restart.
- **Two places at once:** `follow 3 3` takes all that's under (4, 6) and (4, 7), as one
  rule with one budget, in place of the two.

With no rule (`--no-default-follow`), a node fetches nothing and advertises nothing
**[agreed]**.

### Followed by default

**[agreed, 2026-12-31]**, and **[built]**. If each operator had to
choose what to follow, few would, and what's published wouldn't spread. So the network has
defaults, and an operator can opt out.

| Slot | What's fetched | At most, a block | Kept |
|---|---|---|---|
| (4, 0) to (4, 14) | the leaves there, and the files they name | 1 MiB each | 100 blocks after the last that names it |
| (4, 15) | the leaves (stamps), as now | 1 MiB | 1,008 blocks |

It's still no rule of the chain, and the node still gives no slot a meaning: it doesn't
read the files, and holds whatever miners name. Of a slot's 1 MiB, each file's leaf takes
37 bytes, and at most 32 files of it are fetched for a block.

**What it costs a node, at the worst:** every block with 15 MiB of new files.

| | |
|---|---|
| Disk | 1.6 GB: 15 MiB for each of 101 blocks |
| Fetched | 2.3 GB a day, 8 times what full blocks are; about as much sent, on average |
| A new node, as it joins | up to 1.6 GB, after the chain |

Only who mines a block can put anything there. With a hundredth of the network's work
that's 23 MB a day at each node. A file that's named again in each block is fetched once.

**Most slots will be empty,** and an empty one costs nothing. A block with few leaves has
them all in its first answer; one with many has the 16 slots' hashes there, and a slot
whose hash is zero isn't asked for. A miner's software may fill the slots it doesn't use
with leaves of zeros instead: a leaf of 32 zero bytes names no file, and none is looked
for. **[built]**

**Only a block's miner can put anything in (4, 0) to (4, 14) [agreed, 2026-12-31].** That's
what makes it dear to fill every node with junk.

**Opting out:**

- `unfollow 4 N` stops one slot, and `follow 4 N` takes it up again: both kept over a
  restart.
- `--no-default-follow` at startup (or in the config file) stops all 16. The node then
  follows only the operator's own rules, and serves only what it mined, added or asked
  for. `--follow` adds some back **[agreed]**:

      --no-default-follow
      --follow 4:0
      --follow 4:15
      --follow 3:3:files:keep=100

  A slot with nothing after it, `4:0`, is that slot's default. With anything after it, it's
  as it says: `4:0:keep=0` is its leaves alone, kept for good. What was followed at the
  prompt is followed still.
- An operator's rule takes the place of the defaults it overlaps: `follow 4 0 max=4MiB`;
  two slots as one, `follow 3 3`; or half of one, `follow 5 0`, and then the other half
  isn't followed. That's said, and when such a rule goes, what it took the place of is
  followed again.
- `follow` lists the operator's rules, then the defaults, then those that were stopped.
- **`file refuse HASH`** lets go of a file at once, and never fetches or serves it again.
  Operators hold what strangers publish, so they need a way to say no to one file without
  giving up the slot. `file refused` lists them, and `file allow HASH` takes it back:
  then it's fetched if one of the last 100 blocks names it.

  It's refused whatever it was held for, and by whatever way it would come: a rule,
  `file get`, `file add` or `publish`. Only one that a leaf of ours names can't be, till
  `unpublish` takes that out. Peers aren't kept waiting for it: what the node says it has
  of a block (`HAVE_LEAVES`) is that none of its files is still to come, and asked for
  this one, it says it hasn't it. The list is kept over a restart
  (`refused_files.dat`), and is of any length.

**Two things had to change first [built].** They were bearable with one or two rules, but
not with 16:

1. **A block is asked for once, for all the slots.** Each rule went down from the block's
   root by itself, one after another. If a miner named leaves that nobody was given, each
   was asked for 8 times, 10 seconds apart: over a minute for each of 16, with everything
   else waiting. Now one fetch is for all of them. The root's answer has all 16 slots'
   hashes, so one ask shows which have anything, and which have what's held already. Each
   slot is done as soon as what's of it is here, or its own limit is reached.
2. **Nothing waits for what's missing.** Files are fetched one at a time, and one that
   nobody had took 20 seconds or more to give up on. A block may name 32 in each slot, so
   a miner could name 480 that don't exist, and hold up every real file for hours. Now
   what no peer has goes to the side, and the next is begun at once. A peer that's
   silent, asked, counts as one that hasn't it.

**The order things are fetched in,** leaves and files alike: what wasn't asked for yet
first, then the newest block's, and in a block the first file of each slot before any
slot's second. What's on the side is asked for again after 10 seconds: leaves 8 times in
all, files 3 times. While no peer is there to ask, that doesn't count. What came of a
block's leaves before they were given up is kept, and gone on from.

**Each slot's limit is its own.** (A file fetched for one slot was taken off what the
others could fetch for the block.) If a file begins to come and then doesn't, what came
counts too. So a miner can't have every node fetch the same megabyte over and over.

**How a file spreads [built].** A node told its peers when a block's leaves were here, but
not when the files were. Those further away found them only by asking again, 10 seconds
later, and gave up after 3 times. So `HAVE_LEAVES` says whether the files are here too,
and is sent again once they are:

- **It says that none is still to come,** not that each is here: a file that no peer had
  holds back no others. If one comes after all, it's said again.
- **For each slot by itself,** so that a slot with much in it holds back no other. Slots
  that are done together are told of in one message: most often all of them, as most are
  empty.
- **Who says it has them is asked first,** at most 8 of them (`--fetch-peers`), and at
  once, in place of a peer that was asked and gave nothing yet.
- **But anyone can say so, and give nothing [built 2027-01-02].** So how a peer stands
  counts first, for a block's leaves and for files alike:
  - One that gave its share of anything that held, a block or a file, comes before one that
    never gave anything. It has one of the 8 places however many said so before it.
  - One that was waited for in vain is asked only once nobody else is left, whatever it
    says it has, till it gives a piece. Another that says so gets its place.
  - If another has what a peer was asked for, and nothing at all comes from that peer for
    half a second, it's asked of the other, and so is all else it was asked for. If nobody
    else says so, it's waited for as long as its round trip takes, and for 10 s at the most.

  So each such peer costs half a second, once. It was 2 s for each thing it was asked for,
  one after another, and then the same again: with [hostile
  hosts](load-test.md#what-it-found) beside the others, files took up to 50 s to be passed
  on.
- **Who only has the leaves will say when it has the files,** so they aren't asked for
  before, or for 10 seconds at most. If nobody said anything of the block, as for one from
  before we connected, 8 peers are asked at once: first those that follow the slot. Each
  time it's asked for again, it's of 8 more.
- **Given up after 3 times,** a file is still asked for if a peer says it has it, for as
  long as it would be kept. Then only those that say so are asked. That's no more than
  what the slot's limit leaves, as before.

A miner says it has a block's leaves and files as soon as it has made the block, so that
often comes before the block itself. It's remembered, the last 64 things each peer said:
or some other peer would be asked first, and if that's silent, waited for.

**What comes first stays as it is:** blocks, headers and the state before any of this, for
who asks and for who serves. A node that starts, or was off, looks back over the last 100
blocks for files, the newest first, once there's nothing newer to fetch. What it has is
let go of only after that, as one of those blocks may name it again. Most of them are held
when it starts again, so that's only reading: 8 blocks at a time, as the network thread
does it.

**A full disk** stops the fetching of files under the rules for 10 minutes, with a line in
the log, and nothing else. Old ones are let go of meanwhile. The file that couldn't be
written, and the others, are then asked for again.

**In the messages,** `FOLLOWS` has room for 20 (the 16 and 4 of the
operator's), and `HAVE_LEAVES` says whether the files are here. With nearly every node
following these, a node seldom has to look for followers.

**`publish`** says so when what we publish in a slot is more than 1 MiB a block, or when
it's published above the slots, as at (3, 3): nodes that follow by default won't take it.
It publishes it all the same, as followers can agree on more (`max=`), or on another place.

**Order of work,** each step with its tests:

1. **[built]** One fetch a block for all rules, what's missing on the side, and no file
   looked for under a leaf of zeros. *Tested with a miner that keeps its leaves to
   itself, and one that names 480 files that don't exist: a real file in the next block
   isn't held up. And with a block that names one file, its other slots empty or zeros:
   only that one is asked for.*
2. **[built]** `HAVE_LEAVES` with the files, asking those that have them, and remembering
   who said so before the block was here. And all of a block's leaves sent to 8 peers at a
   time, as a file is, with `--serve-peers` to set that. *Tested over a line of nodes, each
   connected only to the next: a file reaches the last without a timer, each asking for it
   only once the one before has it; also beside one that nobody has, and once that's had
   after all.*
3. **[built]** The defaults, `unfollow`, `--no-default-follow`, looking back, a full disk,
   and what `publish` and `follow` say. *Tested over a line of nodes where nobody typed
   anything: a file in any slot reaches the last, a block with one file costs one ask for
   its leaves, and one with none nothing; a node told to follow nothing is told nothing.
   And with a node that was off for 134 blocks: it has the files of the last 100, the newest
   first, and none from before; started again, it asks for nothing.*
4. **[built]** `file refuse`, `file refused` and `file allow`. *Tested in the middle of a
   line of three: the file's gone from its disk at once, and isn't served or asked for when
   the next block names it, nor after a restart, while the others beside it go through. And
   refused as it's waited for, as it comes and as it's put in its place: nothing's left of
   it on the disk.*
5. **[done]** **Measured:** 15 MiB of new files in each block beside full blocks and 30
   payments a second, with the [load test](load-test.md#what-it-found). *Requests are
   answered as fast as without, and blocks applied as fast. All 15 files are passed on
   within 1.4 s of a peer having them, which is mostly the block being fetched and applied.
   It showed one fault, now mended: with so much to send at once, some payments asked for
   waited 0.1 s, and once 0.24 s. And the same with a full slot of stamps too, 28,326 in
   each block: they're here 0.2 s after the block is applied. That showed another, mended
   too: a slot was charged for hashes that other slots' leaves were the cause of, so files
   that just fitted were skipped. CI does this on every push.*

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

A node that follows uses this to find others that do **[agreed]**, as a node only
fetches from its peers: while fewer than 2 of them follow a subtree it does, it asks one
of them for followers, another each 5 seconds, then all again a minute later, then two,
and so on up to an hour. It tries 2 of the addresses in each answer it asked for, others
each time. They're dialed as any address is (`Peers::suggest`): only within the room for
outbound connections, and never two in one /16 network, so a peer that lies about who
follows gains no more than by lying in `PEERS`. A node that follows nothing never asks.
It answers each peer at most once a second, with its other connected peers' addresses,
as it reaches them; addresses on its own network only to an asker on it, as for `PEERS`.
The request is padded to the largest packet, so the answer is never larger. Each peer's
follows sit in fixed slots in the peer table, 20 a peer **[agreed]**, so nothing is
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
- **Files we publish:** while they're published, then for 1,008 blocks after
  another takes their place or they're unpublished **[agreed]**. So a file
  published anew each day doesn't pile up, and followers have time to fetch
  each. `file add` as well keeps one for good.
- **Stamps:** each stamp's file for good, a few hundred bytes. Its leaf is let go
  of 1,008 blocks after its block.
- **Unfollowing** stops fetching; what was fetched expires on the rule's keep.

The default keep is forever for leaves alone, 37 bytes a leaf; with `files`, a
keep must be given **[agreed]**.

An answer may be held for several reasons at once (mined, fetched, followed):
it goes when none holds it any more, so `aux drop` lets go only of what no rule
or block of ours still needs.

`aux list` shows everything held, what each takes and when it goes.

### In memory

**[built, 2027-01-01]** Nothing is allocated as blocks' leaves and files are fetched, held,
served and let go of. All the room it takes is made as the node starts, about 4 MB:

- **What's held:** an index of 4,096 blocks and 32,768 answers, and of 4,096 files. The
  rules followed by default need about 1,000 blocks of 18 answers and some 1,600 files.
- **One fetch of leaves and one of a file,** the rules': each uses the room of the last. That
  of leaves has room for 1,024 answers and 1.25 MiB, more than a default rule takes of a
  block.

More than that is held as well, as by rules that keep for good: the index then grows, twice
as large each time, and a fetch that needs more room gives it back once it's over. Memory is
also taken, and given back, for what the operator does: a command at the prompt, `aux get`
and `file get`, and leaves, stamps and files of their own.

A tree can be made of very many small answers: 512 bytes of hashes and a leaf under each,
over and over, would be some 15,000 answers in 1 MiB, each with its place in the index. So
an answer that's only leaves counts for at least 1 KiB of a rule's budget, and a block has no
more than about 1,000 of them under a rule of 1 MiB.

## Commands

At the prompt **[agreed]**:

| Command | Does |
|---|---|
| `publish DEPTH INDEX PATH` | share a file: our blocks name it there |
| `publish` | what's published, and how many of our last 100 blocks named each |
| `unpublish DEPTH INDEX` | stop |
| `follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]` | fetch the files named there whenever they change (keep 100, max 1 MiB a block): 4 0 to 4 14 are followed by default, as are stamps, 4 15 |
| `follow` / `unfollow DEPTH INDEX` | what's followed / stop |
| `show DEPTH INDEX` | what the last 100 blocks name there, and where each file is |
| `stamp FILE` / `stamp HASH` | put a document's hash in a block, with a payment |
| `stamp FILE mine` | in the next block of ours, free |
| `stamp` | what's being stamped |
| `verify FILE [> PROOF]` | whether a document's stamped, and its proof: shown, or saved |
| `verify-proof PROOF [FILE]` | check a proof, and that it's of the document (paths with spaces in quotes) |

And for developers, the parts these are made of:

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
| `file add PATH` | hold and serve a file |
| `file get HASH` | fetch a file by its hash, once |
| `file remove HASH` | let go of a file held by `file add` or `file get` |
| `file refuse HASH` / `file allow HASH` | let go of a file whatever it's held for, and never hold, fetch or serve it again; or take that back |
| `file refused` | the files refused |

`VALUE` is 64 hex digits: `publish` and `stamp` are what take files. Positions
that aren't prefix-free are refused.

Follow rules can also be given at startup, repeatably:
`--follow 4:0:files:max=2MiB:keep=1008` **[agreed]**; and the defaults left out, with
`--no-default-follow`. Rules and leaves set at the prompt are kept in the data dir.

## Messages

Sizes are after the 22-byte packet header. The four that fetch are laid out as those
for blocks and the state are (see [the protocol](protocol.md)); the rest are single
packets.

| Message | Carries |
|---|---|
| `GET_LEAVES` | as `GET_BLOCK`: block id (32), and in place of the height, depth (1), index (4) |
| `LEAVES` | a part of the answer, as `STATE` is of a unit: up to 2,048 leaves (depth 1, index 4, value 32 each), or 16 hashes (512) and up to 8 leaves above them |
| `FOLLOWS` | the sender's rules: up to 5, each depth, index and whether files |
| `GET_FOLLOWERS` | depth, index |
| `FOLLOWERS` | depth, index, then up to about 200 addresses (6 bytes each) |
| `HAVE_LEAVES` | block id, depth, index, and whether none of the files they name is still to come (1) |
| `GET_FILE` | as `GET_BLOCK`: file hash (32), and in place of the height, the part of its tree: first chunk (8), count (8; 0 for the root) |
| `FILE` | a part of the answer: chaining values, or up to 64 KiB of the file; for the root, after its length (8), and with what proves it |

A `HAVE_LEAVES` for a subtree we don't follow is dropped. One for a block we don't know
is remembered, as the block may be on its way.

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
