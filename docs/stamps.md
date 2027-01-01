# Stamps sent with transactions: design

Status: **agreed**, 2026-12-27, and built, as [below](#as-built).

A miner can put a document's stamp in its own block
([Aux leaves](aux-leaves.md#what-its-for)). This lets any node have one made: the
stamp goes along with a transaction, and the miner that takes the transaction puts
the stamp in its block. That's what `stamp` does on every node, one that mines too
**[agreed, 2026-12-29]**. A block of one's own is asked for (`stamp FILE mine`).

It changes no rule of the chain **[agreed]**: not the block, the proof, the
genesis or a transaction's id. A miner may leave a stamp out. What changes is
what nodes pass to each other, so all nodes are upgraded together, and the chain
goes on.

## In use

```
> stamp contract.pdf
Stamp 'contract.pdf' with a payment to yourself, fee: 0.00001592? [y/N] y
Sent, as row 12: ID
The stamp is made once a block has it: 'stamp' says how far it is

> stamp
HASH in block 2214

> verify contract.pdf > contract.proof
```

| Command | Does |
|---|---|
| `stamp FILE [FEE]` | with a transaction (an input, the change, and the stamp), once you agree to the fee: the default, as `send`'s, or the one given. Any miner's block may have it, our own too **[agreed]** |
| `stamp FILE mine` | in the next block this node mines, free, and in nobody else's. A node that doesn't mine says so, and does nothing |
| `stamp` | what's waiting, and for what |
| `verify`, `verify-proof` | as now: the proof's format doesn't change |

A path that ends in `mine` or a number goes in quotes, unless there's such a file.

**One way at a time.** Sent, a stamp that waited for a block of ours waits no more:
two blocks would have it, and the later's proof would take the place of the
earlier's, which is the better. For the same reason, one that's been sent isn't
put in a block of ours too: our own miner takes its transaction as any does.

**The fee** is the usual one, by the byte. The smallest payment is 6,344 bytes,
and a stamp adds 48: 159,800 units at the floor, of which the stamp is 1,200.
Nearly all of it is for the signature, so a payment you're making anyway carries
a stamp for almost nothing. `send` could take one too, later.

## What's sent

The stamp is a field of an ordinary transaction **[agreed]**: relayed, held in the
pool and let go of by its fee, like any other. So the fee floor and the pool's
size limit stamps on their way to a miner, with no rule of their own.

A transaction is passed on as its bytes, as now, and then, if it has a stamp:

| Size | Field |
|---:|---|
| 32 | the stamp: what goes in the block |
| 16 | the salt: what ties it to the signature |

- A transaction's own bytes say how long it is, so what's after them is a stamp
  if it's exactly 48 bytes, and otherwise unreadable.
- `HAVE`'s length, `--max-tx` and the fee a byte all count the 48. No message is
  new. The pool and its shelf keep the stamp with the transaction, so one undone
  with its block comes back with its stamp.
- **One stamp a transaction.** For many documents, stamp the root of their tree
  ([Many documents, one leaf](aux-leaves.md#what-its-for)).

### Tied to the signature

Without this, any node on the way could swap the stamp for its own, and have it
stamped on somebody else's fee. Signing the stamp apart would cost another 6,208
bytes, and putting it in what's signed would change the proof.

But a signature begins with 16 bytes that its signer chooses, the randomizer.
The rest of the signature is made over them, so nobody else can change them, and
the proof takes whatever they are. So the first signer makes them from the stamp:

    salt       = H(secret PRF key, stamp, context, message), 16 bytes
    randomizer = H(Stamped, stamp, salt), 16 bytes

Any node checks the second line, one hash, before it takes the transaction. A
stamp that doesn't match bans its sender: no honest node passes one on. To swap a
stamp, one would have to find another with the same 16 bytes: 2^128 tries.

The salt keeps the randomizer unguessable before it's signed, which the
signature's security needs. **This is a change to how we sign, so it needs its
own tests,** the second implementation (`src/sphincs_check.rs`) among them.

A node can still pass the transaction on *without* its stamp. It gains nothing by
it, and the sender tells all of its peers, so the stamp mostly gets there anyway.
If it doesn't, the owner is told ([When it isn't stamped](#when-it-isnt-stamped)).

### What it shows

The stamp is the document's plain BLAKE3 hash, as on the miner's own route.
Nobody can tell from it what the document is. Somebody who has the same document
already can hash it, and so see that this address stamped it. Whoever minds that
can stamp a hash of their own making (`stamp HASH`), such as the root of a tree
with a random leaf beside the document's.

## The miner

- A block has the stamps of the transactions it takes, along with the miner's own
  leaves, laid out under (4, 15) as now. The same value twice goes in once.
- So a block has no more of these stamps than transactions, and a transaction is
  chosen for its fee alone, stamp or not.
- The leaves now differ from block to block. The miner's thread hands each block in
  with its own, in room made at the start, so what a mined block has is always known.
- Any other miner's software has to do the same for stamps to go in. Nothing makes
  it; it costs it two hashes a stamp and keeps its fee-payers happy.

## Getting the proof back

The owner needs the hashes beside the stamp's path, from a block that somebody
else mined. Only that miner has them at first, and it's rarely the owner's peer.
So nodes have to pass them on.

**Every node follows (4, 15) unless told not to,** at most 1 MiB a block, and keeps
what it fetches 1,008 blocks, a week, on disk **[agreed]**. Both can be set, as for
any rule: `follow 4 15 max=SIZE keep=BLOCKS`, or `--follow` at startup. It uses what's built: the miner tells its peers it has a
block's leaves (`HAVE_LEAVES`), they fetch them and tell theirs. `unfollow 4 15`
turns it off, and so does `--no-default-follow`, unless `--follow 4:15` is given with it.
It's one of the 16 places [followed by default](aux-leaves.md#followed-by-default), and the
only one of them where no file is fetched: a stamp is 32 bytes that nobody reads.

Then each node looks for its own waiting stamps in every block's leaves as they
come, and writes the proof when it finds one. It needn't know which transaction
or miner put it there. A node that was off looks back over the blocks it missed,
up to the 1,008 others keep, unless they set it lower. So **the owner's node has to be on, and synced, at
some time in the week after**. Later than that, the stamp is in the chain but its
proof can't be had, unless somebody kept the leaves longer.

If the block is undone, the stamp waits again, as the transaction does. It's kept
until its block is 1,008 deep.

### What it costs the network

The most there can be is a block of nothing but the smallest payments, each with
a stamp: 62 bytes of the block each, so 25,400 of them.

| | Each stamp | The fullest block |
|---|---:|---:|
| The transactions, passed on | 6,392 bytes | about 160 MB |
| The leaves, passed on and kept | about 40 bytes | about 1 MB, near the limit of 1 MiB |

So the leaves add under 1% to what the transactions cost already, and come to
about 1 GiB for a week of the fullest blocks. A block without
leaves costs nothing: its `aux` is zero. A miner that fills (4, 15) with junk is
held to this rule's `max`, 1 MiB a block, and to a week: at most about 1 GiB in all.

**The limit is in bytes, not depth.** A leaf is at most 32 deep already, and what
fills a disk is how many there are. At 37 bytes each, 1 MiB is about 28,000 stamps.
A node stops there, and keeps what it has; the proof of a stamp past it may not be
had. This node's own miner never comes near it: its jobs take at most 1,024
transactions.

**What a miner puts in is up to it [agreed].** The chain's rules don't look. This
node puts the stamps of its block's transactions under (4, 15), with any its
operator adds by `stamp FILE mine`. Pools and large miners can have tools of their own to
take stamps in other ways. (One leaf can stand for any number of documents: see
[Many documents, one leaf](aux-leaves.md#what-its-for).)

**How it's kept and fetched** ([aux leaves](aux-leaves.md#downloading-as-blocks-are)):

- **Keeping.** A block's stamps are one file: 1.05 MB for the fullest, of 16 answers.
  A week of those opens in a fraction of a second.
- **Fetching.** As a block is, at each peer's own pace, from any peers that have them:
  about half a second for the fullest, at 100 ms with one packet in a hundred lost, and
  one round trip for a few.

Both have a test at that size (`slow_a_week_of_the_fullest_blocks_is_held`,
`leaves_and_files_come_as_fast_as_blocks`).

## When it isn't stamped

| What happened | What the owner sees |
|---|---|
| No block has the transaction yet | "waiting for a block to take its payment". `bump` keeps the stamp |
| A block has it, but not the stamp | "block 2214 took its payment, but not the stamp, or it had more than nodes keep: 'stamp' it again" (another fee) |
| A block has it, but no peer has its leaves yet | "in block 2214, waiting for a peer to send that block's stamps": asked for at each new block until the week is up |
| The pool dropped it | "its payment was dropped before a block took it: 'stamp' it again" |
| `cancel` | the stamp is cancelled too |

## What it doesn't do

- **Make sure of a stamp.** The fee is a tip for it, not a contract.
- **Survive a lost data dir.** The proof isn't in the 12 words. Saving it
  (`verify FILE > PROOF`) is up to the owner, and `verify` says so.
- **Hide that you stamped something:** nodes see that a transaction has a stamp.
  The chain doesn't show which.

## As built

- **Signing** with a stamp, and checking it: `src/sphincs.rs`, `src/transaction.rs`,
  and the second implementation in `src/sphincs_check.rs`.
- **The 48 bytes** through the pool, its shelf, the relay and the wallet.
- **The miner:** the stamps of a block's transactions in it (`Laid::with_stamps`), at
  most 1,024, as ours takes no more transactions than that.
- **What's waiting** is the wallet's own history: a stamp's row says its hash and
  which block took its payment, so nothing else is kept. A reorg puts the row back
  to waiting, and the stamp with it.
- **A node with no wallet** can't send a stamp, nor one that was told not to follow
  (4, 15): the proof wouldn't get to it.
