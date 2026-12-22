# The proof: design

Status: draft for discussion, 2026-12-22. Nothing here is built.

This covers what a block's proof says, how it's made, and in what order to build
it. What a transaction is and which rules it follows is in
[Transactions](transactions.md).

**We follow the reference** (the earlier implementation), whose proof works from end
to end, and change what SPHINCS+ and our transactions need. Its times and sizes
below are from its own records, on 12 threads. They haven't been measured again.

**[agreed]** marks what is settled, **[proposed]** what still needs a decision, and
**[measure]** an estimate to be replaced by a measurement.

## What this software is for

**[agreed]**

- **It's a reference implementation.** Its prover is for small blocks, which is what
  the network has when it starts. It should be simple, and use as little memory as
  it can for them.
- **The rules allow far larger blocks,** up to 2 MB. This software checks them like
  any other, but isn't meant to prove them. That's for mining pools, with other
  software and more hardware: a separate project.
- **Checking costs the same for every block,** whatever is in it.

So there are two kinds of decisions here. **Circuits and the proof's format are
rules of the network:** every node has them built in, and pools have to use the same
ones. They can't easily change after launch. **How the prover computes a proof isn't
a rule.** It can be made faster at any time, by us or by a pool.

## What a proof says

The proof in block N says, of the whole chain up to it **[agreed]**:

- Every signature was valid.
- Every input existed, was unspent, and was made in an earlier block.
- Every block balanced exactly, with the new coins of its height.
- Each block took the state from the hash the header before it gave to the hash its
  own header gives.
- Every header up to N-1 names the one before it, and **its proof of work was done.**

It does so by checking the proof in block N-1, which checked the one before, and so
on. So a new node checks one proof and takes the state. It replays nothing.

Signatures aren't in blocks. At 6,208 bytes each they'd fill a block with about
320 payments. The proof stands for them, which is what makes the design possible.

### What a node still checks itself

As in the reference **[agreed]**:

| | |
|---|---|
| The newest header's work | No proof shows it yet: the next block's will |
| Each header's target and time, and the total work | From the headers, which every node keeps. Two hashes a header |
| That a new block's lists give the state its header names | By applying them |

### Each header's work is checked once **[agreed]**

The proof shows the work of every header but the newest. So a node doesn't do that
work again:

| Header | Its work is checked by |
|---|---|
| Older than the proof a node syncs from | the proof |
| Newer than that, and each new one as it arrives | the node, once |

Targets, times and the total work are still checked from the headers themselves, at
two hashes a header.

Sync goes in this order:

1. Take the headers, and check their links, times and targets by the results they
   claim. That's cheap.
2. Take the proof of a block some way below the best header, and check it against
   that header. Now the work of every header before it is known to be done.
3. Do the work only of the headers after it.

Someone can invent a chain of headers cheaply, but no proof for it. So a node
believes nothing until step 2 succeeds, and drops whoever sent a false chain. The
details belong to the design of sync.

The reference proves the work, but its sync still does the work of every header:
32 s a year of headers on 12 threads, and growing. Leaving the work out of the proof
would have had the same cost, for every new node, forever.

## Mining and proving side by side

**[agreed]**, as in the reference:

1. The miner chooses the transactions, and applies them to the state. That takes
   milliseconds, and gives everything the header needs: the state's hash, and what
   the proof is going to state.
2. **It searches for a nonce, and at the same time makes the proof,** in threads of
   the same process.
3. When there's a nonce, it waits for the proof if that isn't finished, checks both,
   and sends the block.

**No part of the proof needs the block's own nonce,** which is why nothing has to
wait. That nonce's work is shown by the next block's proof. If another miner's block
arrives first, both the search and the proof stop, and it starts again from there.

## How a block's proof is made

Two proofs, one after the other **[agreed]**:

```text
 block N's transactions,           proof in
 work of header N-1                block N-1
           |                          |
     the block's own proof            |
              \                      /
               \                    /
          the step: checks both of them
                       |
              the proof in block N
```

- **The block's own proof** (a leaf, in the reference) has all the rules for one
  block. It states two hashes: how far the chain had come before, and after.
- **The step** checks that proof and the one in block N-1, and that the one begins
  where the other ends. It always has the same size and shape, so a step can check a
  step, for ever.

"How far the chain has come" is the height, the next free position, the state's hash
and the ID of the header before.

**A block too large for one proof is cut into parts,** at any point, even within a
transaction. Each part is proven, and taken in by a step of its own.

### Tables

A proof has several tables. Each row of a table follows the same rules, and tables
pass values to each other. These come from the reference:

| Table | Rows | |
|---|---|---|
| Hashing | One a BLAKE3 compression | All hashing is done here, for the others |
| Items | One each | A transaction's start, a signer, an input, an output |
| State | One a level of the tree | Takes an output away, or adds one: 41 levels |
| Work | 65,536 steps, and the 16 MB cache | The memory-hard work of header N-1 |
| Block | One | Begins and ends the block, and holds the rest together |

And what's different for us **[proposed]**:

- **Signatures.** A SPHINCS+ table takes the place of the XMSS ones. It walks
  through a signature's 549 hashes, on average, and asks the hashing table for
  each.
- **A signature is per signer, not per input,** as we agreed. The table says "this
  key signed this transaction", once, and all the signer's inputs rely on it.
- **An output's owner is the key itself,** so an input needs no hash to show that.
- **"Made in an earlier block"** is a comparison: the input's position is below the
  first new position of this block. The reference keeps a height in each output for
  this, and ours have none.
- **No names or policies.** That leaves out eight of the reference's tables in its
  parts.
- **The state's tree stays as it is [agreed].** It's what the store has. It's also
  what the reference proves, but for what is hashed at the bottom.

### Will SPHINCS+ fit?

Counted by hand, yes, in the size the reference already uses. Its proof for up to 15
inputs has room for 65,536 compressions, and needs about 14,000 of them:

| 15 inputs with a key each, 32 outputs | Reference | Ours |
|---|---|---|
| Signatures | about 9,000 | about 8,200 |
| The rest | about 5,000 | about 4,500 |
| Room | 65,536 | 65,536 |

That's with the smaller signatures [below](#smaller-sphincs-signatures-agreed). With
NIST's standard ones it would be about 36,400, which still fits. Since a proof costs
what its size costs, however full, a smaller size would do for this many, and save
memory. **[measure]**

### Time and memory

| | Reference | Ours |
|---|---|---|
| Block without payments | 23 s | about the same at first |
| Block with 2 inputs | 32 s | about the same at first |
| Most memory while proving | 4.9 GB, and 1 GB for the miner's table | **less** |
| Checking a block's proof | 9 to 20 ms | the same |
| The proof, as sent | 406 to 419 KB | the same |

**Memory comes first.** Nearly all of it is the encoded data, four times the size of
the data itself, and its hash tree. What we can do **[measure]**:

- **Take the memory once,** and use the same for the block's proof and then for the
  step. As everywhere here, nothing is allocated after that.
- **Encode the block's own proof to twice its size, not four times.** That makes the
  proof longer, but it never leaves the miner. The step has more to check, and was
  about half full.
- **More sizes for small blocks,** say for 3 inputs.
- **Make the step smaller.** It decides the peak in the end, so this matters most.

**Then speed, without changing the rules.** New provers for this kind of proof do
BLAKE3 much faster: [Flock](https://arxiv.org/html/2607.27491v1) reports 661,000
compressions a second on an Apple M4 Max. The reference does about 5,000 on a
slower computer. Some of its methods change what a proof contains, so we should know
before launch whether we want them. They'd help pools most.

**A node that doesn't mine** takes none of this memory. It needs a few MB to check a
proof.

## The proof system

As in the reference **[agreed]**:

| | |
|---|---|
| Field | GF(2^128), `x^128 + x^7 + x^2 + x + 1`. What's proven are bits, 128 to an element |
| Commitment | Reed-Solomon code (additive, of Lin, Chung and Han), in Merkle trees of BLAKE3 |
| Opening | Folding, as in BaseFold and FRI-Binius |
| Challenges | From a running BLAKE3 hash of all that was sent (Fiat-Shamir) |
| Rules of a row | `a AND b = c` on 32-bit words, and products in the field. XORs and rotations are free |
| Security | 124 bits, proven, without conjectures. It assumes that BLAKE3 acts as a random function |
| Zero knowledge | None. Transactions are public anyway |

**`unsafe`:** fast field products need special processor instructions, and calling
them needs a few lines of it, in one module. A plain version is always there, to
test against and for processors without them. **[proposed]**

**Two steps of the opening are the reference's own.** Its author knew of no paper
with them in this form. Each has a short proof, which we go through again when we
bring those steps over.

### Setup

Each circuit has a name, the hash of its fixed part. The list of names a chain's
proof may use is built into every node **[agreed]**. There's no secret in it. A tool
makes it from the circuits, and a test checks it.

### Proving a large block in parallel **[agreed]**

A pool must be able to prove a large block on many machines at once. That depends on
which circuits the list allows, so it's a rule of the network, not of a prover.

The reference's list doesn't allow it. Its seven names were checked against its
circuits: they include a step for each size of part, but neither of these:

- **A wrap for parts,** which turns any part into a proof of the standard shape by
  itself.
- **A join,** which makes one proof of two that follow each other.

So a block's parts can be proven at the same time, but are then taken in one after
another, each step needing the proof the step before made. A full block of payments
is hundreds of parts. That limit holds however many machines a pool has. The
reference's design had the tree, and its code for both circuits works and is tested.
They were left off the list when blocks were first split into parts, and the note
saying so was easy to read as a detail of its prover.

**Here both are on the list from the start.** Then all parts are proven at once,
joined in a tree, and one step adds the block to the chain: for 900 parts, ten rounds
of joining. This miner never needs them, and checking a block costs the same.

A pool may also want larger parts, and to prove signatures as transactions arrive,
before it knows the block. Both would be more names on the list. That's best
decided together with whoever writes the pool's software, before launch.

## Smaller SPHINCS+ signatures **[agreed]**

Our SPHINCS+ already isn't NIST's: it hashes with BLAKE3. So nothing more is lost by
choosing parameters for our use. Two changes, both before launch, since they change
which public key a secret key gives:

- **A limit of 2^30 signatures a key,** one a second for 34 years. NIST's allow 2^64.
  Fewer allowed signatures make for smaller trees.
- **Labels that fit BLAKE3.** Before each of its hashes, SPHINCS+ puts a 16-byte
  seed and a 32-byte label saying where the hash belongs. Shortened to 32 bytes
  together, they become BLAKE3's key, and joining two tree nodes takes one
  compression, not two.

| | Signature | Compressions to check | Signing | Checking | Making a key |
|---|---|---|---|---|---|
| NIST's 128s | 7,856 bytes | about 2,424 | 0.25 s | 0.30 ms | 34 ms |
| **Ours** | 6,208 bytes | about 549 | 0.25 s | 0.06 ms | 66 ms |

Times are measured on this laptop, one core. A signature is 4.4 times cheaper to
prove, and 5 times quicker to check outside a proof. The public key stays 32 bytes,
and transactions don't change beyond the signature's length.

**The parameters:** 3 layers of trees 11 high (33 in all), 10 FORS trees of height
14, and chains of 3 steps (`w` = 4).

**Security.** Of SPHINCS+'s parts, only FORS gets weaker as a key signs more. The
others never sign two different values at one place, so they keep the hash's 128
bits however often a key signs. The SPHINCS+ submission gives the chance of a FORS
forgery after `q` signatures, which NIST's own sets go by too. Worked out with it
(our script also gives NIST's published 133 bits for its 128s):

| Signatures by one key | 2^30 | 2^32 | 2^34 | 2^36 |
|---|---|---|---|---|
| Bits of security | 128 | 128 | 118 | 105 |

So a key stays at full strength to four times the limit, and weakens slowly after.
**The wallet counts signatures for each address,** and moves to a new one well
before the limit. The count needn't be exact: losing it on a restore isn't
dangerous. A service that signs 100 times a second reaches the limit in about four
months, so this matters.

**Testing.** The code stays shared with NIST's parameters and hash, which are
tested against NIST's vectors. Ours are tested against a separate implementation.
What each hash takes in is in [the protocol](protocol.md#signatures).

## How we'll know it's right

- **Rules as plain code first.** For transactions they exist. Each table is tested to
  accept and refuse the same as that code.
- **A cheating prover in the tests.** Each rule has a test that breaks it and is
  caught. Taking any rule out has to make a test fail.
- **New blocks are checked twice.** A node that has the state sees for itself that a
  block's inputs exist and that it balances. So for those, only signatures and old
  history rest on the proof alone.
- **Large blocks are tested for parallel proving.** A test proves a block in several
  parts, joins them in a tree, and has a normal node accept it, at small sizes so
  that it's quick. Another counts the proofs that must be made one after another
  for a full 2 MB block, and fails if that grows with the number of parts rather
  than with the rounds of joining.
- **Slow tests,** with full-size proofs, get a CI job of their own.

## Order of work

**Bring the reference's pieces over one at a time [agreed],** and look at each
before taking it: what it does, whether it's the best way, and what it measures.
It works, and its last audit found nothing wrong with the proof system. Each piece is
adapted to this project's rules: memory taken once, no heap use after that, our
error type, our tests.

1. **The basics:** field, polynomials, the code, Merkle trees, challenges, sumcheck.
2. **The commitment** and its opening. *Measure: time, memory, size.*
3. **Tables:** the hashing table, and several tables in one proof.
4. **Signatures,** with the parameters above. *Measure: what one costs to
   prove.*
5. **Transactions and state.**
6. **Headers and proof of work,** first as plain code, then as tables.
7. **The block's own proof.** *Measure: time and memory.*
8. **The step:** proofs that check proofs, the wrap and the join, the list of names.
9. **Into the node:** mining beside proving, checking blocks, then sync.

## Settled before launch

What a pool's software can't change after launch, because nodes check it. Each needs
a decision and a test before the network starts:

1. **The list of accepted circuits,** with the wrap and the join for parallel
   proving, and anything else pools need.
2. **The circuits themselves,** and what a proof states.
3. **The proof's format and security parameters.**
4. **The SPHINCS+ parameters.**
5. **The proof of work, and the header's layout.**

## To decide

- The exact SPHINCS+ parameters, after the security is worked out.
- How large the miner's table is at first (1 GB in the reference, which marks it as
  open).
- The header's exact layout.
- With the pool's authors: larger parts, and signatures proven ahead of the block.
