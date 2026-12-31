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
- **The rules allow far larger blocks,** of up to 1,575,000 bytes of inputs and
  outputs, about 2 MB with the header and the proof. This software checks them like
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
   the same process. **[agreed]** The prover has threads of its own, started once
   when the node begins to mine and never on a node that doesn't; between pieces
   of work they wait, and handing them work allocates nothing and takes no lock
   (`par`). How the processor is shared between them and the nonce search is a
   setting, its default to be measured.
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

**A block too large for one proof has more of them.** Its transactions are proven in
parts, cut at any point, even within a transaction, and others show what those do to the
state ([below](#proving-transactions-before-the-block-is-known-agreed)).

### Tables

A proof has several tables. Each row of a table follows the same rules, and tables
pass values to each other. These come from the reference:

| Table | Rows | |
|---|---|---|
| Hashing | One a BLAKE3 compression | All hashing is done here, for the others |
| Items | One each | A transaction's start, a signer, an input, an output |
| State | One a node of the tree that changes | Takes outputs away and adds them, all together |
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
- **Names and policies have tables of our own,** in proofs that a block has only if it
  needs them. They were left out at first, and built after the rest (step 7).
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
| Block without payments | 23 s | 17 to 18 s on 12 threads, its leaf and the step (step 8) |
| Block with 2 inputs | 32 s | about the same at first |
| Most memory while proving | 4.9 GB, and 1 GB for the miner's table | **about the same**: 4.7 GB for a block of up to 15 payments, 5.3 GB for more |
| Checking a block's proof | 9 to 20 ms | 4.7 to 5.2 ms |
| The proof, as sent | 406 to 419 KB | 417 to 424 KB as written, with its name; at most 630 KB |

**Memory comes first.** Nearly all of it is the encoded data, four times the size of
the data itself, and its hash tree. What we can do **[measure]**:

- **Take the memory once,** and use the same for the block's proof and then for the
  step. As everywhere here, nothing is allocated after that. *Done (step 8): one
  room, as large as the largest proof wants, for every leaf and every node.*
- **Keep no codeword whole.** *Done (step 8): each is made a copy of the data at a
  time, in room for one, to build its tree, and made again for the leaves the
  queries ask for. The words after the first are encoded from the data as it's
  folded, which is the same. That saves 1 GB of the room and costs about 2 s a
  block.*
- **Encode the block's own proof to twice its size, not four times.** That makes the
  proof longer, but it never leaves the miner. The step has more to check, and was
  about half full.
- **More sizes for small blocks,** say for 3 inputs.
- **Make the step smaller.** It decides the peak in the end, so this matters most.

**Then speed, without changing the rules.** New provers for this kind of proof do
BLAKE3 much faster: [Flock](https://arxiv.org/html/2607.27491v1) reports 661,000
compressions a second on an Apple M4 Max. The reference does about 5,000 on a
slower computer. Some of its methods change what a proof contains, so they'd have to come
before launch. **We don't pursue them [agreed]** (2026-12-29): one A100 proving full blocks
is enough, and those are easy to buy or rent. It's looked at again only if the timing of an
A100 (the last step of [the order of work](#order-of-work)) shows that one or two aren't.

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

**Here both are on the list from the start [built 2026-12-28].** All of a block's
leaves are proven at once, each is wrapped by itself, and the runs are joined two by
two; one more join adds the block to the chain. The largest block of payments is
1,048 leaves: eleven rounds of joining, where steps would be 1,048 proofs one after
another. A wrap, a step and a join each take about the same, 10.4 to 11.5 s on this
machine, so that's under two and a half minutes in place of three hours, with blocks
ten minutes apart. Checking a block costs the same either way, and miners of both kinds
can follow each other on one chain.

A run of leaves that begins part way through a block is no chain's proof, and can't be
passed off as one. How far a block has come is hashed in another domain than how far a
chain has come, and whoever checks holds the proof to begin where the chain began.

That still left a pool waiting for the block before: a part began from the state that
block leaves, so none could be proven earlier. The next section changed that, and the
counts above with it: most of a block's leaves are now proven before it's known.

### Proving transactions before the block is known **[agreed]**

**What it's for.** A pool proves transactions as they reach it, with no block in mind.
When a block arrives, it does two things at the same moment:

1. It sends its miners the next block to work on.
2. It starts the **final step**: it joins what it has proven to that block.

Mining should nearly always take longer than the final step, so that nobody waits for a
proof. The aim is a full block's final step in 5 to 20 s on one A100.

**What stays.** This node remains the simple miner. It uses the processor only, does one
thing after another, and has no pipeline and no GPU code. A block of one part takes the
same 17 to 18 s. And there's **one way to prove a block, not two**: our miner joins one
part made just as a pool makes its many.

#### Why it wasn't possible

Each part proved two kinds of things together:

| | Changes with the next block? | Share of a part |
|---|---|---|
| The transactions: signatures, and that each is whole | No | nearly 90% |
| The state: each coin is there, and what's left after | Yes | the rest |

So they're separated.

#### The three parts

| Part | Proves | Knows the block? |
|---|---|---|
| **The first part**, as before | The work of the header before, up to 15 signers' payments, and the state they leave | Yes |
| **A transaction part**, new | Transactions: every rule but those of the state. It states the list of what they do | **No** |
| **A state part**, new | That such a list, done to the state, leaves the next state | Yes |

- A small block is the first part alone.
- A larger one is the first part, then state parts. Each takes in one or more transaction
  parts. The last has the reward.
- **Both new parts replace the four there were** (general, outputs, inputs, policies).

A transaction's rules are written once. The same tables check them in the first part
and in a transaction part. Only one new table, the list, stands between them and the
state.

#### What a transaction part states

A list, hashed, of what its transactions do, in order:

| Entry | |
|---|---|
| A coin spent | Its position and hash, and the lowest part of its way up the tree (below) |
| A coin made | Its hash. It has no position yet: the state part gives it one |
| A name updated | Its record before and after |
| A commitment, a reveal, a secret shown | What goes in the block's slot, or out of an earlier one |
| A slot read | For a policy that asks how old a coin is |
| A transaction's end | What it spent and made in all |

**Rules about height still hold later.** A part is checked as if it were in a block of
some height, whose first new position is some number, and states both. "Not before
height H", "at least N blocks old" and "made in an earlier block" all stay true in any
later block. So the state part checks only that its block is no earlier than that.

**Parts follow each other.** The list goes on from one transaction part to
the next, so they're joined by the join we have, and a transaction may be of any size.

**As it's built** (`list`, `ahead`, 2026-12-29). The list is blocks of 64 bytes, each
hashed with one compression that begins from the hash so far, in a domain of its own
(61). The first word is the kind, a bit each:

| Block | Its words after the kind |
|---|---|
| Spent | The position, 2 words; the coin's hash, from word 4. If its lowest levels were climbed, a second block has the node they come to, 2 words, and its height; then the node's hash with the coin, and without. (Two hashes and a kind don't fit in a block: the first 4 words are in the coin's own, from word 12) |
| Made | The coin's hash, from word 4 |
| End | What was spent and what was made, 4 words each, from word 4 |
| Updated | The name's place, 4 words, from word 4; its record's hash, from word 8. A second block has the hash of the record before |
| Revealed | The height of the commitment's block; then as an update. A second block has the commitment |
| Committed, shown | The commitment or the secret, from word 4 |
| Aged | A block's height, and its first position, 2 words |

- **A transaction's end** is put by the head of the next, and by its part's own row where
  the part ends with it. So a part that begins between two transactions begins with an
  end of nothing spent or made, which changes nothing.
- **How far a run has come** (`ahead::Ahead`, 52 words, domain 62): the logic's registers,
  the number of the next item, and the list's length and hash. Between transactions the
  registers have nothing left of the one before but the height and first position the
  run is as if in. So whoever takes the list can see that no transaction is on its way.
- **What's left for whoever knows the block:** a reveal's window of 6 to 288 blocks, how
  many commits and reveals a block has, what's in the slots, that each coin is there, and
  the balance.
- **The items' tables are written once,** with where to put what an item does as a
  parameter: on the state's own lists, or on this one.

#### What a state part does with it

- **It can leave any transaction out.** If the block that arrived already has some of
  them, the rest of the part is still good. It's all of a transaction or none: one that
  runs on past the state part has to go on in the next.
- **It adds up** what was spent and made, for the block's balance.
- **It changes the state:** every coin of its list at once.

**As it's built** (`doing`, `part`, 2026-12-29). A state part states four hashes: how far
the block had come and has, and how far the run whose list it does had come and has. Its
row begins the list from the hash the run had, and ends at the one it has, so nothing on
the list can be passed over. A table of coins has a row for each block of the list, and
one of names and slots a row for each entry of those. Together they go through the list
in its order, each row leaving what the block has come to for the next.

- **A transaction left out** is gone through with nothing done. Whether one is done can
  change only at an end.
- **A list may end within a transaction** that the block has done some of. How far the
  block has come then has the hash of the run where it stopped, and the next list has to
  begin there. The block can't end until that's done.
- **The reward** is one more coin made, in the part's own row. So there's always room for
  it, in the last state part of any block.
- **The block's height and first position** are no less than those the run was as if in.
- **What only the block knows** is held to here: a reveal's window, five reveals and one
  commitment a block, how old a coin is, and the balance.

**All its coins share their way up.** Until step 1 each coin's change was a way of its
own, 41 levels to the root. Most of those levels are the same for thousands of coins. In
the new table a row is a node of the tree that changes, whichever coins are below it, and it's
there once. New coins lie side by side, so theirs is nearly all shared.

*Tried in a scratch copy: 128 words and 123 rules a row (the one before had 128 and 172). 15
coins took 144 rows in place of 615. 2,048 spent and 2,048 made took 49,447 in place of
167,936. Refused: a coin spent twice, one left out, one swapped, one moved, a node beside
the way changed, and any word of a row changed.*

**The lowest levels are proven ahead.** What another block changes is mostly near the top
of the tree, and seldom close to a given coin. So a transaction part also climbs the
first levels from each coin it spends, 4 to 18 of them, and lists the node it comes to,
before and after. The state part goes on from there.

If another block did change something under that node, the state part climbs from the
coin itself. Nothing is proven again. That was so for 6 to 16% of coins in a simulation of
full blocks, on chains from 1 to 100 years old.

How far up to climb is the prover's to choose for each coin, and may be nothing. Ours
always chooses nothing: it already knows the block.

**As it's built** (`coin_climb`, 2026-12-29). One more table in the transaction parts, with
a row for each level: two hashes, one with the coin and one without. An item that spends
a coin says so to that table in place of the list. The first row of the climb puts the
coin on the list and the last puts the node, and every row between carries the coin's
number on the list. So a node can't be passed off as another coin's.

- **A state part starts from the node or from the coin.** Its prover says which, and the
  state's root holds it to the truth. A node that has changed isn't in the state, and two
  coins under one node would change it twice, so neither can be proven.
- **It starts from the coin** if the node has changed since, or if anything else in the
  same state part changes under it.
- **Room:** 16 levels for each coin a part may spend, to share out as its prover likes.

#### How they're joined

One new kind of node, and the wrap, the step and the join as they are:

```text
 before the block               when it arrives

 transaction part - wrap -+
 transaction part - wrap -+- joins ------+
 transaction part - wrap -+              |
                          state part - TIE -+
                                            +- joins - the chain's proof
 the chain so far - STEP by the first part -+
```

- **The tie** checks a state part, and the proof of the very list it took in. What it
  states is a run of the block like any other.
- **Nobody can pass off a list as a chain.** It's hashed in a domain of its own, as how
  far a block has come is.

**As it's built** (`node::Nodes::tie`, `chained`, 2026-12-29). A tie checks a node and
then a leaf, as a step does, with the same code. A step holds the node's end to the
leaf's beginning. A tie holds where the node begins and ends to the two hashes that the
leaf says its list's run has, and states the other two.

| | Our miner | A pool |
|---|---|---|
| Transaction parts | One at a time, once it has picked its transactions | Many, as transactions arrive |
| Joining those | Seldom any to join | As they're proven |
| State parts, ties | One after another | At the same time, on every card it has |
| The search for a nonce | As now | From the moment the block arrives |

A pool can also send its miners a block of the reward alone first, and larger ones as
their proofs are done. That's up to its software. The rules allow it: a state part rests
only on what's before it, so a larger block keeps all but the last of a smaller one's.

#### Sizes

As built, 2026-12-29, with step 4, and with a memo of 16 bytes since 2026-12-31. The
rows are what checking a part takes, of the machine and of hashing, and a test holds
them to these (`slow_nodes_of_every_leaf`). A node has room for 524,288 and 65,536.

| Transaction parts | Holds | Words | Rows of its wrap |
|---|---|---|---|
| Payments | 64 signatures, 256 coins in, 256 out, names | 50 million | 305,494 and 16,949 |
| Payments, large | 256 signatures, 1,024 in, 1,024 out, names | 199 million | 320,725 and 20,723 |
| Bulk, for payouts and gathering | 4 signatures, 1,536 in, 2,048 out | 38 million | 299,031 and 16,574 |
| Policies | 12 policies, 64 keys, 44 signatures | 49 million | 324,605 and 17,055 |
| Policies, large | 32 policies, 128 keys, 96 signatures | 100 million | 336,085 and 20,006 |

| State parts | Hashes | Nodes that change | Blocks of a list | Words | Rows of its tie |
|---|---|---|---|---|---|
| Small | 32,768 | 16,384 | 1,024 | 20 million | 432,385 and 32,672 |
| Medium | 131,072 | 65,536 | 32,768 | 81 million | 448,072 and 36,369 |
| Large | 262,144 | 131,072 | 65,536 | 161 million | 452,590 and 37,274 |

(Millions are of 2^20.) How many coins a state part can do depends on where they are and
how far up they were climbed. **A large one does two fifths of a full block,** about 10,500
coins in and 10,500 out, if they were climbed ahead. (It was a third while a memo was 4
bytes and more fit in a block; a full block takes three of them either way.) In simulated full blocks, on chains
from 1 to 100 years old, that filled 75 to 84% of its hashing. After 1,007 years of full
blocks it's 79%, with 7 coins of 10 spent within a week; and 87% if every one were old, for
which a pool puts fewer coins in each transaction part, to climb 20 levels from each. With
nothing climbed it's about 3,300 in and 4,100 out, wherever they are.

Each state part also has room for the names and slots of its lists: 37 changes of names
and 70 of slots in the small one, to 133 and 262 in the large. What any one transaction
part lists, one of the state parts can do, even if nothing it climbed is still good; a
test and the build hold them to that.

The first part takes 518,364 and 38,300. **The list of accepted circuits stays at eleven
names:** the first part's wrap and step, five wraps, three ties and the join. It has room
for 32.

#### Times

**Measured on this machine,** 12 threads: the shared ways up and their hashing, which are
nearly all of a state part, proven in 16.5 s with 5.3 GB for a medium one, and in 35 s
with 10.5 GB for a large one. That's about 4.4 million words a second, which the rest is
worked out from **[measure]**.

**Our miner:**

| Payments, a signature each | Before step 3 | Now |
|---|---|---|
| Up to 15: one part | 17 to 18 s | the same |
| 16 to 79 | 33 s for 31, to 81 s | 62 to 66 s |

A block with an operation on a name, or a policy, is proven as one of 16 to 79 payments
is, however few it has: the first part has room for neither, and for no more tables. More
of them in the same transaction part cost nothing more.

(One part held 8 until 2026-12-28. The shared ways up made room for 15, for 0.3 s more.)

Measured 2026-12-29, 40 payments, with step 4 built: 18 s for the first part and what takes
it in, 20 to 21 s for the transaction part and its wrap, and 25 to 27 s for the state part,
its tie and the join. (Before step 4, while something else used one of the processor's
cores, it was 75 s.)

So blocks of 16 to about 70 payments got slower. That's the price of a single way: a
wrap, a tie and a join, where one step did. A way of its own for those blocks would save
it, but would be a second one to write, test and keep on the list. Our miner's memory
is 5.3 GB at the most, where it was 4.7: it keeps three kinds of node laid out besides
the step. A miner of blocks of one part keeps none of those, and takes what it did.

**A pool, a full block** (1,575,000 bytes, 12,600 payments of 2.5 coins in and 2.5 out),
the final step on one card. (That's with a memo of 4 bytes. Since 2026-12-31 it's 16, and a
full block has about 10,160 such payments: a fifth fewer signatures, coins in and coins
out to prove than here.)

| A card is | Final step |
|---|---|
| 10 times this machine | about 21 s |
| 20 times | about 10 s |
| 30 times | about 7 s |

That's three large state parts, their ties and joins, and the first part: about 205 s of
this machine's time. The large part is worked out from its size. The rest is measured, by
`tests/pool.rs` (2026-12-29): 19 s for the first part with its step, 34 s for a medium state
part with its tie, and 11 s for a join. Without climbing ahead it would be about 400 to
630 s. On several cards it's less, down to the 73 s of one state part and the nodes above
it: 7, 4 and 2 s.

Ahead of the block, a card of 10 times this machine proves about 22,000 signatures in the
ten minutes. A full block is taken to have 18,900: 1.5 for each payment, whose 2.5 coins
in are of one key or of a few. (It has 12,600 if each payment has one signer, and 31,500
if every coin has its own.) That's 74 of the large payment parts, wrapped and joined: about
5,000 s of this machine's time, worked out from their size. So with the final step, a card
of 10 times this machine is busy 87% of the time, and one of 20 times 44%. The least that
keeps up is about 9 times.

How fast an A100 is, isn't known. It has the instruction our field needs (NVIDIA's CUDA
13.3), and published figures for that and for hashing suggest more than 10 times. It
has to be timed on a rented one before launch, as it decides whether these sizes are right.

#### What changes for the network

- **The names on the list,** so a chain made before isn't gone on from.
- **Nothing in a block's bytes,** the state, the header, or what checking a block costs.

#### How we'll know it's right

- Each rule of the new tables broken in a row, and any word of one changed.
- A list that isn't the one proven, one taken twice, half a transaction left out, a
  part of a later height than the block, a coin climbed from a node since changed: all
  refused.
- The same transactions in the first part, and by way of a list, leave the same state.
- **A transaction larger than any part,** cut between one signer's inputs and among its
  outputs, over several transaction parts and several state parts. Parts limit no
  transaction's shape: only a single item, such as a policy with its keys, has to fit in one.
- **A pool from start to finish,** as a slow test: transactions proven before the block
  exists, some of them then taken by another miner's block, a small block and then a larger
  one from the same parts. An ordinary node takes the result, and our miner builds on it.
- **A block that only a pool can make** (`tests/pool.rs`), with the main network's circuits,
  sizes and security: 127 payments, of 128 proven in two parts and joined before there was a
  block; and one state part, of a size our miner doesn't have. A node takes it by the names
  of the main network, and our miner builds on it. It uses only what the crate has public,
  as a pool's software will. CI runs it on every push, in a job of its own. Here it takes 3
  minutes and 7.9 GB, 65 s of it the final step.
- The largest block counted out, as now, so the final step doesn't grow unseen.

#### Order of work

Each step leaves a node that works:

1. **The shared ways up,** in place of the outputs' changes, in every part. *Done
   (`shared`, 2026-12-28).*
2. **The list and the transaction part,** with names and policies. What policies and names
   do to the block's own slot moves to where the block is known. *Done (`list`, `ahead`,
   2026-12-29). Our miner doesn't use them yet: that's step 3. Tested: runs of payments,
   names and policies gathered with no block known, whose lists, done to the state, leave
   what the block does; the same run in a later block; a run in several, in another order;
   each rule broken in a row, and any word of one changed; and a run of policies, signed,
   proven part by part, wrapped and joined.*
3. **The state part and the tie.** Our miner uses them, and the four parts before are
   gone. *Done (`doing`, `part`, `node`, 2026-12-29). From here a pool can prove
   transactions before their block is known. Tested: each rule of the new tables and of
   the part's row broken, and any word of one changed; lists done in blocks of other
   heights, some transactions left out, half of one refused; a list changed, taken
   twice, or not the one proven; the same transactions in the first part and by lists
   leaving the same state; one cut between any two items; and, with real proofs, two
   lists proven with no block known, one joined to the other, and then done in a later
   block's proof, which a node takes. Mutation checks of the part's row, what's done, the
   tie, the gathering and the miner's order: 72, all caught but one that changes nothing.
   Eight were caught only by tests added for them.*
4. **The lowest levels climbed ahead,** and the test of a pool. *Done (`coin_climb`,
   2026-12-29). A pool's final step for a full block is now three state parts. Our miner
   climbs nothing. Tested: a climb forged against each rule of its row, and any word of one
   changed; two coins' climbs to one node, swapped; a coin done from its node, and
   from itself where the node has changed, by another block or by this one; 200 drawn
   sets of changes, each leaving the same state whichever way; and a pool from start to
   finish, with real proofs, as described above. Mutation checks: 48, all caught, fifteen
   of them only by tests added for them.*
5. **The real sizes and times** in the tables above, and an A100 timed. *The sizes, and
   this machine's times, are in the tables (2026-12-29). The A100 waits until there's one
   to use: nothing else waits for it but the launch, as the sizes can't change after.*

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
**The wallet doesn't count signatures.** A wallet made again from its phrase would
have lost the count, and at a quarter of a second each, one core takes over eight
years of nothing but signing to reach the limit. A service that signs all day on many
cores does have to mind it: at 100 signatures a second by one key, it's reached in
about four months. It should spread them over several addresses.

**Testing.** The code stays shared with NIST's parameters and hash, which are
tested against NIST's vectors. Ours are tested against a second implementation,
written from FIPS 205 and the protocol apart from ours (`src/sphincs_check.rs`).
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
  for a full block, and fails if that grows with the number of parts rather
  than with the rounds of joining.
- **Slow tests,** with full-size proofs, get a CI job of their own.

## Order of work

**Bring the reference's pieces over one at a time [agreed],** and look at each
before taking it: what it does, whether it's the best way, and what it measures.
It works, and its last audit found nothing wrong with the proof system. Each piece is
adapted to this project's rules: memory taken once, no heap use after that, our
error type, our tests.

1. **The basics:** field, polynomials, the code, Merkle trees, challenges, sumcheck.
   *Done: the field (`field`), taken as it was. A product takes 6 ns with the
   processor's carry-less instruction, 43 ns without; using it is the one
   `unsafe` for speed. Multilinear polynomials (`multilinear`): the caller
   hands in the memory, and folding in one pass instead of two; the byte tables come with sumcheck, their only user. The transcript
   (`transcript`), with hash domains 7 to 11: elements absorbed without
   allocating. The code (`code`): encoding and folding into memory the caller
   hands in; the verifier's
   half comes with the commitment. Measured on one thread, encoding 2^21
   coefficients into 2^23 entries: 478 ms, 5.4 ns a product, and doing three
   layers at once makes no difference, as products cost more than memory. With
   the carry-less instruction usable in the whole loop (built for this
   processor) it's 308 ms, and three layers at once save 17%: so they're
   kept, and compiling the prover's loops with the instruction, chosen once
   per call, is for when the prover is tuned. Merkle trees (`merkle`), with
   hash domains 12 and 13: a tree takes its room once and is built again over
   each word; opening and checking work in the caller's memory; `paths` comes
   with the recursion, its only user. Building over 2^23 entries takes 220 to
   500 ms on one thread (64 to 4 entries a leaf), about 100 ns a compression:
   hashing several blocks at once with the processor's vector instructions is
   for when the prover is tuned. Sumcheck (`sumcheck`): the prover folds the
   caller's polynomials where they lie; the verifier is written once over an
   arithmetic (`alg`, which grows with the verifier), so it can later check
   proofs inside proofs. Keeping bits as bits through the first rounds
   (`prove_bits`) comes with the argument, its only user. The grand product
   (`product`): a node is the product of the entries at `j` and `j + half`
   below it, where the reference pairs `2j` with `2j + 1`, so each level's two
   halves are folded where they lie with no copy; the new coordinate is then
   the point's highest, not its lowest. The tables are spent by the proof,
   and how many are proven together is fixed when compiled, so nothing
   allocates.*
2. **The commitment** and its opening. *Measure: time, memory, size.*
   *Then threads (`par`), as the reference has them, for every long loop of
   the pieces above, with the reference's interface. Its threads were begun
   for each loop and its results were new vectors; ours are the prover's own,
   started once, each loop's parts handed to them through atomic slots, and
   results put in the caller's memory or on the stack: nothing allocates, no
   lock is taken. Folding in place is kept: the half is made a run at a time,
   `[s, 2s)` from `[2s, 4s)`, so threads never write where another has still
   to read. The one `unsafe` is a worker taking up its part, sound because
   the caller waits until every part is done. What's proven doesn't go by how
   the work is divided. Measured on 12 threads (6 cores), against one: at
   2^22 values committing 0.47 s (2.0), opening 0.66 s (2.4); at 2^24, 2.1 s
   (8.5) and 1.5 s (5.4). The reference's step takes 3.1 s to commit and 1.5
   s to open, on 12 threads.*
   *Done (`commit`): one polynomial committed to and opened at a point, at
   rate 1/4, four rounds a tree, the last 8 variables sent, 155 queries and
   20 bits of work before them. A prover, a verifier and an opening each take
   their memory once, for their parameters. The rounds' lines don't depend
   on the word, so a committed word is folded by its tree's challenges at
   once, block by block, straight into the next committed word: no word
   between is kept, and this saves a fifth of the memory and of the time to
   open. The verifier is written over an arithmetic, as sumcheck's is, and
   the code's verifier half (`hats_at`, `fold_run(s)`, `entry_at`) came
   with it. Measured on one thread at 2^20 values: committing 470 ms,
   opening 530 ms, checking 1.1 ms, 203 KB, 109 MB for the prover. At 2^22:
   1.9 s, 2.2 s (about 1 s of it the work asked for the challenges, which
   threads would share), 1.3 ms, 253 KB, 437 MB (256 of them the codeword).
   A second, smaller polynomial joins an opening where the first has been
   folded to its size, as in the reference: how the witness and the
   circuit's fixed program are opened together. Its argument is in
   `commit`'s own documentation, in three parts that are this code's own:
   the claim where it joins, the code it's committed in, and that no word
   is committed where it joins. Since the first's word is folded at once
   from one committed word to the next, the second's is folded from where
   it joins and added to the next (`folded_adding`): folding is linear.
   The tests hold it to what's true at every round it can join, and to
   nothing false.*
3. **Tables:** the hashing table, and several tables in one proof.
   *Begun. Circuits (`circuit`): a row is 32-bit words, and a circuit says
   `a AND b = c` of words XORed and turned, field products, and lists on the
   bus. What a row computes is written once and run two ways, for the
   constraints and for the row, so they can't disagree. A compression is
   448 constraints in a row of 512 words. A circuit is made once, at
   start; a row is made into its place in the table, the rest of it
   zeroed, so making and checking rows allocates nothing. Counting what's
   on the bus allocates, and is for tests.*

   *The argument's pieces, begun. A side of a check, under the weights a
   proof puts on it, is a sum over the bits of a row's words (`weights`):
   whoever proves makes every weight, into room taken once, and whoever
   checks works out the same weights at one point, as a sum a word at a
   time. Ring switching (`switch`) turns a claim about a polynomial's bits
   into a claim about its elements, which the commitment can open: 128
   sums sent, and a challenge. The sum the constraints come to is proven
   over the bits kept as words (`prove_bits`), a 128th of their size as
   elements: 2^24 bits in 141 ms on one thread, 44 ms on twelve.*

   *The argument (`argument`), as the reference has it: the constraints,
   the multiplications and the bus of one table or several, each brought
   to sums over the rows, then over a row's bits, then by ring switching
   to one sum over the elements of all the tables' rows, proven to one
   point where the commitment is opened, the programs' polynomial joining
   it. It takes the reference's steps in the reference's order, and a
   check over the counting arithmetic comes to the reference's count
   exactly. A prover, a verifier and a proof take their memory once, for
   the circuits and numbers of rows they're for, and nothing allocates
   after. The prover's choices of its own: each table's part of the whole
   polynomial and of its weights is written where it lies, and what's
   after the parts is never written (a fold makes a place below half from
   it and the one half up), so nothing is copied into a whole; the
   programs' polynomial joins the last
   sumcheck at its own size (`prove_joined`), where the reference spread
   it over the whole cube; the bits of a row at the rows' point are summed
   a part of the row to a thread. Measured with the commitment's
   parameters above, a table of 2^12 compressions (8 MB of rows): proven
   in 1.67 s on one thread and 0.37 s on twelve, in about 130 MB; checked
   in 2.7 ms. The proof's encoding, and checking it inside another, come
   with the step.*

   *Done with the compression table (`compression`, `ask`), as the
   reference has it: each row one compression, done for whoever asks,
   which sends the list that says it (the kind, the length, flags and
   counter, the chaining value, the block, and what's given) and the row
   receives it. No addresses: a list is matched by being the same list. A
   row not in use says nothing, which the bus doesn't count. 486
   constraints in a row of 512 words. Unlike the reference, the counter is
   in the list, as a WOTS+ key's 68 chain ends are 1,088 bytes, two chunks:
   a hash of any length with any key is gathered as BLAKE3 does it, a
   compression a block and one for each parent (18 for those ends), into
   room taken once; the rows are made into the caller's memory, on the
   prover's threads. Several tables in one proof came with the argument.*
4. **Signatures,** with the parameters above. *Measure: what one costs to
   prove.*

   *Begun with the WOTS+ table (`wots`): a key from a signature of a
   message, at each of the three layers. The reference's pattern, a row
   for each step a chain might have and one that takes its end, held by
   the row before, with no program; but its own rows, as ours are FIPS
   205's: digits of two bits, and the 68 ends hashed as one BLAKE3 hash of
   1,088 bytes, which is four ends to a block, two chunks and a parent.
   273 rows a key, of 256 words and 349 constraints; a compression for
   each step the digits leave (102 on average, at most 201) and 18 for
   the ends. The message and checksum are the digits to come, moved up a
   digit at each chain; the checksum is added up and checked at the last
   row, which receives the key. Every word the prover gives is held: a
   test changes a bit of each, at rows of each sort, and each change
   breaks a row or what it asks or says. A label of whole words (in
   `docs/protocol.md`) is what lets each hash's key be read from the row
   as it is.*

   *Then the climb table (`climb`): from a leaf to a root, a row a level,
   for FORS trees (14 levels) and XMSS ones (11) alike, as the label says
   which. The reference's climb, without its change of a leaf (which is
   for the state, not signatures), and with the hash keyed by the seed
   and the level's label: 64 words and 96 constraints a row, a
   compression each. The last row receives the climb's label, height,
   seed, leaf, place and root; one cut short or gone on says another
   height, or doesn't hold.*

   *And the signature table (`signed`): a row a signature of a
   transaction, which checks it as `sphincs` does and asks the other
   tables for each part, 31 lists: the digest's two compressions (BLAKE3
   with no key, of 102 bytes whose layout is fixed, the context being
   the transaction's and so constants), ten FORS leaves and their climbs,
   the roots' three compressions, and each layer's key and climb, each
   layer's tree and leaf those of the one below moved up eleven bits; and
   the last root is the key's. The digest's indices, tree and leaf are
   held to its bits, each word turned to have its first byte highest; the
   bits nothing takes are let be. 512 words and 435 constraints. It
   receives the key's seed and root and the message. A real signature of
   a transaction (now in the vectors, and checked by the second
   implementation) holds, and balances over all five tables; one with a
   byte changed in any part, or of another message or key, doesn't.*

   *Measured, one transaction's signature with the commitment's
   parameters (154 queries, 20 bits of work): 527 compressions, 173
   levels of climbs and three keys, in tables of 1,024, 256 and 1,024
   rows and one row of the signature's. Proven in 0.68 s on one thread
   and 0.18 s on twelve, in about 70 MB all told; checked in 2.9 ms; the
   opening is 157 KB. The tables are rounded up to powers of two, so the
   compression and key tables are nearly half rows not in use: a block's
   other work fills them.*
5. **Transactions and state.**
   **[agreed]** An input or output tells the state's table what it changes
   by a list of its own on the bus: the position, the leaf before and the
   leaf after, one of them empty. Each change in the state's table receives
   one. There's no hash of all the changes, as the reference has, and they
   can come in any order: a leaf taken away has to be there, and one put
   has to find its place empty, so nothing is spent twice. Spends are below
   the block's first position and new outputs at it or above, so a block
   can't spend what it makes.

   *Done (`logic`): the rules as plain code, a step an item, as the
   reference has them. The registers: the ID a transaction's head says and
   what its parts have been hashed to, the signer in hand, what the last
   item was, the block's first and next positions, and what has been spent
   (with the new coins) and made. A head comes when the transaction before
   is whole; a signer not after an output, and asking once that its key
   signed the ID; an input after its signer, of an earlier block's output;
   an output with a value, at the next position; and the end whole and
   balanced. A refused step changes nothing. Tested against the block's
   body (`block_body`) and the commitment, on given and random blocks.*

   *And the state's table (`change`): a row a level of the tree, 41 to a
   change, each with the node from below on the way up from the leaf
   before and on the way up from the leaf after, the same node beside
   both, and a compression asked for each (BLAKE3 keyed by the tree's
   domain, so the key is a constant). The block hashed isn't given: it's
   the two nodes, each with what turns them added, which is the two added
   where the node from below is the second. The first row receives the
   change an input or output asks for. The last receives the root before
   it, numbered, and sends the root after with the next number: whoever
   begins the block's changes sends the first root, numbered nothing, and
   whoever ends them receives the last, numbered as many as there were. So
   the changes are a thread, each in it once, in any order. A change that's
   begun goes on to its last row, which is at the tree's height with
   nothing left of the position: so each is a place of the tree. 128 words
   and 152 constraints; 82 compressions a change. Tested against the state
   tree's hash on the definition, in two orders, and with leaves taken that
   aren't there, are other than what's there, or are taken twice.*

   *That's how names and slots are changed still. The outputs, which a block
   changes by the thousand, are changed all together (`shared`, 2026-12-28),
   as most of their ways up are the same nodes. A row is one node that
   changes: it receives the change of each node under it that does, asks for
   its hash before and after, and sends its own change up. So the items' lists
   go in at the bottom, unchanged, and one comes out at the top: the root's,
   which the block's or the part's row receives in place of a thread. There's
   one of it, so nothing is changed twice. Where one node under it changes, the
   other is the same before and after. A part that changes no output has one
   row, which says the root stays. 128 words and 149 constraints. 256 outputs
   made side by side take at most 328 rows, where they took 10,496. Tested as the
   other table is, and: the rows it may take at the most, tried at their worst;
   a change asked for twice, or one not asked for; and every word of a row
   changed.*

   *And the item tables (`items`): a table each for heads, signers,
   inputs and outputs, a row an item, threaded through the logic's
   registers on the bus as the reference has them: each row receives them
   with the item's number and sends them on with the next, the registers
   it changes given again and held to how they're made. A head asks for no
   hash: a transaction's parts are hashed from the network's nonce,
   hashed, which is a constant of the network's circuits. A signer takes
   their key into the body (a compression) and asks the signature table
   that it signed the ID. An input is below the block's first position
   (it, what it's short by and one come to the first, with nothing carried
   out), adds its value to what's spent, and asks for the leaf of the
   signer's output to be taken from its position; an output has a value
   (one less than it, and one, come to it), adds it to what's made, and
   asks for its leaf to be put at the next position: each two
   compressions. Head 64 words and 69 constraints, signer 64 and 67,
   input 128 and 129, output 128 and 122. Tested against the logic step by
   step, with every rule broken in a row the circuit has, and balanced
   with the hashing table and a table that stands for the block's ends,
   the signatures and the changes. Next, the block's own proof (step 7)
   puts these with the signature, change and hashing tables.*
6. **Headers and proof of work,** first as plain code, then as tables.
   As the reference has them **[agreed]**, but for one change:

   - **The header** is the reference's, 236 bytes: the id of the header
     before, the height, the time, the body's hash, the state after, what
     the chain's proof states, the miner's own 32 bytes, the mix and the
     nonce. It's hashed in three: the rest (height, time, body, state, the
     miner's bytes); what the work is done on (the header before, the
     statement, the rest); and the id (that, the nonce and the mix).
   - **Targets and times:** a block every ten minutes; the target follows
     from the heights and times by `aserti3-2d`, with two days to halve or
     double it; a header's time is after the middle one of the eleven
     before it and at most two hours ahead of now; the chain of the most
     work is the chain. A header's claimed result is held against its
     target first, for two hashes, and only then is its work done again.
   - **The work** is the reference's: the text (the public-domain American
     King James Bible, as its gzip file), a 16 MB cache made from it,
     items made from the cache with a window of the text read at every
     step, a miner's table of items (1 GB at first, twice as large each
     year up to 32 GB), and 64 reads of two items each.
   - **Ours: an item is 256 steps, where the reference has 512**, as many
     as Ethash makes an item from. Doing a header's work again is the
     most of what a new node spends on the headers: about 34 s for a
     year of them on 12 threads in the reference's measurement, and
     about 40% less with this (measured below). Each item made without
     the table still costs 256 reads of the cache, against one of the
     table. The proof doesn't get smaller: its rows must be more than its
     programs, and the cache is a program of 2^23 words, so the step table
     is kept at the reference's 65,536 rows.
   - **Why the work stays in the proof:** without it, a new node would do
     the work of every header ever made, and a cost to every node outweighs
     one to provers: proving a block with it is about 5 s and 2.4 GB
     (measured in step 7), nearly all of it the work.

   *Done as plain code: `header`, `target` and `work`. With the reference's
   domain numbers in place of ours, our work comes to the reference's own
   pinned result, so the code is the same but for the step count; the
   targets match `aserti3-2d` worked out apart, with numbers of any size.
   Measured here: a header's work checked in 2.35 ms with 256 steps, 3.94 ms
   with 512 (the hashes at each item's ends don't shrink with the steps);
   the cache made in 0.35 s, once. A header that follows another is checked
   by `Header::follows` for two hashes, and `Header::checked` with the work.*

   *And the work's tables (`worked`): the reference's, with its layouts
   and its constraints (39 an item, 201 a step, 408 a read), the text and
   the cache read as memories by counts. Tested with the reference's own
   tests: every rule broken by a prover who gives what might get by, no
   word of a row changeable, the text read as a memory. One main-network
   header's work proven, on 12 threads: 3.9 s, 2.4 GB at the most, an
   opening of 361 KB, checked in 5 ms; on one thread 13.7 s. Committing to
   the text's and the cache's programs is 0.8 s, done once. Next, the
   block's own proof (step 7).*
7. **The block's own proof.** As the reference has it, but for names
   **[agreed]**: one proof of fifteen tables (of the sixteen a proof can
   be of), whose root states two hashes: how far the chain had come before
   the block, and how far it has come with it.

   - **How far the chain has come** (`reach`): the last block's height,
     the position the next output takes, the state's root, and the id of
     the header before the last block's own, the last header whose work a
     proof shows. A header states its hash.
   - **The root** (`block`), one row: it opens how far the chain had come;
     begins the logic as a block of the next height does, with what such a
     block is given (by its era of coins), and ends it with no transaction
     in hand and as much made as was spent and given; takes the state's
     change, from the root the chain had to the one it leaves; opens the header before the block's, which goes on from the tip and
     states the first hash, and takes what its work mixed, among the pairs
     of its height (by its age of the table); and from those, its id, the
     tip after. Eleven compressions; 127 constraints.
   - **The tables** (`block_proof`): the root, the hashing, the signatures'
     climbs, keys and rows, the four kinds of items, the changes, and the
     work's five. Gathered in plain order: the block's beginning, each
     transaction with the paths of its changes from whoever has the state,
     and the end with the header before. No allocation after setup.

   *Done. Tested: the root's every rule broken in a row, no word of it
   changeable, every era's ends and every age's; whole blocks, after one
   another, with every table holding and all that's asked done; a header
   before that isn't the chain's; the same output twice in a block, each
   in its place, one spent after. A main-network block of a signed payment
   of two inputs and three outputs, and the reward, proven and checked,
   and refused when told it came elsewhere (a slow test). Measured, with
   the security's parameters: on 12 threads, a block of the reward alone
   proven in 4.5 s, the payment's in 4.8 s, at most 2.45 GB either way, an
   opening of 355 and 359 KB, checked in 4.4 ms; on one thread 13.6 s and
   15.0 s. Committing to the programs is 0.7 s more (2.4 s on one thread):
   it's of the text and the cache alone. Nearly all of the rows are the
   work's: 18.3 of 19.4 million words. Next, the step (step 8).*

   **Names [built, 2026-12-27].** The state a header names, and so how far
   the chain has come, is now of three trees: `H44(outputs' root ||
   H38(names' root || slots' root))` (`reach::state_of`). Twenty tables in
   all, of which a leaf has sixteen at the most: the root's leaf has all
   but the names' four (the commit's, the reveal's and the update's items,
   and the changes of the names); a part has all but the work's five. Each
   tree's changes are a thread of their own, numbered, begun at the roots
   the block had come to and ended at the ones its leaf leaves. The root
   also works out the block's slot (the lowest 16 bits of its height) and
   asks it written with the block's first position and height, over what it
   kept, the first change of the slots. How far a block has come within it
   (`reach::Within`, 80 words) has the three roots, and how many changes the
   names and the slots have had. The
   root was 197 constraints and twenty-one compressions, and is 191 and twenty
   since 2026-12-29. *Tested: each rule
   of the operations broken in a row, and any word of one changed; a block
   of a commit, a reveal and an update proven in parts, each leaf holding
   and chaining, to the state its changes leave; and made by the miner
   from a state on disk, proven, then checked and applied by a node.*

   **Policies [built, 2026-12-28]** (`items::policies`, `locks`). Four more
   tables, twenty-four in all: a way that's shown, with the policy's first
   input; an output that a way binds; a key of a way; and SHA-256 of a
   secret, a round a row. They're in a part of their own, in place of the
   names' four, so a part is still of fifteen. A way's row is 634
   constraints, a bound output's 151, a key's 84 and a round's 131. The keys
   of a way are a thread through their table, from none to all that it
   lists, which counts those that sign. What they cost, and how much a part
   holds, is in [policies.md](policies.md#what-it-costs).
8. **The step:** proofs that check proofs, the wrap and the join, the list of names.

   *Begun, in the reference's order. So far:*
   - *The machine (`machine`): a row an operation, `(a + d + k)(b + one)
     + c`, its values going round on the bus by addresses its program
     holds, the reference's.*
   - *The hash table (`hashes`): a row a compression, for a transcript's
     steps and for leaves and the ways up from them, the reference's. Its
     programs can be fixed once, so a check's rows of another time go in
     knowing nothing of what's sent where.*
   - *The check of a proof as those two tables (`recursion`): the
     verifier's arithmetic, its transcript and its leaves, run so that they
     leave rows, the reference's, over our own check (`argument::check`
     and `commit::check`, as they are). A check is run twice over: once
     from the proof's shape, which lays out both tables and keeps their
     programs, and then of each proof into that room, keeping only the
     values, with no allocation. The tables state the hash of what was
     checked: the programs' root and the public values.*

   *Tested with the reference's tests: the arithmetic, the transcript, a
   proof checked, the programs from the shape alone, two checks in one,
   names found in a tree, and proofs that aren't ones seen not to be, or
   leaving rows that don't hold; and our own, the same check run again of
   another proof as rows found from it, with nothing allocated. Checking a
   proof of the two tables at the main network's level takes 184,600 rows
   of the machine and 16,800 of hashing at 2^18 and 2^15 rows; 191,526 and
   17,835 at 2^19 and 2^16: the reference's counts, to the row. (At first
   ours took 17% more of the machine: the opening's folds and evaluations
   were sums and products where one operation, `(a + d + k) b + c`, does;
   the same arithmetic, in fewer rows.) Room for two such checks in 2^19
   rows of the machine and 2^16 of hashing, the sizes the reference's
   nodes have. Mutation checks of the three, and of
   `merkle::ways`: 45, every one caught, five of them by tests added for
   it.*
   - *The nodes (`node`): a wrap checks a leaf (a block's proof, whose
     first table states where it begins and ends) and states the two with
     the set; a step checks a node and a leaf that begins where the node
     ends; a join checks two nodes, the first ending where the second
     begins. Each checks that a node's name is in the set and that it
     states the same set. A name is the root of the commitment to a node's
     two programs, which go by the shapes it checks alone. Each kind of
     node is laid out once; after, its rows are made of each proof into
     that room, and proven in room every kind shares, with no allocation.*

   *Tested with the reference's tests: what a node states, the set and
   its ways, a wrap, a join and a step of real proofs stating what they
   should, names not in the set refused, and (slow tests) their rows
   holding and refused when nodes don't meet, a node is said to be other
   than its proof or of another set, or a leaf doesn't begin where the
   node ends. A node proven and taken against its name and what it states,
   and against nothing else. At the main network's level, a wrap of a
   small block (two inputs, three outputs and the reward, its tables at
   its room's most) takes 316,039 rows of the machine and 19,685 of
   hashing; a step from a node of 2^19 and 2^16 by such a block, 507,567
   and 37,525; a join of two such nodes, 383,062 and 35,682: each in a node
   of those sizes, the step with 16,721 rows of the machine to spare.
   (As they are from 2026-12-31, with a memo of 16 bytes.)
   A block's tables are now of its room's most rows, the rows it doesn't
   use idle, so every block of a room is one kind of leaf. Measured on 12
   threads, a block of the reward alone: in a room for it, proven in 3.7
   to 4.0 s; in a room of 16 transactions, 8 signers, 16 inputs and 32
   outputs, 5.1 to 5.7 s; 0.7 s more for the programs either way, at most
   2.45 and 2.49 GB. The step after it, a node of 2^19 and 2^16 rows, is
   proven in 8.6 to 9.0 s, at most 4.56 GB: the most memory of the two,
   whatever the block's room. (Then, on 2026-12-28, with the outputs changed
   together: 5.1 to 5.5 s in that room, and 5.5 to 5.8 s in one of 15 signers,
   30 inputs and 48 outputs, whose tables are the size of today's.)*

   *(The parts below, of 2026-12-28, are gone since 2026-12-29. A block of more than the
   root's leaf holds now has its transactions in leaves ahead, and each list done by a
   leaf of the state's, tied to it:
   [above](#proving-transactions-before-the-block-is-known-agreed).)*

   *Decided: a block's only limit is its bytes (outputs × 56 + inputs × 6,
   at most 1,575,000, `state::MAX_BODY`; the header, 236, and the proof
   are besides, the proof never more than its shape lets it be, 440,746
   bytes, `chained::PROOF_MOST`), and a transaction may be
   of any shape. Most blocks are proven in one leaf, the root's, of 16
   transactions, 15 signers, 32 inputs and 64 outputs. A block of more is
   proven in parts, cut wherever a leaf is full, within a transaction too:
   each part after the first of 32 transactions, 16 signers, 32 inputs and
   64 outputs; of 256 outputs, for payouts; or of one signer's 256 inputs,
   for gathering coins together. Each part's leaf is of a little under 2^25
   words, as the root's is, so a part needs no more of a prover's memory.
   Which part comes next is the prover's to choose: every one is held to
   the same rules, and has its own step in the set.*
   - *Parts (`part`, `reach::Within`, `block_proof`): how far a block has
     come part way through it (its logic's registers, height, changes,
     state root and tip), hashed in its own domain so no proof takes it for
     a chain's; the root's row marking whether the block ends with it, and
     stating that or how far the chain has come; a part's own row, which
     goes on from it in place of the root; and the gathering, which cuts a
     block into leaves and gives each full one to be proven. Tested: each
     leaf of a block in parts holds and begins where the one before ends,
     the first from how far the chain had come and the last ending as the
     block in one leaf does; a cut within a transaction; a run of outputs
     given the part of outputs; rows that say the block ends where it
     doesn't, or state other than they say, refused; and nothing allocated.
     A step by each kind of leaf, at the main network's level and rooms:
     the root's, 517,396 rows of the machine and 38,294 of hashing (6,892
     of the machine to spare); the general part's, 498,400 and 33,721; the
     part of outputs, 462,387 and 28,401; the part of inputs, 485,468 and
     32,912 (with the outputs changed together, from 2026-12-28). Each fits a node of 2^19 and
     2^16 rows. Mutation checks of
     the part's row, the root's mark, the hash of how far a block has come
     and the cutting: 20, every one caught.*
   - *The chain (`chained`): a chain's proof, a leaf at a time. Its first
     leaf is wrapped, and each after, of every block, is a step from the
     proof before, so the proof states where the chain began and how far
     it has come with its last leaf in. The set is the names of a wrap of
     each kind of leaf and a step by each, and of the join: eleven, of the
     thirty-two it has room for (five kinds of leaf, with policies'). Each kind of
     node is named once, and each step kept laid out; every leaf and every node is proven
     in one room, as much as the largest proof wants (a prover's room for
     several shapes, `argument::Prover::with_room`, and the commitment's,
     `commit::Prover::with_room`, each proof in the room's beginning); and
     neither the codeword of a node's programs nor its tree is kept, but
     made again in that room as each proof is opened, which costs 1.2 s a
     block and saves 1.3 GB. Nothing allocates after setup, except as a
     chain begins: its wrap is laid out then, and let go after.*

   *Tested: proofs of several shapes in one room, each as a room of its
   own makes it; a chain of the tests' leaves, wrapped and then stepped by
   each kind, each proof taken from where the chain began to where it has
   come and for nothing else, refused when it begins with a part, when a
   leaf doesn't begin where the chain ends, or when the proof before isn't
   one; and (a slow test) a chain of two blocks, the first a signed
   payment and the reward in two leaves, the second a reward alone, taken
   in with nothing allocated. Measured at the main network's level on 12
   threads, with the root's room and the three parts': the five nodes laid
   out and named in 7.0 s; each block of a reward alone, its leaf and the
   step, proven in 16.8 to 18.3 s, at most 4.7 GB; the step's proof 416
   to 424 KB as counted, checked in 4.2 to 4.9 ms. Brought down from 6.8
   GB: no codeword is kept whole, nor the tree over a program's (each is
   made again as a proof is opened); and a wrap is laid out only as a
   chain begins, and let go after, so only the steps are kept laid out.
   Mutation checks of the chain, the rooms and the node's room: 20, two of
   them of checks that did nothing and are gone, the rest caught, two by
   tests added for it; of the memory brought down, 13, every one caught.*

   *Leaves joined (2026-12-28): the wraps of parts and the join are in the
   set, which changed what a chain's proof states, so a chain made before
   isn't gone on from. Tested: leaves of two kinds, each proven by itself
   and joined two by two, each proof stating where its run begins and ends,
   and what they come to going on by a step or a join; refused, runs that
   don't meet, a join or a wrap not of its name, and a run given as the
   chain's that begins elsewhere; a slow test in which a pool's miner, which
   proves a block's leaves each by itself and joins them, and ours, which
   steps, take turns on one chain, each block taken as any node takes it;
   and the largest block of payments counted out as 1,048 leaves and 11
   rounds. Run once at the main network's rooms and level: a block of three
   leaves, joined in two rounds and to the chain, and a step after it, at
   most 4.93 GB; on the tests' 4 threads a wrap took 13.9 to 14.7 s, a step
   14.3 to 15.2 s and a join 14.1 to 15.5 s.*

   *The names built in (`chained::MAIN`): whoever only checks a chain's
   proof has the set's eleven names, and room for checking a node's proof
   (`chained::Checking`), made in 1 ms at the main network's level: no
   node is laid out. A slow test lays the main network's nodes out (6 s,
   at most 1 GB) and holds the names to what that makes, so a change to a
   circuit or a node fails it until the names are changed too. Tested
   besides: a chain's proofs, taken by whoever only checks as by the
   prover, with nothing allocated; and the names in another order are
   another set, whose proofs aren't taken.*

   *The proof's bytes (`proven`): as the reference writes a proof, each
   thing after another, a number its lowest byte first, a count in four
   bytes before each run and a byte for whether an optional part is
   there; a chain's proof is its name and then the proof. It's read into
   room for a proof of its shape, which never grows: bytes that say a
   part is there where the shape has none, or a run longer than the room
   has, are no proof, so nothing allocates as one is written or read;
   that every run is as long as it should be is the verifier's to find,
   as of any proof. Whoever only checks reads a chain's proof received
   into room of their own (`chained::Checking::received`), and a step may
   be taken from it. Tested: proofs of every shape here read as they were
   written; bytes cut short anywhere or with one more, a count of other
   parts or more than the room has, a part the shape doesn't have, and a
   room of another shape, all refused; nothing allocated; and a great
   many bytes nearly a proof's, which bring neither the reader nor the
   verifier to a stop and of which none but the very bytes made is taken
   (and a fuzz job of more). At the main network's level: 416,666 to
   424,458 bytes, of at most 630,426 a room may be; read and checked in
   3.8 to 4.3 ms. The room is as long as the longest proof may be,
   however the queries fall, and no longer (`merkle::most_path`, held to
   every set of leaves of small trees): 440,746 bytes at the main
   network's level (`chained::PROOF_MOST`), where a proof is 418,707 on
   average of 60,000 sets of queries drawn at random (2,936 the standard
   deviation, the largest 429,674). Decided with it: no limit on the
   proof of its own, but its shape; 1,575,000 bytes for a block's inputs
   and outputs.*

   *The block's bytes (`block_bytes`): the header, how many positions it
   spends in three bytes and each in six, how many outputs it makes in
   two and each in 56, its operations on names likewise, how many secrets
   it shows in two and each in 32, and the chain's proof, all the rest.
   Nothing else says where a part begins, and a count is in as few bytes as
   hold the most a block may have (262,500 positions, 28,125 outputs, 12,210
   operations, 49,218 secrets): nine bytes, so a block is at most 2,015,991.
   The header's body is the hash of what
   it spends and makes, each a hash of one thing after another, as the
   reference has it; a block's bytes are held to it as they're read, and
   are no block if it isn't theirs, if the positions don't rise, or if
   they're cut short, of more than a body or a proof may be. Tested:
   blocks read as they were written; every way of being no block, the
   most a body may hold and one more; nothing allocated; and bytes nearly
   a block's, none of which brings the reader to a stop.*
9. **Into the node:** mining beside proving, checking blocks, then sync.

   - **Checking a block** (`block_check`) **[agreed]**: the reference's
     checks, but with the statement and the chain's proof before the
     state, since the proof goes from where the chain begins to the
     header's statement and needs nothing of the state. Cheapest first:
     the bytes and the body; the header follows the tip (two hashes);
     the statement is the hash of how far the chain has come with the
     block (one hash); the header's own work (2.4 ms), as a block's proof
     shows the work of the header before it; the chain's proof (4 ms);
     and then the state, whose root is to be the header's, all or
     nothing. A block refused before the state changes nothing. One the
     state refuses after its proof held is a disagreement between the
     node and the proof: refused, and to be logged as an error when the
     node takes blocks, the node going on. A proof is checked once, when its block is taken. Only a
     checked block makes what the state applies (`state::Verified`), but
     for tests and benchmarks. A refusal is a small reason that allocates
     nothing, for the node to log.

     *Done, for a block after the tip (branches come with the block
     store and sync). Tested: blocks taken and applied, the state then
     the header's; every refusal at each step, at its edges; the state
     refusing a block whose checks held, and left as it was; the node's
     own checking of a proof that is none; nothing allocated. The proof
     is given to the check by whoever calls it, so the tests can stand
     in for it; a block with a real proof is checked when mining makes
     one.*

   - **Making a block** (`mine`), as the reference makes one. Its
     header first, with nothing proven: what it spends and makes, and the
     reward, of the new coins and the fees (`block_body`); the state
     after it, from the paths of its changes; and how far the chain has
     come with it. A block's proof is of nothing of its own header but its
     height, so the search for a nonce may go on while the block is
     proven. Then the proof: the block's leaves (`block_proof`), each a
     step of the chain's (`chained`). Then its bytes, which the node
     holds to as any other's. The nonce search is the reference's: each
     try the work in full, with each item made, and no table of items.
   - **The paths of a block's changes** (`StateTree::path`,
     `mine::Paths`): the proof is given the path of each change as the
     state is when it's made. Each is read from the state on disk as it
     is at the tip, a page at a time down the tree, as an output is
     found; and, as the block goes, each change makes right the paths of
     those after it where it's beside them. In room made once, for as
     many changes as the miner makes blocks of.

     *Done, but for the node: tested, a path read from trees of every
     shape is the definition's; the paths through a block of changes in
     an order of their own are the prover's tests'; a header made is of
     a block that `block_check` takes and the state applies as the header
     says; blocks that can't be made are refused; nothing allocates in
     making a header. And, in a slow test, two blocks from where a chain
     begins, the reward alone and then a signed payment of it, made,
     proven, worked, written, and checked by the chain's proof as any
     node checks a block, at the prover's tests' size (22 s).*
   - **The network's beginning** (`genesis`) **[agreed]**: the
     reference's model, in one file: when it began, the first target,
     the first header's miner's bytes and nonce (to be the hash of a
     Bitcoin block new when the network begins), the work, and what the
     first header's work comes to, kept there so no node does it. The
     first header holds the mix its work comes to, so the first block's
     proof shows it as any other header's; it meets no target. Every
     chain's proof begins at how far the chain has come there.
   - **Mining in the node** (unless `--no-mine`; `mining`), for trying it out: a
     miner thread on the prover's threads, making blocks from the
     beginning, each taken as any block is before it's applied. The
     block is proven and then its nonce found, not yet side by side.

     *Done. Run at the main network's level on 12 threads: a block every
     20 s or so, proven in 19 to 20 s, 417 to 419 KB, 4.9 GB at the most,
     and ready to mine 8 s after starting. Tested: the beginning's values
     and what each changes; the address mined to; the loop, three blocks at
     the prover's tests' size, and gone on with after the store is opened
     again (a slow test). The chain is kept in the store (`store`), and
     mining goes on from its tip when the node starts again, its chain's
     proof read back from the tip's block as another node's would be. To
     come: sync, so the chain is shared, and the wallet's address.*

## Settled before launch

What a pool's software can't change after launch, because nodes check it. Each needs
a decision and a test before the network starts:

1. **The list of accepted circuits,** with the wrap and the join for parallel
   proving, and the parts proven before the block is known. Nothing our own miner does
   needs those, so `tests/pool.rs` is what keeps them from being lost.
2. **The circuits themselves,** and what a proof states.
3. **The proof's format and security parameters.**
4. **The SPHINCS+ parameters.**
5. **The proof of work, and the header's layout.**

## To decide

- The exact SPHINCS+ parameters, after the security is worked out.
- How large the miner's table is at first (1 GB in the reference, which marks it as
  open).
- [Proving transactions before the block is known](#proving-transactions-before-the-block-is-known-agreed):
  the design, and its sizes. Adding a size after launch changes the consensus rules.
