# Policies and payment channels: design

Status: **agreed** and **built**, 2026-12-28, all five steps of the
[order of work](#order-of-work): the rules as plain code
(`src/policy.rs`, `src/transaction.rs`, `src/logic.rs`, `src/block_body.rs`), the slots
(`src/slots.rs`), the proof's tables (`src/items/policies.rs`, `src/locks.rs`), the
pool, relaying and mining (`src/pool.rs`, `src/mining.rs`), and whole channels on the dev
network (`tests/channels.rs`).

A policy lets an output be spent by more than one key's owner alone: by two of three
keys, by whoever shows a secret, or after a time. It's what payment channels are made
of. It comes from the reference (`tmp/z/src/policy.rs`), with
[changes](#what-differs-from-the-reference).

It changes the rules of the chain (the state, the block, the proof), so the chain
starts again with it, and it has to be settled before launch.

**The chain has the conditions and nothing above them [agreed, 2026-12-28].** Opening
and closing channels, keeping their states, watching for cheats and routing payments are
for other wallets, with no change to the chain. What the chain checks can't be added
later without a fork, so all six conditions are in from the start.

## What a policy is

Up to 16 **ways** to spend an output. Whoever spends it uses one way, and shows only
that one. A way has any of these conditions, each at most once, and all of them have
to hold:

| Condition | Holds when | Used for |
|---|---|---|
| Keys | N of up to 32 keys signed the transaction | Shared wallets |
| Secret | The value behind a hash is shown | Payments routed through others, swaps |
| After | The block's height is at least this | Refunds |
| Older | The output is at least this many blocks old, up to 65,535 (455 days) | Time to answer a cheat |
| Outputs | The transaction's first outputs are exactly these | Vaults, a channel's last payment |
| Channel | N of up to 32 keys signed the channel, a state's number and its outputs, and the number is above the way's | Payment channels |

A way with **Channel** has no **Outputs**: its signers choose them.

**A policy is paid like anyone.** The ways are hashed into a tree, and its root is the
output's address: 32 bytes, written `tab1…`. Nobody can tell it from a key's address
until it's spent, and any wallet can pay it.

### The limits

- **32 keys a way [agreed, 2026-12-28].** Signatures like ours can't be joined into
  one, so a channel where everyone signs has as many signatures as members. 32 is the
  most that fits a part of a block's proof without more memory than parts take today.
  (64 would take 1.6 times today's most.)
- **Relaying stops at 20 signatures [agreed, 2026-12-28],** as a transaction may have
  128 KiB. So 11 of 15 is relayed, and up to 20 of 32, and a channel of 19 whose fee
  someone else pays. That's not a rule of the chain, so it can be raised without a fork.
  Until then, a larger one has to go to a miner directly.
- **More members than that** don't have to share a channel's keys. One output can hold
  any number of channels, by ways of **Outputs** that pay to more of them, and that
  nobody signs. And with secrets, people pay each other through channels they aren't in.
- **"Older" isn't how long a channel lasts.** A channel has no end. It's the wait after
  a state is put on the chain, a day or a week as a rule, and none if they agree to
  close.
- **States are numbered in 32 bits,** 4.3 billion. A key's billion signatures run out
  first: 34 years at one a second. Then the members move to new keys, in one
  transaction.

## Spending from one

**A policy stands where a signer does in a transaction.** It shows its way, what the
way asks for, and then its inputs. So a shared wallet with 200 outputs to gather signs
once with each key, not 200 times. A name can be owned by a policy too, and is updated
the same way.

**The transaction's ID covers the policy, the way and the state's number,** so
nobody who passes it on can change them.

**Outputs and Channel hold the transaction to certain outputs.** The policy then has
exactly one input and comes last, and those outputs come first. So a transaction has
one such input at the most. The reference's audit found why that matters: with two, a
thief could pay the outputs once and keep the second input. Here the order alone rules
it out.

**Fees:** an ordinary signer can add an input, and an output for the change. So a
channel's closing pays the fee of the day, not one fixed when it was signed.

### The bytes

What a transaction has of a policy it spends from **[built, 2026-12-28]**. The policies
come after the signers, by address, one that binds the outputs last. The rest of the
transaction is in [Transactions](transactions.md#transactions).

| Field | Bytes | |
|---|---|---|
| What the way has | 1 | 1 for Outputs or 2 for a Channel, and 4 for a Secret |
| Which way it is | 1 | 0 to 15 |
| How many keys have to sign | 1 | |
| How many keys it lists | 1 | |
| After | 4 | 0 for none |
| Older | 2 | 0 for none (1 is the same: all that can be spent is a block old) |
| How many names it updates | 2 | |
| How many inputs it has | 4 | 1 or more; just 1 if it binds outputs |
| Which keys sign | 4 | A bit each, as many as have to |
| The hashes beside the way's path | 4 × 32 | The lowest first |
| The keys | 32 each | |
| The secret | 32 | If the way has one |
| The channel, above, the state's number | 32 + 4 + 4 | If it's a channel's |
| How many outputs it binds, from the first | 2 | If it binds them |

So one by a single key takes 180 bytes, and its signature. Neither the policy's
address nor a secret's hash is there: they're what's shown, hashed. If something shown
is wrong, the address is another, and the outputs spent aren't there.

**Not covered by the ID:** the signatures, which of the keys sign, the way's place in
the tree, and how many outputs a channel's keys signed for. Whoever changes one of
those has a copy that doesn't hold, or that does the same. All else is covered.

### The hashes

Each is BLAKE3 with a key of its own use (`src/domain.rs`), but the secret's:

    keys:      k = zeros; for each key:  k = H52(k || key)
    the way:   H50(k || SHA-256(secret) || the outputs' hash, or the channel
                   || need, after, older, above, what it has: 4 bytes each)
    the tree:  H51(left || right), 4 levels, zeros where there's no way
    outputs:   c = zeros; from the last to the first:  c = H53(H1(output) || c)
    a state:   H57[its number](H56(H3(the network's nonce) || channel) || c)

What a way doesn't have is zeros. The state's number is in the hash's key. The outputs
are hashed from the last, so that a proof going through them from the first holds one
hash: of those still to come.

**A channel is any 32 bytes** its members choose, and never use for another channel of
the same keys: a state signed for one would hold for the other.

**A key listed twice counts twice,** and signs twice. So members can have shares that
aren't equal.

## An output's age, for nothing

"Older" needs to know when an output was made, and outputs don't say. Adding a height
to each would take 4 bytes an output, 720 MB at 180 million.

**It isn't needed.** Outputs get their positions in order, so it's enough to know the
first position of each recent block. An output is at least N blocks old if its position
is below the first one of the block N - 1 back.

### The slots

**[built, 2026-12-28]** (`src/slots.rs`) The state had a slot a block, for
[names' commitments](transactions.md#names): 289 of them, about 10 KB. Now there are
65,536, one for each of the last 455 days' blocks, each with its block's first
position: **5 MB in all, whatever the number of outputs.** An output stays 44 bytes. A
slot is 76: the first position (8), the height (4), the block's commitment to a name
(32) and the hash of its [secrets](#secrets-are-in-the-block) (32). Without secrets it
would be 44, and 2.9 MB in all. Blocks don't have the slots: each node works them out.
An ordinary input is held to such a limit already (the block's own first position), so
its rules hardly change.

- **A block writes its own slot as it begins,** over the one of the block 65,536
  before, so nothing builds up. Its commitment and its secrets go into it as they
  come. After that only a reveal changes it, which takes the commitment out.
- **Undoing a block** puts back what its slot had, and the commitments it revealed.
- **A slot's leaf is two hashes:** of the commitment and the secrets, and then of that
  with the first position and the height. So a row of the proof that changes the first
  two needn't take in all 76 bytes twice.
- **A node that syncs is sent them** as it is the names: a piece of up to 1,024 slots,
  and past that a list and its pieces, each held to the header.

## Secrets are in the block

**Only a way with the Secret condition shows one.** Spending from a shared wallet, or
opening, using and closing a channel between two parties, shows signatures and nothing
else. The Secret is for paying someone through others.

A has a channel with B, and B has one with C. A wants to pay C 10 coins:

1. C makes up a random number of 32 bytes, the secret, and gives A its hash.
2. A pays B 10, for whoever shows the number behind that hash. B pays C 10, for the
   same.
3. C shows B the number and has the 10. Now B has the number too, shows it to A, and
   has its 10 back.

Nobody can cheat, as B is only out of its 10 once it has the number. All of it is
between the parties, with nothing on the chain, as long as they agree.

**If C goes to the chain instead,** C's transaction shows the number, and B has to see
it there. But a block has only the positions spent and the outputs made. If C gives the
transaction straight to a miner, B sees its 10 gone and never learns the number, so it
can't collect from A. The reference has this gap.

So **a block lists the secrets shown in it**, 32 bytes each, counted in its size. Their
hash is in the block's slot, which the proof covers, so a miner can't leave one out.
Nodes keep blocks for 1,008 blocks, a week, so B has to look at least that often. A
block with no such spend lists nothing.

## A channel, from start to finish

Two parties, A and B, with 100 coins between them:

1. **Open.** They pay 100 to a policy of two ways: both keys sign the transaction (to
   close when they agree), or a **Channel** state above 0.
2. **Pay each other.** For each payment they agree on state N and sign it. Nothing goes
   to the chain. State N pays 100 to a policy of its own, of two ways:
   - a **Channel** state above N, at once;
   - after 144 blocks, exactly these **Outputs**: A's share and B's.
3. **Close.** If they agree, one transaction pays both. If one is gone, the other puts
   out the last state, waits the 144 blocks, and takes the shares.
4. **A cheat** puts out an old state. The other has 144 blocks to put the last one in
   its place. Nobody is punished, and a mistake costs only a fee.

**What it takes:** a payment is one signature from each side, 0.25 s and 6.2 KB. Our
keys sign about a billion times, so a channel lasts. Each side keeps the last state's
signatures and 32 bytes for every older state. (Or it keeps nothing of the older ones,
for a second signature a payment. The rules allow either.)

## What it costs

| | |
|---|---|
| An output, a payment | nothing: the same bytes |
| The state | 5 MB more, fixed |
| A block with no policy | the same proof |
| A block with one | one more part to prove, as for names |
| Putting out a channel's last state alone | about 19 KB to relay, three signatures (one for the fee) |

**The proof has room.** Each part of a block's proof is taken in by a step of 524,288
rows. As built:

| Step by | Before | With policies | To spare |
|---|---|---|---|
| The first part, which every block has | 514,536 | 517,396 | 6,892 |
| The general part, with names | 494,216 | 498,400 | 25,888 |
| The new part, for policies | | 510,470 | 13,818 |

**The policies' part has 15 tables** of the 16 a part can have: the ones every part has,
and one each for a way, an output that's held to, a key, and SHA-256.

| Table | Rows | |
|---|---|---|
| A way (`items::policies`) | One a policy that's spent from | 634 rules: the way's hash and its place in the policy, each condition, and the policy's first input |
| An output that's held to | One each | An output's rules, and that it's the next that the way binds |
| A key | One a key a way lists | It's in the list, and signed if it's said to have |
| SHA-256 (`locks`) | 64 a secret | A round of it a row |

**What fits in one:** 12 policies, 64 keys, 32 signatures, 12 signers, 12 inputs besides
the policies' first, 16 outputs held to and 12 others. That's ten closings of a
two-party channel, each with a signer who pays the fee. A block has as many parts as it
needs. A policy of 32 keys that all sign fills one. A transaction with policies begins
in a part of theirs, signers and all, so that no other part is begun for them alone. A
policy that owns a name has the name's change in a general part, after its own.

**A part of policies takes no more memory to prove** than the first part, which every
prover has room for: 26.5 million words in its tables, to 28.9 million. A test holds
every part to that. A block with policies and a name, proven at the main network's full
size, took 4.8 GB at the most. The step for policies is laid out the first time a miner
has one to prove, and keeps about 260 MB from then on.

## What differs from the reference

- **A way has a fixed form,** not a list of conditions. That's one table fewer, and one
  way to write it.
- **A policy signs once for all its inputs,** where the reference's signs for each.
- **An output's age comes from its position,** where the reference keeps a height in
  every output.
- **"Above state N" is part of Channel.** Alone it does nothing, as the spender picks
  the number.
- **The network is part of what a channel's keys sign,** so a signature from a test
  network is worthless on the main one.
- **Secrets are listed in the block.**

## What users have to know

- **A way with only a secret is anyone's** once the secret is seen. It needs a key too.
- **More paid to a policy than its outputs take** goes to whoever makes the
  transaction. A channel or a vault has to be paid the exact amount.

## In the node

**[built, 2026-12-28]** The details are in
[Transactions between nodes](protocol.md#transactions-between-nodes).

- **The pool** takes a transaction only if the next block could have it. One that's held
  stays through a reorg, though the height it waits for may be gone for a while: the
  chain comes back to it, and each block's maker checks again.
- **Sent the moment it's due, it still gets through.** A transaction can reach a node
  before the block it waits for. The node keeps it for that block, and then passes it on.
- **Without a signature it pays as a payment does,** 158,000 units at the least, though
  it's far shorter. A last payment that nobody signs has to leave that much over, or
  have a signer who pays.
- **Mining** proves policies in parts of their own, last in the block.
- **The wallet gets no commands [agreed, 2026-12-28],** as in the reference: channels are
  for wallets built for them. The library makes policies, signs and checks them, so such a
  wallet and our tests use the same code.

## Order of work

1. **The rules as plain code:** policies, the transaction's form and ID, and tests that
   break each rule. **[built, 2026-12-28]** A channel and a routed payment are gone
   through from start to finish in a unit test (`src/policy.rs`), each block held to the
   rules as the block's maker has them and as the proof will.
2. **The slots:** first positions and secrets, in the state, in undoing blocks, in the
   block's bytes, and in sync. **[built, 2026-12-28]** The proof has them too, for the
   blocks there are now: the slot a block writes, and a commit's and a reveal's changes
   of it. 5 MB is too much for one piece, so slots are sent as the names are.
3. **The proof's tables,** held to the plain code, with a cheating prover for each rule.
   **[built, 2026-12-28]** Ways of every kind, and hundreds at random, are given to both:
   the tables take those the plain code does, and no others. A block that spends by each
   kind of way is proven, signatures and all, and its parts taken into a chain's proof.
4. **The pool, relaying and mining. [built, 2026-12-28]** Blocks that pay to a policy and
   spend from it are mined as a node mines, proven, and their proofs checked.
5. **Whole channels on the dev network [built, 2026-12-28]:** see below. These are slow
   tests, with a CI job of their own. The main suite has the unit tests of each step.

## Channels between real nodes

`tests/channels.rs` runs three nodes in a row: Alice's, Bob's and the miner's. Alice's and
Bob's wallets each talk to their own node alone, as a peer does, over UDP. Carol's talks
to the miner's. The channels' rules are all in the test, so it also shows what a wallet
for them needs: the library's policies, transactions and packets, and nothing of the node
but what any peer gets. Four things happen at once, on one chain:

- **Closed by both:** paid in 24 times, back and forth. Only the opening and the closing
  are on the chain.
- **Cheated:** Alice puts out the first state, when it was all hers, and has her node hold
  its settlement ready. Bob's wallet sees the state in a block, and puts the last one in
  its place in time. She loses her fees, and he has all he was paid.
- **Closed by one:** Alice is gone. Bob puts out the last state, and it's settled after
  the wait. Nobody signs that, and it pays its own fee.
- **Routed:** Alice pays Carol through Bob. Most payments go through with nothing on the
  chain. For one, Bob doesn't answer, so Carol takes it on the chain with her secret. Bob
  finds the secret in the block his node was sent, and takes his from Alice with it. One
  is never claimed, and goes back at its height, first to Bob, then to Alice.

At the end each has exactly what they should, to the unit, by the chain as their own node
sent it. The test runs twice: with blocks that aren't proven, and with every block proven,
so that the other two nodes check the policies and signatures of each by its proof alone.

## Decided, 2026-12-28

- **All six conditions,** as primitives only.
- **A secret is hidden by SHA-256,** as in Bitcoin and Lightning, so coins can be swapped
  with theirs with nobody in the middle. A secret is 32 bytes, as Lightning's are. The
  hash is plain SHA-256, with nothing of ours mixed in. Everything else stays BLAKE3.
  The node has SHA-256 already, for the wallet's password (`src/scrypt.rs`).
- **No wallet commands.**
- **Channel simulations are slow tests.**
- **32 keys a way.**
