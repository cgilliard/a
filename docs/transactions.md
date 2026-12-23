# Transactions: design

Status: draft, 2026-12-22. Implemented as plain code, outside any proof:
`src/transaction.rs`, `src/block_body.rs`, `src/coins.rs` and `src/network.rs`.
Nothing in the node uses it yet.

This covers what an output and a transaction are, how they're signed, and what
has to be proven about them. The proof system itself is in [The proof](proof.md).

**[agreed]** marks what has been settled, **[proposed]** what is put forward
here and still needs a decision.

## Goals

The prototype signed with XMSS: a key could sign 16 times, and signing twice
with the same one-time key could let someone else spend from it. SPHINCS+
replaces it **[agreed]**, which gives two things the prototype didn't have:

1. **Wallets don't track which keys they've used.** A key can sign as often as
   anyone needs, so restoring a wallet from a backup is safe, and so is signing
   a payment again.
2. **Payments aren't interactive.** In the prototype, the two wallets passed a
   file back and forth, or were both online, so the recipient could supply a
   fresh key. Now a sender needs only an address.

## Outputs

An output is 56 bytes **[agreed]**:

| Field | Bytes | |
|---|---|---|
| Address | 32 | The owner's SPHINCS+ public key |
| Value | 8 | |
| Memo | 16 | Whatever the sender puts there |

- **The key isn't hashed.** Bitcoin hashes an elliptic-curve key, which stays
  hidden until the output is spent. Here the key is a random seed and the root of
  a hash tree. It rests on nothing but a hash function already, so another hash
  would add nothing, also against a quantum computer.
- **One address can be paid any number of times.** Change goes back to an address
  of the wallet's.
- **The memo is the sender's [agreed].** Consensus doesn't care what it is: all
  zeros, or anything. An output is told from every other by its position, which an
  input names and which is never used again, so two outputs can be the same, bytes
  and all, and each is spent on its own. Wallets use the memo as they choose: to
  tell which payment answers which request, or to find their outputs again from a
  seed. Our wallet makes it random, which also keeps an old signature from
  spending a payment after a reorg: see [What is signed](#what-is-signed).
- **Anyone can see which outputs have the same address,** and so what an address
  holds. Hashing the key with the memo would have hidden that from those who
  don't know the address, but only until it's first spent from: the transaction
  shows the key. Whoever wants outputs kept apart uses an address for each.

## Paying and being paid

1. The recipient publishes their address, once.
2. The sender picks a memo (ours is random), and makes an output of the address,
   the value and the memo.
3. The recipient's wallet looks for its addresses among the new outputs.
4. To spend one, they sign with its key.

An address needs a checksum when it's written out as text, so that a typing
mistake doesn't lose a payment. That's for the wallet's design.

**A payment can be proven** by pointing at the output: it shows that the address
was paid and how much, not by whom. The payer's signature is only in the
transaction, which isn't kept.

**The memo** is 16 bytes, which the chain doesn't check. Our wallet makes them
random, except for any part the recipient asks for: an exchange might want 4 for
a customer number, leaving 12 random. The random bytes make each output different
from any other, which matters after a reorg: see [What is signed](#what-is-signed).
A memo of zeros, or of anything else, is as good to the chain.

### Addresses of a wallet

**[agreed]** A wallet has up to `--max-addresses` addresses (default 20), numbered
from 0. Each one's key is made from the seed and its number, so the seed alone
gives them all.

- **It gives out no address past the limit,** as a restored wallet wouldn't look
  for it. Whoever raised the limit has to give the same one, or a higher one,
  when restoring. The wallet should say so when it's raised.
- **More than one** is for keeping payments apart, as anyone can see what was
  paid to the same address. Spending outputs of two addresses in one transaction
  shows whoever sees the transaction that they belong together.
- **A service with many customers** can use one address and a customer number in
  the memo. Then all of them can see what the others paid. With an address for
  each customer they can't, but then every address needs its own signature.

### Recovery

A restored wallet makes its addresses from the seed, and looks for them in the
unspent outputs. It needs no old blocks. It gets back its balance, but not its
history: spent outputs are gone from the state. For the same reason it can't tell
which addresses were ever used, so it always looks for all of them.

Nothing is hashed, and all addresses are looked for in one pass. So it takes
about as long as reading the outputs: 10 GB for 180 million. Looking for the
addresses comes to 7 s on top for 20 of them and 15 s for 1,000, on one core
(Ryzen 5 7530U), with the outputs in memory. So the limit could be far higher
than 20. What an address costs then is making its key.

## Transactions

A transaction has **[agreed]**:

| | Each has | Bytes |
|---|---|---|
| Counts | Signers, outputs | 4 + 4 |
| Signers, by key | Public key, how many inputs | 32 + 4 |
| Inputs, by signer and then position | Position, value, memo | 6 + 8 + 16 |
| Outputs | Address, value, memo | 32 + 8 + 16 |
| Signatures, by signer | Signature | 6,208 |

Numbers are little-endian.

**A key signs once, however many of its outputs are spent.** The prototype
needed a signature for each input. An input doesn't repeat the address: that's
the signer's key.

A payment with one input and two outputs is 8,042 bytes.

### Rules

What a block's proof has to show **[agreed]**:

1. Each signature is valid for its key, over the commitment (below).
2. Each input is in the state, at its position, with the signer's
   key as its address, that value and that memo, as the state was before
   the block. So a block can't spend its own outputs.
3. No position is spent twice in a block.
4. No output has a value of 0. **[proposed]**, as in the prototype.
5. The block balances (below).

What a node checks besides before it passes a transaction on **[proposed]**.
Nothing depends on these once it's in a block, so they needn't be proven:

- Signers are in order of their keys, and each one's inputs in order of their
  positions. So there's one way to write a transaction, and nothing in it twice.
- Each signer has an input.
- It has signers or outputs.

### The balance

**[agreed]** Only the block has to balance, as in the prototype:

    all its outputs = all its inputs + the new coins at its height

Exactly, no more and no less, so the number of coins in existence always follows
from the height alone. The sums are made so that they can't overflow.

- **There's no special reward transaction, and no fee field.** What a payment's
  inputs have over its outputs is its fee. Whoever makes the block adds outputs
  that take up the fees and the new coins.
- **A transaction can have no signers and no inputs,** only outputs. A block with
  no payments is one such transaction, with a single output.
- **No single transaction has to balance.** That takes nothing from anyone: each
  signer has signed all the inputs and outputs of theirs.
- **Nodes relay a transaction only if it has an input, and its inputs come to at
  least its outputs.** That's a rule for relaying, not for blocks.
  **[proposed]**
- **The new coins [agreed]:** 1,500 a block for 183,960 blocks (three and a half
  years), 500 for as many again, then 7 for 52,560,000 (a thousand years). That's
  735.84 million in all. A coin is 10^10 units. Block 0 creates none.
- **Block 52,927,920 is the last [agreed].** None after it is valid, and the node
  exits. How long it goes on serving the last blocks to others first is for the
  design of block relay.
- **New outputs can be spent from the next block on,** those of the block's maker
  too. **[proposed]** A reorg can undo any payment, so whoever is paid waits for
  as many blocks as they think it's worth.

### What is signed

**[proposed]** The commitment: a hash that takes in one thing after another.

    c = H3(the network's nonce)
    for each signer:   c = H4(c || public key)
       each input:     c = H5(c || position || value || memo)
    for each output:   c = H6(c || H1(output))

Each `H` is BLAKE3 with a key for that use alone (`src/domain.rs`). `H1` is the output's hash
in the state tree. Each step is a single compression, which is what a proof pays
for. Counts aren't needed: each kind of thing has a hash of its own, so there's
only one list of things that gives a commitment.

- **The network's nonce [agreed]** makes a signature worthless on any other
  network. The main network's will be the hash of a Bitcoin block that is new
  when it starts, which shows that no block was made before; until then, zeros.
  There's a network for development, with its own, and no test network yet.
- **SPHINCS+'s context** says that the signature is for a transaction.

Inputs need both their position and their contents signed:

- **Contents alone aren't enough.** Two outputs can be the same in every byte. A
  signature for one could then be used again to spend the other.
- **A position alone isn't enough.** After a reorg, another output of the same
  key can be there, worth more.

With both, and random bytes in the memo, a signature is good for one payment
received and no other. Without them, a payment of the same value to the same
address could be at that position after a reorg, and be spent by the old
signature.

The cost is that a payment has to be signed again if a reorg moves an output it
spends. Only outputs made in the blocks that were undone can move, and signing
again is always safe with SPHINCS+.

A transaction's ID is its commitment. The signatures aren't in it, so the ID
doesn't change if someone signs again.

## Who can see what

| Who | Sees |
|---|---|
| Anyone with the state | Every unspent output: address, value and memo |
| Anyone who sees a transaction before it's in a block | The keys that sign it, what each spends, and what it pays |
| Anyone with the blocks | Which outputs were spent and made, but not which spent output paid for which new one |

So what an address holds and receives is public. Hiding it would take a new key
for every payment, made with post-quantum encryption: at least 768 more bytes an
output (the ciphertext of ML-KEM-512).

## What it costs

### Size

Signatures aren't in blocks: the proof takes their place, so **a block's size
doesn't change**. They do have to be relayed. The bytes of signatures in a
transaction, by how many inputs share a key:

| Inputs | Prototype | Now |
|---|---|---|
| 1 | 2.3 KB | 6.2 KB |
| 2 | 4.5 KB | 6.2 KB |
| 4 | 9.1 KB | 6.2 KB |
| 200 | 454 KB | 6.2 KB |

About 2.7 inputs a key is where the two are even. A full block of some 13,500
payments with one input each is about 87 MB of transactions, within the 75–150
MB that the [protocol](protocol.md) plans for.

### Proving

Checking a signature takes about 549 compressions on average. An XMSS
signature's chains took the prototype about 570. So:

- **A signature takes about as much proving as the prototype's.** With NIST's
  128s it would have been 2,424, over 4 times as much.
- **Consolidations get much cheaper.** They were the prototype's worst case. 200
  inputs of one key now need 1 signature proven, not 200.
- **Each input still needs its own work:** a compression each for the
  output's hash and the commitment, and the change to the state tree.

## The SPHINCS+ parameters

**[agreed]** Smaller than NIST's: up to 2^30 signatures a key, 6,208 bytes a
signature, and about 549 compressions to check one, where NIST's 128s takes 2,424.
[The proof](proof.md#smaller-sphincs-signatures-agreed) has why, and
[the protocol](protocol.md#our-parameters-and-labels) what each hash takes in.

## Open questions

1. **A limit on a transaction's size,** for relaying it.
2. **The smallest value of an output,** if there is one. Anyone can now pay
   anyone without asking, so also with dust, and each output stays in the state
   until it's spent.
3. **What else a transaction can do.** The prototype also had names, and
   policies (covenants and channels). This design has payments only. Of
   names, if they come: commits and reveals have limits of their own a
   block (one and five, in the prototype); updates and sweeps are what
   count in the limit of a block's bytes, with its inputs and outputs.
