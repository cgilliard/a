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
| Memo | 16 | A number the recipient asked for or the sender chose, or zeros |

- **The key isn't hashed.** Bitcoin hashes an elliptic-curve key, which stays
  hidden until the output is spent. Here the key is a random seed and the root of
  a hash tree. It rests on nothing but a hash function already, so another hash
  would add nothing, also against a quantum computer.
- **One address can be paid any number of times.** Change goes back to an address
  of the wallet's.
- **The memo tells payments apart [agreed].** The sender puts there the number
  the recipient asked for, as an exchange gives each customer a number; or one
  drawn at random, so that whoever looks for the output knows it by that alone.
  Otherwise it's zeros. Consensus doesn't care what it is, or whether it's been used
  before. An output is told from every other by its position, which an input names and
  which is never used again, so two outputs can be the same, bytes and all, and each is
  spent on its own.
- **Anyone can see which outputs have the same address,** and so what an address
  holds. Hashing the key with the memo would have hidden that from those who
  don't know the address, but only until it's first spent from: the transaction
  shows the key. Whoever wants outputs kept apart uses an address for each.

## Paying and being paid

1. The recipient publishes their address, once.
2. The sender makes an output of the address, the value and the memo: what the
   recipient asked for, one of their own, or zeros.
3. The recipient's wallet looks for its addresses among the new outputs.
4. To spend one, they sign with its key.

An address is written as text in bech32m, `tab1…` (BIP 350, as Bitcoin's
taproot addresses are), so that a typing mistake is found rather than paid
to: 62 characters, or the bare 64 digits of base sixteen. The memo is given
apart, on `send`: a number, or `0x` and up to 32 digits of base sixteen. It's on
the chain with its highest byte first, so any 16 bytes typed as 32 digits are those
bytes, in that order. The wallet tells one below 2^64 as a number, and a longer one
by all its digits in base sixteen.

**A payment can be proven** by pointing at the output: it shows that the address
was paid and how much, not by whom. The payer's signature is only in the
transaction, which isn't kept.

**The memo** is 16 bytes **[agreed, 2026-12-31]**, which the chain doesn't check.

- **Handed out:** a recipient like an exchange has one address for all its
  customers, and gives each a number. An address for each would keep them apart
  too, but each would then need its own signature when it's spent: 6,208 bytes to
  relay and pay a fee for, and a signature to prove, against 30 bytes for an
  input. Neither costs the block more, as it holds only the positions spent.
- **Drawn at random:** a service that needs a name for each output draws one, with
  nobody to ask and nothing to keep count of. Two of 2^40 drawn (a million million)
  are the same once in some 560 million million times. Of 4 bytes, two of 77,000
  are as likely the same as not.

It was 4 bytes from 2026-12-26, enough for numbers handed out alone. What the 12
more cost: the state is 10.1 GB at 180 million outputs, where it was 7.9; and a full
block has room for about 10,160 payments of 2.5 inputs and 2.5 outputs, 17 a second,
where it had 12,600 and 21. The most bytes a block may have stayed as it was. The
proof hashes no more: an output and an input are each still within one block of the
hash. (Before that it was 16 bytes as well, random but for a part the recipient asked
for, to keep an old signature from spending another payment after a reorg. That needn't
be kept from happening: see [What is signed](#what-is-signed).)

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
about as long as reading the outputs: 10.1 GB for 180 million. Looking for the
addresses comes to 7 s on top for 20 of them and 15 s for 1,000, on one core
(Ryzen 5 7530U), with the outputs in memory. So the limit could be far higher
than 20. What an address costs then is making its key.

## The wallet

**[built, 2026-12-26]** In the node, as the reference has it, but with no
slates: a payment is made and sent by its payer alone, so there's `send` and
no `pay`, `receive` or `finalize`. `src/wallet.rs`, `src/console.rs`.

- **The seed:** 12 words of BIP 39's English list: 16 bytes of entropy and a
  4-bit check (BLAKE3, not BIP 39's SHA-256). The seed is a hash of the
  entropy and the network's nonce, so one phrase is a wallet of its own on
  each network. Address `n`'s key is made from the seed and `n`.
- **The file,** `wallet.dat` in the data directory: the entropy, plain or
  under a password (scrypt, `log n` 17, `r` 8, `p` 1, which is 128 MiB;
  then ChaCha20-Poly1305), the addresses, what's held and spent, the
  rows of what was paid and sent, and what's in the pool. A check at the end
  finds a damaged one. Written to `wallet.dat.tmp`, synced, then renamed
  over it: at once when the wallet changed, else (only the last block followed) a
  minute at most later.
- **Keys are slow to make:** about 70 ms each in release (20 in 1.4 s), and
  800 ms in a debug build. So the file keeps the addresses, and keys are made only to
  sign, for the addresses signing, or when the wallet or `--max-addresses`
  grows. The password is asked for then, and as the node starts only for
  those two.
- **Who does what:** the [wallet thread](protocol.md#wallet-thread) owns the wallet,
  follows each block taken or undone, and writes its file. A payment is handed to the
  [mempool thread](protocol.md#mempool-thread). The prompt is a thread of its own, on the
  node's terminal: it asks the wallet thread, or the network thread for what's not the
  wallet's; and signs (about 250 ms a signer) and asks for the password itself, so
  neither waits for that. What's asked while a block is applied is answered at once, as of
  the block before it.
- **What's spent:** an output can be spent once it's in a block. The
  fewest outputs that pay it are spent, the largest first, so the rest stay
  spendable while it waits for a block; `send all` to an own address
  gathers them, up to 4,156 of one address at a time, and again for the
  rest. Each key signs once, whatever it spends. Change
  goes to address 0; change below the dust goes to the fee. The fee is the
  pool's floor (`--min-fee`) unless one is given.
- **Replaced by fee:** `bump ROW [FEE]` pays the same with more fee,
  `cancel ROW [FEE]` pays it all back to address 0, each at least the
  pool's rule above the last. Whichever version is mined, the others are
  let go.
- **A reorg:** what the wallet held at or above the block undone goes, and
  what was spent of it there comes back. What it was paid there isn't in its
  history any more, until it's in a block again. What it spent
  is kept for good, for `outputs all`; a restored wallet has none of it, as
  the state doesn't. Its payments undone are
  given to the pool again.
- **The pool lets one go** (expired, or pushed out): the wallet marks it
  dropped, and what it spent can be spent again, or the same sent again
  with `resend ROW`. As the pool isn't saved, the wallet gives the pool what
  it had in it when the node starts.
- **Catching up:** at start, from the blocks kept since the last it followed;
  if those aren't kept (a state was taken, or it's older than the store
  goes back), by reading the whole state, as when restoring. The node does all else
  meanwhile, and the prompt says how far it is: see
  [Wallet thread](protocol.md#wallet-thread).
- **Options:** `--no-wallet`; `--restore` (asks for the 12 words, never
  writes over a wallet); `--password-file`; `--max-addresses` (1 to 10,000);
  what's mined pays address 0, unless `--no-mine`.
- **The prompt's commands:** `help`, `status`, `pool`, `peers [all]` (the
  peer table: each entry's address, why it's there, whether it's active,
  answered or inactive, how long it's been so, when it was last heard
  from, and its round trip; who's banned and for how long; with `all`, the
  address book's other addresses), `address [N]`,
  `balance`, `outputs [all]`, `txs [ROW|pending|all]`, `send AMOUNT|all ADDRESS
  [MEMO] [FEE]`, `bump`, `cancel`, `resend`, `seed`, `password`, and
  `quit` or `exit`, which stops the node at once. A payment
  is asked about, `[y/N]`, before it's signed.
- **The balance:** what can be spent; what's `unconfirmed`, paid to the
  wallet by payments in the pool (others' and its own change), read from
  the pool when asked, as no block has it yet; and what's `locked`, spent by
  its own payments in the pool. `outputs` and `txs` show what the pool's
  payments bring as `pending`, with no position or row until a block has
  them (its own change in `outputs` only, as it isn't a row). `status` says the node is syncing only when
  it's behind by more than the block it's fetching.
- **A new wallet's 12 words** are shown on the terminal once the node is
  ready, and only if stdout is one; never written to a log; `seed` shows them again, with the password. Without a terminal, a new
  wallet has no password, and one that has one needs `--password-file`.
- **Not done:** keys aren't wiped from memory after use. If the node is
  stopped while a password is being typed, the terminal is left not
  echoing (`stty echo` puts it back).

## Transactions

A transaction has **[agreed]**:

| | Each has | Bytes |
|---|---|---|
| Counts | Signers, outputs, operations on names, policies | 4 + 4 + 2 + 2 |
| Signers, by key | Public key, how many inputs, how many names it updates | 32 + 4 + 2 |
| Policies, by address, but one that binds the outputs last | What's shown of it ([Policies](policies.md#the-bytes)) | 148 or more |
| Inputs, by signer, then policy, and then position | Position, value, memo | 6 + 8 + 16 |
| Outputs | Address, value, memo | 32 + 8 + 16 |
| Operations on names: the commit, then reveals by the name's place, then updates by signer or policy and then place | A kind, and what it has ([The operations](#the-operations)) | 33, 165 or 129 |
| Signatures, by signer, then policy and its keys | Signature | 6,208 |

Numbers are little-endian. A policy spends as a signer does **[agreed, 2026-12-28]**: in
the rules below, what's said of a signer is so of a policy, with its address for a key,
and with what its way asks for a signature. Its own rules are in
[Policies](policies.md).

As it's relayed, a stamp may follow it, 48 bytes that are no part of it
**[agreed]**: see [Stamps](stamps.md#whats-sent).

**A key signs once, however many of its outputs are spent.** The prototype
needed a signature for each input. An input doesn't repeat the address: that's
the signer's key.

A payment with one input and two outputs is 6,400 bytes, and 118 of a block's.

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
- Each signer has an input or updates a name, or both: the name's owner
  may have no input. **[agreed 2026-12-27]** A signer's updates are under
  it: the count in its entry says how many of the last operations are its,
  and each is of a name it owns. (Two bytes: a block has room for fewer
  than 2^16 updates, so that's no limit.) So a proof has the owner's key at
  hand as the signer's, as it takes in the update.
- It has signers or outputs.
- **[agreed 2026-12-27]** Its operations on names are in their order, no
  name is revealed or updated twice in it, and it has no more commits or
  reveals than a block may.
- **[agreed 2026-12-26]** At most 128 KiB (64 until 2026-12-28); a fee of at least 25 units a byte
  of the whole transaction; and no output below 160,000 units (dust: about
  what spending it alone costs at that fee). Each node can set its own:
  [the relay rules](protocol.md#the-relay-rules) have them, with Bitcoin's
  beside them.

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
- **A transaction with operations on names spends an input [agreed
  2026-12-27].** That one's for blocks: a transaction is in the chain once,
  as what it spends can be spent once, and one with only operations could
  otherwise be put in a block again, an update undone by its own copy. The
  input pays the fee. Most will have one input, one output for the change,
  and the operation.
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
       each update:    c = H43(c || H(record))
    for each policy:   c = H55[state's number](H54(c || address) || H50(way))
       its inputs and updates, as a signer's
    for each output:   c = H6(c || H1(output))
    the commit:        c = H40(c || commitment)
    each reveal:       c = H42(c || H34(salt || H(record)) || height)

Each `H` is BLAKE3 with a key for that use alone (`src/domain.rs`). `H1` is the output's hash
in the state tree; `H(record)` a record's, the leaf the tree of names has
for it; and `H34(salt || H(record))` the commitment a reveal shows. A
transaction with no operations has the commitment it had before they were
added. **[built, 2026-12-27]** Each kind of operation is taken in by what
it is, not by its bytes, so a proof takes each in as the state has it: an
update's record by the hash its leaf will be, a reveal by the commitment
its slot keeps.
**[agreed 2026-12-27]** One signature for each signer covers all of it, so
a name's owner who also spends signs once. Each step is a single compression, which is what a proof pays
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

With both, a signature spends only an output of that key, that value and that
memo, at that position. After a reorg another output just like it can be at the
position: two payments of the same value and memo to one address, made in the
other order. The old signature then spends that one. That takes nothing from
anyone: the output is the signer's, it's worth the same, and the transaction does
just what was signed.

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

About 2.7 inputs a key is where the two are even. A full block of some 10,800
payments with one input each is about 69 MB of transactions, under the 75–150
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

## Names

**[agreed, 2026-12-27]**, all of it; being built. As the reference has them
(`tmp/z/src/name.rs`, `names.rs`), with four changes: no names under
names, commitments kept apart from the outputs, no sweeps, and an update
signed by its owner as one of the transaction's signers.

### A name and its record

- **A name** is 1 to 32 characters, each `a` to `z`, `0` to `9` or `_`, as
  in the reference. It's held as 32 bytes, zeros after the
  last character.
- **Its record** is 128 bytes, as in the reference:

  | Field | Bytes | |
  |---|---|---|
  | Name | 32 | |
  | Owner | 32 | The key that may change the record: an address |
  | Value | 32 | What the name stands for: to the wallet, the address it's paid at |
  | Data | 32 | The owner's to fill; the chain doesn't look at it |

- **No names under names [agreed].** The reference's (`label@name`) were
  certificates found through its onion routing, which this design doesn't
  have. They're off the chain, so they can come later without a change to
  it.
- **No expiry [agreed].** A name is held until its owner hands it on.

### Where they're kept

**[agreed]** As in the reference: a tree of their own, a name at the place
the first bits of its hash say, the leaf the hash of its record. 127 levels,
where the reference has 128, so that every place and one past the last fit
in 128 bits, as the tree's pages have them. Two names with the same first
127 bits can't both be had, which is as likely as two keys being one.
**[built, 2026-12-27]** `src/name.rs`, `src/names.rs`: on the pages of the
state's file, with the same code as the outputs' tree (`src/state_tree.rs`,
now of any shape). The state a header names takes in this
tree's root beside the outputs'. A state taken at a sync point has the
names with it.

**Commitments are kept apart from the outputs [agreed],** by the height of
their block, as a block has one at the most: in the block's slot. **[built,
2026-12-28]** The slots are a third tree of the same kind, of 16 levels:
65,536, one for each of the last blocks, the slot of the block at height `h`
being `h mod 65,536`. A slot keeps the block's first position and height, its
commitment, and the hash of the secrets shown in it, for
[policies](policies.md#the-slots): 76 bytes, 5 MB in all. (They were 289 slots
of a commitment and its height until policies needed more.) The names' part
of the state is the hash of the two roots.

- **On disk, with the state,** as the outputs and names are: in the state's
  file, read and written with it. 5 MB, whatever the chain's length, so
  it's no matter of memory either way. **[built]** The two roots are on a
  page of their own, which the root record names.
- **Undoing a block** puts back the slot it wrote: that of the block at
  `h − 65,536`, or none; and the commitments it revealed. **[built]** A block's
  undo record names a page of what it did to the names and slots, 145 bytes a
  thing done: a name registered, a record replaced, a slot written where none
  was, or written over.
- **A state taken at a sync point** has the slots with it, as it has the
  names.

### The operations

An operation is an item of a transaction, after its outputs. The
transaction's commitment (see [What is signed](#what-is-signed)) takes in
each, so whoever signs the transaction signs its operations, and pays the
fee for their bytes as for any.

- **Commit:** the hash of a salt and of the record the name is to have.
  Neither shows which name it is. **[agreed]** One a block at the most.
  About 33 bytes: a byte for the kind, and the hash.
- **Reveal:** the record, the salt, and the height of the commitment's
  block. **[agreed]** Five a block at the most. As in the reference
 : from 6 blocks after the commitment's to 288 after. From
  6 and not 1, as a miner who saw the reveal waiting could otherwise commit
  to the name in one block and reveal it in the next, leaving the one it
  saw out of both. The name is registered with the record, and the
  commitment goes. About 165 bytes: the kind, the record,
  the salt and the height in 4.
- **Update:** a new record for a registered name, which may have another
  owner: so a name is handed on. **[agreed]** The name's owner is one of the
  transaction's signers, its signature the one it signs the transaction
  with; the name stands in for an input, so a signer may have no inputs if
  it updates a name. **[agreed]** As many a block as its bytes hold.
  129 bytes: the kind and the record, which has the name.
- **No sweep [agreed].** A commitment not revealed in time does nothing more:
  it stays in its block's slot, which 65,536 blocks on is written over, with
  nobody doing anything. What's lost is the committer's fee.

A block isn't valid if a reveal in it is of a name that's
taken, is out of its window, or doesn't match its commitment; if an update
in it is of a name not registered, or its owner isn't a signer; or if it
has more than one commit or five reveals. Relaying holds them to the same,
so whoever's beaten to a name is refused before a block is.

### What it costs

The limits keep it small. A block's commit and five reveals are about
33 + 5 × 165 ≈ 860 bytes, whatever the block time. At one block every 10
minutes, that's about 124 KB a day,
45 MB a year, of blocks. A name takes a commit, and there's one a block at the most, so the tree
grows by one name a block, over time: five reveals a block let a block take
those of several earlier commits, but no more names than were committed.
That's 144 a day at that rate, 52,560 a year, about 7 MB of records and the
tree's nodes over them. At launch, when many want names, the one commit a
block goes to whoever pays the most for it.

**Updates [agreed]: no count, only fees,** as in the reference. Each is in a
transaction like any other, its fee paid by the byte at the pool's rate,
and miners take it or a payment by the fee a byte, so updates compete with
payments for room and can't crowd out what pays more. As many as pay go:
the only limits are the block's bytes, and the relay's on a transaction
(`--max-tx`). What each costs is about what a payment does: the owner's
signature, 6,208 bytes, is relayed and paid for though it isn't kept in the
block, and the block keeps 129 bytes of it. The fee comes from the
transaction's inputs, the owner's or another signer's.

The proof takes all of it in, as it does payments. **[built, 2026-12-27; in
two leaves since 2026-12-29]** As the reference has them, the operations on
names are in leaves of a block's proof after its first: a leaf is of sixteen
tables at the most, and the first's has fifteen without them. There's a table
for each kind (commit, reveal, update), with the items of a payment. The leaf
after does [what they list](proof.md#proving-transactions-before-the-block-is-known-agreed)
to the trees of names and slots. So a block with any operation on names has
three leaves at the least. A row of an operation:

- **a commit** is after an output; its commitment is put in the block's
  slot, which has none (so it's the block's first);
- **a reveal** is of a commitment of a block 6 to 288 before, one of five
  at the most in the block, after an output; it's taken out of that block's
  slot, whose place is worked out from the height, and the rest of the
  slot stays; the record is put at the name's place, which is empty;
- **an update** is after its signer, or an input or update of theirs; the
  record that was, of the same name, has the signer's key for its owner,
  and the new one takes its place.

The state a header names is `H44(the outputs' root || H38(the names' root ||
the slots' root))`. That a name changes once in a block at the most isn't
in the proof: nodes that check blocks refuse a block with a name twice, as
the reference's do.

### In the wallet

**[agreed and built, 2026-12-27]** `src/wallet.rs` and `src/console.rs`.
Each is a transaction of its own, signed as a payment is (with the
password, if the wallet has one, as for `send`): it spends the wallet's
largest outputs, as few as pay the fee and leave dust, and gives the rest
back to address 0.

- `commit NAME [ADDRESS] [FEE]`: a commitment to the record of `NAME`,
  owned by the wallet's address 0 and standing for `ADDRESS` (address 0 if
  not given). Refused if the name is registered, or the wallet's
  commitment to it is in the state already.
- `reveal NAME [ADDRESS] [FEE]`: the record committed to, revealed. It's
  found by its commitment in the state's slots, which gives its block's
  height, so from 6 blocks after that block, until 288 after. Not by
  itself: the wallet's owner reveals it, any time in the window.
- `update NAME ADDRESS [FEE]`: the wallet's name stands for `ADDRESS`.
- `give NAME ADDRESS [FEE]`: the wallet's name is handed on to `ADDRESS`, to
  own and stand for.
- `names`: the names the wallet's addresses own, and its commitments, with
  when each can be revealed. `name NAME`: any name's record.
- `@NAME` wherever `send` takes an address: the address the name stands
  for, looked up in the node's state.

**The salt** of a commitment is the hash of the wallet's names key and the
name; the names key is the hash of the seed, which is of the phrase. So a
wallet made again from its phrase reveals what it committed to all the
same (with `reveal NAME ADDRESS` if the commitment wasn't to address 0),
whatever its password, which goes into neither. The names key is kept in
`wallet.dat`, so the wallet thread works out commitments without the
password; it shows only the salts, nothing of the keys.

**What the wallet keeps:** the records it's committed to, let go once
revealed (by anyone) or too old to be; and the names its addresses have
owned, from the blocks it follows and, when it reads the state, from all
the names in it. Who owns each now, and what it stands for, is read from
the state when shown.

## Open questions

1. **What else a transaction can do.** The prototype also had policies
   (covenants and channels). This design has payments, and names (see
   [Names](#names)). Policies are agreed and being built: see
   [Policies](policies.md).
