# The key generation ceremony, byte by byte

This document describes the distributed key generation ceremony of the signing engine exactly as it is on the wire and in memory. It is written for a reader with no prior context.

### What the ceremony does

Three parties, numbered 0, 1 and 2, create one ML-DSA-65 key together. Each party creates its own key piece and keeps it. The sum of the three pieces is the private key, and it never exists anywhere. What the parties send each other is commitments, random strings, partial public keys and signatures: no secret value ever leaves a party.

All three parties are required, in the ceremony and for every signature afterwards (three of three).

The ceremony ends for a party in exactly one of three ways: with an accepted key, after the party itself has verified a trial signature made with the new key; with a fault code and no key; or, in one case of the trial signature, with its key piece kept in an unaccepted key, which the code `PQ-DKG-012` reports (see "When the ceremony ends differently at the three parties"). Any fault ends the ceremony for the party that sees it. A ceremony has no retry inside it: the caller starts a new one with a new ceremony identifier.

Each party accepts the key by itself. No message of the ceremony tells a party that the two others accepted too. **A public key must not be used, and nothing must be bound to it, before the results of all three parties have been compared.**

### Inputs of party i

- `cid`: a 32-byte ceremony identifier, given by the caller. A new ceremony needs a new one.
- `group`: the caller's group label, 1 to 64 bytes, UTF-8.
- `lpk_0`, `lpk_1`, `lpk_2`: the long-term transcript public keys of the three parties, in party order. Each is an ML-DSA-65 public key of 1,952 bytes.
- Its own long-term transcript private key, as a signer of the Go standard library package `crypto/mldsa`.
- A randomness reader.

The long-term transcript signature is an ML-DSA-65 signature of 3,309 bytes made by the standard library with the context string `AER-G101-DKG`, randomized. It is verified by the standard library with the same context string.

### The hash H

Every hash of the ceremony is one function:

`H(label, n, part_1, ..., part_k)` is the first `n` bytes of SHAKE-256 over the concatenation of:

- one byte holding the length of `label`;
- the bytes of `label` (ASCII);
- then, for each part in order: four bytes holding its length as an unsigned big-endian integer, followed by its bytes.

A party number given as a part is one byte.

The labels:

| Label | Used for |
|---|---|
| `AER-G101-DKG-CTX-V1` | the ceremony context |
| `AER-G101-DKG-COMMIT-R-V1` | the commitment to a random string |
| `AER-G101-DKG-RHO-V1` | the public matrix seed |
| `AER-G101-DKG-KEYGEN-V1` | the seed of a key piece |
| `AER-G101-DKG-COMMIT-T-V1` | the commitment to a partial public key |
| `AER-G101-DKG-TRANSCRIPT-V1` | the message signed with a long-term key |
| `AER-G101-DKG-TRIAL-V1` | the message of the trial signature |

### The ceremony context

`ctx64 = H("AER-G101-DKG-CTX-V1", 64, cid, group, lpk_0, lpk_1, lpk_2)`

Every later hash of the ceremony takes `ctx64` as its first part. Two ceremonies that differ in the identifier, the group label, a long-term key or the order of the long-term keys have different contexts.

### The envelope

Every message between parties is one envelope:

| Bytes | Content |
|---|---|
| 4 | ASCII `G101` |
| 1 | envelope version, value 1 |
| 1 | kind: 1 = ceremony, 2 = signing |
| 32 | session identifier: `cid` for a ceremony |
| 4 | attempt number, unsigned big-endian |
| 1 | round number |
| 1 | sender party number |
| 4 | payload length, unsigned big-endian |
| | payload |

The header is 48 bytes. In rounds 1 to 4 of the ceremony the kind is 1, the attempt number is 0 and the round number is 1 to 4. The messages of the trial signature have kind 1, the session identifier `cid`, an attempt number that starts at 1, and the round number of the signing round, 1 to 3.

A party never takes its own message from the network: it keeps its own value when it makes it.

In rounds 1 to 4 a party ends the ceremony when it is given an envelope whose magic, version, kind, session identifier, attempt, round, sender or length is not exactly what it expects at that moment (`PQ-DKG-001`), or a second message from the same sender for the same round (`PQ-DKG-011`). A payload must have exactly the fixed length of its round. Refusing an envelope never panics.

### Round 1. Commit to randomness

Party i reads from its randomness reader, in this order:

- `k_i`, 32 bytes. Private. Never sent.
- `r_i`, 32 bytes.

It computes `c_i = H("AER-G101-DKG-COMMIT-R-V1", 32, ctx64, i, r_i)` and broadcasts the payload `c_i`, 32 bytes.

If the reader fails: `PQ-DKG-007`.

### Round 2. Reveal randomness

Having all three round 1 payloads, party i broadcasts the payload `r_i`, 32 bytes.

### Round 3. Derive the piece, commit to the partial public key

Having all three round 2 payloads, party i:

1. Checks for every j, its own included, that `c_j == H("AER-G101-DKG-COMMIT-R-V1", 32, ctx64, j, r_j)`. A mismatch is `PQ-DKG-003` naming j. The commitment binds the party number: a party that copies another party's `c` and `r` is caught here.
2. Sets `R = r_0 ‖ r_1 ‖ r_2`, 96 bytes.
3. Sets `rho = H("AER-G101-DKG-RHO-V1", 32, ctx64, R)`. This is the seed of the public matrix A of ML-DSA.
4. Sets `seed_i = H("AER-G101-DKG-KEYGEN-V1", 64, ctx64, i, k_i, R)`.
5. Derives its key piece from `seed_i`, exactly as the trusted dealer of the adopted code derives a piece from a 64-byte seed: the vectors s1 (5 polynomials) and s2 (6 polynomials) with coefficients of absolute value at most 4. Then it overwrites `seed_i` and `k_i` with zeros.
6. Computes its partial public key `t_i = A·s1 + s2` for its own piece, with every coefficient reduced to the range 0 to q−1, where q = 8380417, and packs it: 6 polynomials of 256 coefficients, 23 bits each, 736 bytes per polynomial, 4,416 bytes.
7. Computes `d_i = H("AER-G101-DKG-COMMIT-T-V1", 32, ctx64, i, t_i)` and broadcasts the payload `d_i`, 32 bytes.

### Round 4. Reveal the partial public key, sign the transcript

Having all three round 3 payloads, party i:

1. Sets `transcript = ctx64 ‖ c_0 ‖ c_1 ‖ c_2 ‖ r_0 ‖ r_1 ‖ r_2 ‖ d_0 ‖ d_1 ‖ d_2`: 64 + 288 = 352 bytes.
2. Sets `m_i = H("AER-G101-DKG-TRANSCRIPT-V1", 64, transcript, i, t_i)`.
3. Sets `s_i` to the long-term transcript signature over `m_i`.
4. Broadcasts the payload `t_i ‖ s_i`: 4,416 + 3,309 = 7,725 bytes.

If the party's own signer fails or returns a signature of another length, the party ends with `PQ-DKG-005` naming itself.

### Round 5. Aggregate (local)

Having all three round 4 payloads, party i does, for every j, its own included, and in this order:

1. Verifies `s_j` over `H("AER-G101-DKG-TRANSCRIPT-V1", 64, transcript, j, t_j)` under `lpk_j`, where `transcript` is the one party i built from what it received. Failure is `PQ-DKG-005` naming j. A party that sent different values to different parties is caught here: the honest parties then hold different transcripts, and a signature over one does not verify over the other.
2. Checks `d_j == H("AER-G101-DKG-COMMIT-T-V1", 32, ctx64, j, t_j)`. Failure is `PQ-DKG-004` naming j.
3. Unpacks `t_j`. A coefficient greater than or equal to q is `PQ-DKG-006` naming j. Such a value is refused, never reduced.

Then it computes the public key. It sums the three partial public keys coefficient by coefficient modulo q, rounds the sum as ML-DSA does (Power2Round, keeping the high part t1), and packs `rho ‖ t1`: 1,952 bytes. It sets `tr` to SHAKE-256 of those 1,952 bytes, 64 bytes, as ML-DSA does. It builds its private key from `rho`, `tr` and its own piece.

Nothing is sent in round 5.

### Round 6. Trial signature

The three parties sign one fixed message with the new key, with the signing protocol of the engine:

- the message is `H("AER-G101-DKG-TRIAL-V1", 64, ctx64, pk_bytes)`, where `pk_bytes` is the 1,952-byte public key;
- the FIPS 204 context string is `AER-G101-TRIAL`;
- the session identifier is `cid`, and attempts are numbered from 1;
- the attempt ceiling is that of signing, 64.

Every party runs the verification gate itself on the result. Only when the gate accepts does a party mark the key accepted and return it to its caller (`PQ-DKG-000`). If the ceiling is reached, the fault is `PQ-DKG-008` and no key is returned, except in the case below, where it is `PQ-DKG-012`.

Within the trial signature an attempt that is rejected, or that misses a message at the deadline, is followed by the next attempt, as in signing. An envelope that is refused during the trial signature ends the ceremony, as in rounds 1 to 4.

A party that revealed a well-formed partial public key for which it holds no valid piece passes rounds 1 to 5, since nothing in them can show it. It is caught here: no trial attempt gives a signature that verifies, and the ceremony ends with `PQ-DKG-008`.

### When the ceremony ends differently at the three parties

A party accepts when its own gate accepts; nothing is sent after that, and nothing is ever sent twice. So one lost message is enough for the three parties to end differently, with nobody dishonest: party B loses the round 3 message of the trial attempt that gives the signature. Parties A and C have every message, accept the key and go silent. Party B waits, its later attempts get no answer, and it reaches the ceiling without the signature.

With three of three, the key A and C accepted cannot sign without B's piece. So B must not destroy it. The rule:

- A party has **answered** a trial attempt once it has given out its round 3 message of that attempt. Before any party has answered, no trial signature can exist: it needs a response of all three. From the moment a party has answered, the two others may hold a signature it has not seen.
- A party that has answered and then ends without the trial signature, for whatever cause (the ceiling with an attempt that missed a message, a refused envelope, its randomness reader, a cancelled call, a failed transport), ends with **`PQ-DKG-012`**. Its key piece is not overwritten: it is kept in an unaccepted key, which cannot sign. The cause is reported as a checkpoint with its own code, just before the checkpoint `PQ-DKG-012`.
- One end after an answer still destroys the piece: `PQ-DKG-008` when all 64 trial attempts were complete at the party and its own gate rejected every one. The two others were given the same messages and rejected them too.
- A party that has not answered ends as in rounds 1 to 4: with the code of the cause, and its piece overwritten with zeros.

What the caller does with the three results:

1. If all three parties returned a record, and the three records verify for the same public key, the key is accepted by all.
2. If a party ended with `PQ-DKG-012` and another party holds a record, the record's bytes are given to the unaccepted key. It accepts them only if the record verifies as described under "The record", if its ceremony identifier, group label, long-term public keys, commitments, random strings, partial public keys and public key are byte for byte what this party holds from its own ceremony, and if its trial signature passes the verification gate at this party for the public key and trial message this party computed itself. Then the party has seen what it had missed: the unaccepted key gives the accepted key, with the party's own record. A trial signature is public, so it does not matter how the record reaches the party. A record that is refused changes nothing: the piece is kept, and another record can be given.
3. If no party holds a record, no party accepted the key. The unaccepted keys are overwritten with zeros and a new ceremony is started with a new identifier.

The caller does one of the two with every unaccepted key. It has it accept a record, or it overwrites it. An unaccepted key is never simply dropped. Behind that duty the engine keeps a backstop, and only that: an unaccepted key that becomes unreachable without either has its piece overwritten with zeros by a cleanup registered when it was made, at some time after the garbage collector has found it unreachable. The same holds for an accepted key that is dropped without being overwritten. The backstop keeps a forgotten piece from staying in memory; it cannot give back a piece the two other parties were counting on.

What this does not cover: a party that sends its trial response to one party and something else to the other can make one accept and the other reject, in the last attempt even with `PQ-DKG-008`. Such a party is one of the three, and with three of three every piece is needed to sign; robustness against one of the three is not a property of the ceremony. And the kept piece lives in memory only, as every key piece of this version does.

### What a party returns

Exactly one of three things, and never a secret beside an error.

On acceptance: the 1,952-byte public key, its private key object, and the ceremony record.

Without a verdict: an unaccepted key, which holds the piece and cannot sign, and neither a record nor an error. The state machine of the ceremony ends with the code `PQ-DKG-012`; the engine reports that code as a checkpoint and returns the unaccepted key.

On a failure: the fault, and nothing else.

### The record

The record holds public values only. Its binary encoding is the fields below, in this order. Each fixed-length field is raw. The group label is preceded by its length, and the number of trial attempts is a value, each as four bytes, unsigned big-endian.

| Bytes | Field |
|---|---|
| 32 | `cid` |
| 4 + n | `group`: its length n, then its n bytes |
| 3 × 1,952 | `lpk_0`, `lpk_1`, `lpk_2` |
| 3 × 32 | `c_0`, `c_1`, `c_2` |
| 3 × 32 | `r_0`, `r_1`, `r_2` |
| 3 × 32 | `d_0`, `d_1`, `d_2` |
| 3 × 4,416 | `t_0`, `t_1`, `t_2` |
| 3 × 3,309 | `s_0`, `s_1`, `s_2` |
| 1,952 | the public key |
| 3,309 | the trial signature |
| 4 | the number of the trial attempt that gave the signature |

A record can be re-verified from its bytes alone. The verification recomputes `ctx64`, then checks every commitment to a random string, then, for every party and in the order of round 5, the transcript signature, the commitment to the partial public key and the canonical encoding of the partial public key; then it recomputes the public key from the three partial public keys and compares it; then it verifies the trial signature through the verification gate. It returns the fault code of the first check that fails.

That verification takes the ceremony identifier, the group label and the three long-term public keys from the record itself. It shows that the record agrees with itself: that the holders of those three long-term keys ran a ceremony under that identifier and label, and that it gave that public key. It does not show whose keys they are: a record made under any three long-term keys verifies in this form. A second verification takes the expected identifier, group label and long-term public keys from the caller, fails with `PQ-DKG-010` on any difference (naming the party whose long-term key differs), and then verifies as above. A caller that wants to know that its three parties made the key uses the second.

The number of trial attempts is information only. No check covers it beyond its range, 1 to 64.

### Aborts and secrets

Any fault ends the ceremony for that party. On any exit, success or failure, `k_i` and `seed_i` are overwritten with zeros; on failure the key piece is overwritten with zeros too, except when the ceremony ends with `PQ-DKG-012`: then the piece is kept, unaccepted, until the caller has compared the three results, and is overwritten with zeros by the caller if no party accepted. Nothing of an aborted ceremony can be reused: the ceremony object is single-use, and every call on a finished or failed object returns `PQ-DKG-009`.

A missing message in rounds 1 to 4 is not waited for beyond the round timeout the caller gives: the ceremony ends with `PQ-DKG-002`, naming the round and the first missing sender.

### What a fault tells the parties

| Code | Raised in | Names |
|---|---|---|
| `PQ-DKG-001` | any round | the sender of the refused envelope, where it is known |
| `PQ-DKG-002` | rounds 1 to 4 | the round and the first missing sender |
| `PQ-DKG-003` | round 3 | the party whose commitment to its random string does not open |
| `PQ-DKG-004` | round 5 | the party whose commitment to its partial public key does not open |
| `PQ-DKG-005` | round 4 (own signer), round 5 | the party whose transcript signature is invalid |
| `PQ-DKG-006` | round 5 | the party whose partial public key is not canonically encoded |
| `PQ-DKG-007` | round 1, round 6 | nobody: the party's own randomness reader failed |
| `PQ-DKG-008` | round 6 | nobody: it cannot be known which piece is wrong |
| `PQ-DKG-009` | after the end | nobody |
| `PQ-DKG-010` | before round 1; when a record is given to an unaccepted key | the party whose long-term key is wrong, where there is one |
| `PQ-DKG-011` | any round | the sender of the second message |
| `PQ-DKG-012` | round 6, after the party has answered a trial attempt | the party its cause names, where there is one |

A fault is what one party saw. When a party sends different values to the two others, the two honest parties can end with different codes; and a party that has ended sends nothing more, so another honest party can end with `PQ-DKG-002` for a message that the first one no longer sent. In every such case in rounds 1 to 5 no honest party returns a key.

The trial signature is different. There a party returns a key as soon as its own gate accepts, so an honest party can hold an accepted key while another honest party, which lost a message, holds none. That party then holds its piece unaccepted (`PQ-DKG-012`), and the key is not lost: see "When the ceremony ends differently at the three parties". It is why a public key must not be used before the three results have been compared.
