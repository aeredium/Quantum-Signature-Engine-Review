# Quantum Signature Engine Review

**Three parties sign with one quantum-resistant key that none of them holds. The security of that key is now proven, and you can check the proof yourself.**

AEREDIUM has built a signing engine in which three parties produce one quantum-resistant signature, and no party ever holds the key. The signature is a standard ML-DSA-65 signature under FIPS 204, and any standard verifier accepts it. This repository publishes the paper that describes the engine, and the proof of its security. We ask the research community to review both and to tell us, in public, where they are wrong.

The engine is made for AER 360, AEREDIUM's custody platform, which institutions use to move funds. Every movement of money rests on a signature. This engine gives that signature a key that no single party holds and that a quantum computer cannot break. It is of interest to any institution that must move funds.

AEREDIUM operates a Layer 1 blockchain that uses neither proof of stake nor proof of work. It uses proof of attestation: transactions are validated by attested software under a trusted environment, and the state of the ledger is verified by people.

## The proof, published on 14 December 2026

When this paper was first published, the security of the key generation ceremony was an argument. It is now a theorem.

- The key generation ceremony and the signing protocol are proven unforgeable against an adversary that controls two of the three parties, for each of the three parties as the honest one.
- The proof runs to 2,193 theorems. It reduces a forgery to the unforgeability of single-signer ML-DSA-65 and to Module Learning With Errors.
- The proof was written by an artificial intelligence, Claude Fable 5.2, made by Anthropic, working under the direction of the AEREDIUM technical team. The work began on 8 December 2026 with the signing engine, and the proof stood complete on 14 December 2026.
- Three independent proof checkers accept every theorem. None of the three is an artificial intelligence, and none was written by AEREDIUM.
- You need trust neither the author of the proof nor us. The proof is in the folder [proof](proof/). Two commands check it on your own machine.

Appendix A of the paper states the theorem, what it assumes, and how to check it.

## Next: 2 billion signatures

The proof speaks of the scheme. The next step tests the engine as built: 2 billion signatures, each one verified by an independent implementation of the standard.

- Many groups of three parties sign side by side on eight machines. Every signature is made by the full protocol, and no step is skipped.
- The run stops when it has reached 2 billion.
- The counts will be published here when the run ends.

Section 7.4 of the paper describes the run.

## The paper

[A Threshold ML-DSA Signing Engine and a Native Post-Quantum Account for a Layer 1 Blockchain (PDF)](AEREDIUM-Threshold-ML-DSA-Paper.pdf)

The full text also follows on this page.

This is version 1.23 of the paper. Every version stays public in the folder [versions](versions/).

- [Version 1.23, 19 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.23.pdf). The paper on this page.
- [Version 1.22, 17 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.22.pdf).
- [Version 1.21, 17 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.21.pdf).
- [Version 1.2, 16 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.2.pdf).
- [Version 1.11, 16 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.11.pdf).
- [Version 1.1, 14 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.1.pdf).
- [Version 1.0, 11 December 2026](versions/AEREDIUM-Threshold-ML-DSA-Paper-v1.0.pdf).

## How to review

1. Read the paper. Section 10 lists what we believe to be new. Section 11 lists the limits of the work as it stands.
2. Read the statement of the theorem before its proof. A proof is worth what it proves. Appendix A gives the model, the premises and the bound, and its last section lists what a reviewer should read first.
3. Check the proof yourself, with the commands of Appendix A.5.
4. Post your comment, correction or report as an issue in this repository. Give the section, the claim, and your argument.
5. Every issue is answered here, in public.

## The reward

AEREDIUM will pay 10,000 AERX for each vulnerability found in the paper.

- A vulnerability is a weakness in the design that the paper describes, shown by a concrete argument, that would let an adversary do one of four things: forge a signature; learn the key or the key piece of a party; make the engine return as valid a signature that does not verify; or take control of a declared account.
- The limits that the paper itself states, in Sections 6.5, 8.3 and 11 and in A.3 and A.6, are known and are not vulnerabilities for the purpose of the reward.
- The reward goes to the first report of each vulnerability, posted as an issue in this repository.
- The AEREDIUM technical team decides whether a report is a vulnerability, and gives its reasons in the issue.
- The reward is paid in AERX, once AERX is issued, to the wallet that the reporter names. AERX is the utility with which the gas fee is settled on the AEREDIUM blockchain.

Corrections that are not vulnerabilities are just as welcome. An error in a statement, in a measurement, in the theorem of Appendix A or in its formal statement is answered here and credited in the next edition of the paper.

## Status of the work

The engine is built and tested. It is not deployed, and no asset is held under a key it has generated. The proof of its key generation ceremony and of its signing protocol is published here, with the means to check it. The threshold arithmetic that the engine adopts is public and is cited in the paper. The source of the engine is not published with the paper. The review concerns the design as the paper specifies it, and the proof as the folder proof holds it.

## Adopting the signing engine

To adopt the signing engine for the movement of funds, write to AEREDIUM through the [Contact Us page of aeredium.io](https://aeredium.io/contact.html).

The AEREDIUM Technical Team

---

## The paper in full

**A Threshold ML-DSA Signing Engine and a Native Post-Quantum Account for a Layer 1 Blockchain**

Design, hardening and measurement of a three-party engine that produces standard FIPS 204 signatures

**The AEREDIUM Technical Team**

led by Mr Albert Dadon AM, Chief Executive Officer and Chief Technology Officer

Version 1.23, 19 December 2026

### Abstract

> Custody of digital assets rests on signatures, and the signatures in use today rest on problems that a sufficiently large quantum computer would solve. Institutions that hold assets under threshold signatures therefore need a threshold signature that is post-quantum and that verifies under a published standard. This paper reports the construction of such an engine at AEREDIUM, for AER 360, its custody platform, on which institutions move funds. Every movement of funds rests on a signature, and the engine is of use to any institution that must authorise one under a signature that will outlast a quantum computer. Three parties hold one ML-DSA-65 key jointly, no party ever holds the key, and the three together produce a signature of 3,309 bytes that any standard FIPS 204 verifier accepts. The engine builds on the Mithril threshold scheme of Celi, del Pino, Espitau, Niot and Prest. Around that scheme we contribute a key generation ceremony without a dealer, a signing state machine in which no signature can be returned unless an independent implementation of the standard has verified it, a hardening of the scheme's floating-point sampler by routines that are free of secret-dependent branches and identical to the originals bit for bit, and a method for testing that claim on compiled code and by statistical timing. The key generation ceremony and the signing protocol have a proof of unforgeability that was written by an artificial intelligence and is checked, step by step, by three independent proof checkers; the proof and the means to check it are published with this paper. We state exactly which operations have been replaced, how each replacement was tested, and what the tests do not observe. We then describe a native account for a Layer 1 blockchain that is controlled by a classical and a post-quantum signature together, that presents a 20-byte address to existing contracts and is bound to a 32-byte identifier once declared, and we analyse its security bound and its cost. The radius of the masks is wider than in the published scheme, and at that radius the proof keeps the chance of a forgery below one in a trillion for the first 3 billion signatures of a key. A post-quantum signature and public key are about fifty times larger than their classical counterparts and cannot be compressed; we show that a chain whose fee is an administered price per byte, and not the outcome of an auction, can bound the resulting cost by rule. We state what is new, what is adopted and what the proof assumes, and we publish the paper and the proof for open review.

### 1. Introduction

A custodian that moves assets on a blockchain does so with a digital signature. Institutional custody has largely moved from a single signing key to threshold signatures, in which several parties hold pieces of a key and sign together, so that the compromise of one party does not compromise the key. The protocols in production use, among them CGGMP for ECDSA \[5\] and FROST for Schnorr signatures \[6\], are threshold forms of signature schemes whose security rests on the hardness of the discrete logarithm problem on elliptic curves. Shor's algorithm solves that problem on a quantum computer of sufficient size. The date of such a machine is not known. The exposure of long-lived assets to it is nonetheless a present concern for a custodian, because public keys are published on a ledger permanently and a key that controls assets for a decade must resist the attacks of that decade. The engine reported here was built for AER 360, the custody platform of AEREDIUM, on which institutions move funds, and it is of use to any institution that must authorise a movement of funds under a signature that will outlast a quantum computer.

The United States National Institute of Standards and Technology standardised the Module-Lattice-Based Digital Signature Algorithm, ML-DSA, as FIPS 204 in August 2024 \[1\]. A standard single-signer scheme does not by itself serve custody. ML-DSA follows the Fiat-Shamir with aborts paradigm, in which a signer rejects and restarts when a candidate response would leak information about the key, and the decision to abort depends on the very value that must stay hidden until the parties agree. This made a threshold form of ML-DSA an open problem until recently. Celi, del Pino, Espitau, Niot and Prest gave a practical construction, Mithril, whose signatures are accepted by an unmodified ML-DSA verifier \[2, 3, 4\]. Its authors published a proof-of-concept implementation and state that it is not intended for production use \[9\].

This paper reports what it took to carry that scheme from a proof of concept toward an engine that a custodian could depend on, and what we built around it so that an asset on a ledger can in fact be placed under such a signature. Our contributions are the following.

1.  A distributed key generation ceremony for three parties with all three required, in which each party derives its own key piece and no secret value leaves a party. The ceremony ends with a trial signature that every party verifies for itself, and it defines what a party does when a lost message leaves the three parties with different outcomes (Section 4).

2.  A signing state machine that is independent of the transport, in which a signature can leave the engine only after an independent implementation of FIPS 204 has verified that exact signature, and whose every refusal is one of a fixed set of coded faults (Section 5).

3.  A hardening of the floating-point Gaussian sampler of the scheme. Five routines that the sampler applied to secret values are replaced by routines without secret-dependent branches that return, for every input tested, the same result as the routine replaced, bit for bit, and two further operations, the square root and the division, which are single instructions of the processor, are replaced by routines computed with integer arithmetic in a fixed number of steps. We verify the absence of conditional jumps in the compiled code on two processor families and we test for timing dependence statistically (Section 6).

4.  Measurements of correctness for key generation and for signing (Section 7).

5.  A native account for a Layer 1 blockchain that is controlled by a classical threshold signature and a post-quantum threshold signature together, that existing contracts address by 20 bytes, and that is bound to a 32-byte identifier derived from both public keys, with a statement of the security that the 20-byte address does and does not provide (Section 8).

6.  An analysis of the cost of post-quantum authentication data on a ledger, including a measurement showing that such data is incompressible, and of how an administered fee bounds that cost (Section 9).

We do not claim a new signature scheme. The threshold arithmetic is that of Mithril, and the signature is that of the standard. What we report is engineering, and the purpose of reporting it is that it be examined. Section 10 lists what we believe to be new, and Section 11 lists the limits of the work as it stands.

### 2. Background

#### 2.1 ML-DSA

ML-DSA is a lattice-based signature scheme whose security rests on the hardness of the Module Learning With Errors and Module Short Integer Solution problems. A public key consists of a seed rho for a public matrix A and a vector t1 obtained by rounding t = A s1 + s2, where s1 and s2 are secret vectors of polynomials with small coefficients. A signature is a triple of a challenge hash, a response vector z and a hint. At the parameter set ML-DSA-65, which targets security category 3, a public key is 1,952 bytes and a signature is 3,309 bytes. FIPS 204 defines a context string of up to 255 bytes that is bound into every signature and that separates the uses of one key \[1\].

#### 2.2 Threshold ML-DSA

Mithril distributes the ML-DSA signing operation by a secret sharing with short pieces, so that each party can perform the rejection test of the scheme locally on its own response, without a multi-party computation of the abort decision \[2, 3\]. A signing attempt has three rounds: a commitment hash, the commitments, and the responses. Because a local rejection by any one party voids a candidate, the parties run several candidate signatures in parallel within an attempt, which we call slots, and repeat the attempt when no slot succeeds. The scheme is proven unforgeable by its authors in the setting of a trusted dealer who creates and distributes the key pieces. The signatures it produces follow a distribution that differs from that of single-signer ML-DSA and are nonetheless accepted by the standard verifier.

#### 2.3 The setting of this work

AEREDIUM operates a Layer 1 blockchain that uses neither proof of stake nor proof of work. It uses proof of attestation: transactions are validated by attested software under a trusted environment, and the state of the ledger is verified by people after the block. On that ledger and on others, AEREDIUM provides a custody platform in which each asset movement is authorised by a threshold signature, with CGGMP for ECDSA on secp256k1 and FROST for Ed25519. The engine reported here is a third signing engine beside those two. It is built and tested. It is not deployed, and no asset is held under a key it has generated.

### 3. System model and security goals

There are three parties, numbered 0, 1 and 2. All three are required for key generation and for every signature. We chose three of three for the first engine because the custody setting it serves requires the participation of every party and provides availability by other means than a smaller quorum. The consequence is stated plainly: one unavailable party stops signing, and the piece of a missing party cannot be rebuilt from the other two.

Each party holds a long-term ML-DSA-65 key pair used only to sign the transcript of a ceremony, to sign its record of a ceremony and to identify the party to its peers. Each of these uses has a context string of its own, so that a signature made for one use does not verify as one of another. The parties communicate over a transport that is assumed to authenticate the sender of each message and to protect the channel. The engine itself gives ordering and hygiene only, and the transports used for the measurements in this paper are test transports. For parties on different machines a protected channel has been built: TLS 1.3 with a hybrid key exchange, X25519 with ML-KEM-768, in which each party is proven to its peer by its long-term key.

The goals are these. First, secrecy of the key against any two colluding parties: the private key never exists in one place, and nothing a party sends reveals its piece. Second, integrity of output: the engine never returns a value as a signature unless that value verifies under the standard for the given public key, message and context. Third, agreement on failure: every abnormal end is reported as one of a fixed set of codes that name the party at fault where that can be known, and no secret is ever returned beside an error. Fourth, resistance to timing side channels in the routines that handle the secret mask of each attempt. Robustness against a party that refuses to cooperate is not a goal and cannot be one at three of three: any one of the three can prevent a signature at any time.

### 4. Key generation without a dealer

The published implementation of the scheme provides key generation by a trusted dealer. A custody system cannot admit a dealer, since the dealer holds the whole key at the moment of dealing. We therefore implemented a ceremony that follows the distributed key generation which the authors of the scheme outline in an appendix of the full version of their paper, in which each party derives its own piece exactly as the dealer of the adopted code derives one, from a seed that only that party knows. Where the outline is silent we completed it: concrete hash functions with a distinct label each and a ceremony identifier bound into every input, a transcript signed with post-quantum long-term keys, a trial signature as the condition of acceptance, a record that can be verified again, and a rule for outcomes that differ between the parties. In the three-of-three case the private key is the sum of the three pieces, and the public key is obtained from the sum of three partial public keys.

#### 4.1 Notation

H(label, n, x1, ..., xk) denotes the first n bytes of SHAKE-256 over a one-byte length of the label, the label, and each part preceded by its length as four bytes. Each use has its own label. The ceremony context is

> ctx = H("AER-G101-DKG-CTX-V1", 64, cid, group, lpk0, lpk1, lpk2)

where cid is a 32-byte ceremony identifier, group is a label supplied by the caller, and lpk0, lpk1, lpk2 are the long-term public keys of the parties in order. Every later hash takes ctx as its first part, so that two ceremonies that differ in any of these inputs have no hash in common.

#### 4.2 The rounds

1.  Commit to randomness. Party i draws a private 32-byte value k_i, which is never sent, and a 32-byte value r_i, and broadcasts c_i = H(COMMIT-R, 32, ctx, i, r_i).

2.  Reveal randomness. Having all three commitments, party i broadcasts r_i.

3.  Derive the piece. Party i checks every commitment, forms R = r_0 \|\| r_1 \|\| r_2, sets rho = H(RHO, 32, ctx, R) as the seed of the public matrix A, and sets seed_i = H(KEYGEN, 64, ctx, i, k_i, R). It derives its piece (s1_i, s2_i) from seed_i as the dealer of the scheme derives a piece from a seed, erases seed_i and k_i, computes its partial public key t_i = A s1_i + s2_i, and broadcasts d_i = H(COMMIT-T, 32, ctx, i, t_i).

4.  Reveal and sign. Party i forms the transcript of all commitments and revealed values, and broadcasts t_i together with a signature, under its long-term key, over a hash of the transcript, its own number and t_i.

5.  Aggregate. Each party verifies, for every party, the transcript signature against the transcript as it received it, the opening of the commitment d_j, and the canonical encoding of t_j. A coefficient outside the field is refused and never reduced. The party then sums the three partial public keys, applies the rounding of ML-DSA, and obtains the public key (rho, t1).

6.  Trial signature. The three parties sign one fixed message, derived from ctx and the new public key, with the signing protocol of Section 5 under a context string reserved for the trial. A party accepts the key only when it has itself verified the trial signature under the standard.

#### 4.3 Properties

The commit-and-reveal of the random strings fixes the matrix seed before any party can bias it, and binds each commitment to the number of its party, so that a party cannot copy the commitment of another. The commitment to each partial public key is made before any partial public key is revealed, so that no party can choose its own as a function of the others'. The signature over the transcript detects a party that sends different values to different peers: the honest parties then hold different transcripts, and a signature over one does not verify over the other. A party that reveals a well-formed partial public key for which it holds no valid piece passes the first five rounds, since nothing in them can show the defect, and is caught by the trial signature, since no attempt then yields a signature that verifies. What the trial signature shows is that the three pieces sign together. It does not show that each piece is short: a party whose piece is somewhat too large can pass it, at the price of signing that fails more often. The theorem of Appendix A asks nothing of the piece of a corrupted party.

The ceremony produces a record of public values only: the identifier, the label, the long-term keys, every commitment and revealed value, the three transcript signatures, the public key and the trial signature. The record can be verified again from its bytes alone, by anyone, at any later time. A second form of the verification takes the expected identifier, label and long-term keys from the verifier, which is what establishes that a given set of parties, and not merely some set of parties, generated the key.

#### 4.4 Divergent outcomes

The protocol has no acknowledgements, and nothing is sent twice. One lost message in the trial signature can therefore leave two parties with an accepted key and the third without the signature that proves it. At three of three the accepted key cannot sign without the third piece, so the third party must not destroy it. We define a party to have answered a trial attempt once it has released its response for that attempt. A party that has answered and then ends without the trial signature keeps its piece in an unaccepted key, which cannot sign, and reports a dedicated code. The one exception is a party at which every trial attempt was complete and was rejected by its own gate: the two others were given the same messages and rejected them too, and the piece is erased. When it is later given the record of another party, it accepts only if the record is byte for byte consistent with its own view of the ceremony and the trial signature verifies for the public key that it computed itself. A trial signature is public, so the channel by which the record arrives does not matter. If no party holds a record, every unaccepted key is erased and a new ceremony is run.

#### 4.5 The security proof

The unforgeability proof of the scheme's authors is given for a trusted dealer. For distributed key generation their paper gives an outline and no proof. That gap is closed for the ceremony of this section.

We state, in the proof language Lean 4, what must hold for the scheme to stay unforgeable when its key comes from the ceremony, against an adversary that controls two of the three parties. The statement is reduced to the unforgeability of single-signer ML-DSA and to the hardness of Module Learning With Errors, in three steps. The ceremony reduces to a game in which the adversary supplies two arbitrary vectors. That game reduces to one in which the honest party is replaced by a simulator that does not hold its piece. That last game reduces to forging a single-signer signature. Each step is proven, for each of the three parties as the honest one.

The proof was written by an artificial intelligence, Claude Fable 5.2, made by Anthropic, working under the direction of the AEREDIUM technical team. The work began on 8 December 2026 with the signing engine, and the proof stood complete on 14 December 2026, in 2,193 theorems. Every theorem is accepted by three independent proof checkers: the kernel of Lean 4, and the checkers nanoda and con-ron, which are separate programs that check the exported proof again. None of the three is an artificial intelligence and none was written by AEREDIUM. A checker accepts a proof only if every step of it is valid, so the reader need trust neither the author of the proof nor us.

The proof and the scripts that run the three checkers are in the folder proof of the repository of this paper. Appendix A states the theorem and says how to reproduce the check.

### 5. The signing engine

#### 5.1 Attempts and slots

A signing session is a sequence of attempts. In each attempt every party broadcasts a commitment hash of 32 bytes, then its commitments, then its responses. The commitment hash is taken over the hash tr of the public key, then one fixed byte that no message hash of the standard carries in that position, then the number of the party and the commitments, so that the input of a commitment hash is never the input of a message hash. At three of three the adopted parameters give 9 parallel slots, and the payloads of the second and third rounds are 39,744 and 28,800 bytes per party. After the third round each party walks the slots in order. For each slot that passes the three rejection tests of the scheme it builds the candidate signature and submits it to the verification gate described below. The first candidate that the gate accepts is the signature. If none is accepted the attempt is rejected, which is the normal behaviour of a scheme with aborts, and the next attempt starts with fresh randomness. A rejected attempt is the protection of the key at work and not a fault: it costs time and nothing else, and nothing invalid is returned. We measured that about 54 percent of attempts yield a signature. The session ends without a signature after 64 attempts.

#### 5.2 The verification gate

The combination step of the adopted code returns the first slot that passes its own tests without checking the verification equation. A slot in which one party rejected locally must be skipped and not returned. We therefore replaced that step by one that offers each candidate to a callback, and the callback is a gate that requires the signature to have exactly the standard length, the public key to parse as an ML-DSA-65 key, and the signature to verify for the message and context under an implementation of FIPS 204 that has no code in common with the signing implementation. The property we enforce is structural: a signature leaves the signing state machine only inside a value that is constructed in exactly one place, within the callback, after the gate has accepted that very candidate. A test reads the sources and fails if this ceases to hold. The engine therefore has no path by which it could return an invalid signature as valid, whatever the behaviour of the adopted arithmetic.

#### 5.3 Session rules

- The state of an attempt is single-use and remains in memory. The randomness of an attempt is never serialised, written or logged, and it is discarded when the attempt ends for any reason. Two responses from the same randomness would reveal the key piece, and the engine refuses a second use.

- Nothing is retransmitted. A message missing at the deadline of a round fails the attempt, and the next attempt begins.

- An attempt that one party has left is left by all. A party that receives a first-round message for the next attempt abandons the current one at once and joins the next. This is how the parties resynchronise after a lost message without acknowledgements.

- A session advances by one attempt at a time. A message numbered further ahead is refused, so that a single forged message cannot carry a session to its last attempt.

- A session is single-use.

- A round begins only when the round before it is complete. A party sends its commitments only when it holds the commitment hashes of all three parties, and it releases its responses only after it has checked the commitments of every party against that party's commitment hash. On a mismatch it releases nothing, and the attempt fails with a fault.

- A context string longer than the 255 bytes of the standard is refused before the session starts.

#### 5.4 Faults

Every abnormal end, in the ceremony and in signing, is one of a fixed lexicon of codes, each with a defined meaning, cause and remedy, and each naming the party concerned where that can be known. A code is what one party observed. We document the cases in which honest parties necessarily observe different codes, for example when a party sends different values to its two peers, and we show that in every such case before the trial signature no honest party returns a key.

#### 5.5 The radius of the masks

The published scheme draws each mask from a ball of radius 510504 and accepts a response inside a ball of radius 510387. We keep the second and widen the first to 510577.

The reason is one number in the security bound. The rejection test cannot cover a small part of the response distribution, and the bound pays for that part once for every slot of every signing attempt. A wider radius makes that part smaller.

At 510577 it is at most 2^-80, proven by a count in whole numbers. The theorem then keeps the chance of a forgery below one in a trillion for the first 18 billion signing attempts of a key, whoever causes them, which is more than 3 billion signatures when the parties sign honestly. No message, signature or key changes its size.

We thank the reviewer, Mr Ryan Walker, who showed, in the open review, how much the bound depends on this radius.

### 6. Hardening the sampler against timing side channels

#### 6.1 The exposure

In every attempt each party draws a secret mask, adds it to a value that depends on its key piece, and releases the sum only if its norm is small enough. Whoever learns the mask of a released response learns something about the key piece. The scheme draws the mask uniformly from a hyperball, by normalising a vector of Gaussian draws, and the adopted implementation does so in double-precision floating point by the Box-Muller transform \[8\]: for each pair of coordinates it converts two random 64-bit integers to floating point and computes a logarithm, a square root, a cosine and a sine. It then rounds the result. Library implementations of these functions are written for accuracy and speed and choose among code paths according to their argument. If the time taken depends on the secret values, time is a channel through which they can leak.

#### 6.2 Measurement before change

We first measured the code as published, changing no line of it, by fixed-against-random timing with Welch's t-test, the method known as dudect \[7\]. The two classes of inputs are prepared before any timing, the measurements of the two classes are interleaved in an order drawn from a cryptographic random source, the first measurements are discarded as warm-up, and the statistic is computed on the whole sample and again after cropping at the 90th, 95th and 99th percentiles. A result above 4.5 in absolute value is reported as a leak. Two controls decide whether a run counts: a byte comparison that returns at the first difference, which must be reported as a leak, and a constant-time comparison, which must not. If either control gives the other answer the run is void. No measurement is adjusted to obtain a verdict.

On two processor families, the logarithm, the sine and the cosine of the standard library showed a dependence of their time on their input, and on one family the rounding did as well. The sampler as a whole showed a dependence of several microseconds between a fixed and a random seed.

#### 6.3 Replacement in place

We replaced four routines with routines that follow the algorithm of the library routine they replace, with the same floating-point operations in the same order, the same polynomials, the same argument reduction and the same constants, and that differ in one respect: wherever the library routine chooses between paths according to its argument, the replacement computes both and selects by a mask derived arithmetically from the argument. The result is intended to be the same as that of the library for every input in the domain the sampler uses, and Section 6.4 reports the test of that. This matters for correctness as much as for security, because the distribution of the mask is part of the security argument of the scheme, and a routine that returned a slightly different value would sample from a slightly different distribution.

A fifth routine arose from the measurement itself. After the four replacements the sampler still showed a dependence on one processor family and not on the other. We traced it to the conversion of an unsigned 64-bit integer to floating point, for which that family has no single instruction, so that the compiler builds the conversion from the signed one with a branch on the top bit of the operand. The operand is 64 secret bits. We replaced the conversion with a routine that computes both cases and selects by a mask, and we applied the same care to the conversions inside the sine and cosine.

#### 6.4 Evidence

We support the claim that the replacements are equivalent and branch-free by three independent kinds of evidence.

1.  Identity. Each replacement is compared with the routine it replaces on more than 100 million inputs, drawn over the domain and at its edges, and the sampler built with the replacements is compared with the same sampler built with the library routines through 100,000 complete executions, in the default build and in the build without assembly. We observed no mismatch in any bit.

2.  Compiled code. A script disassembles the compiled routines for two processor architectures and counts conditional jumps. It reports none in the five routines on either architecture, and as a control it reports a positive count for the sampler that contains them, which legitimately branches on public loop counters.

3.  Timing. After the replacements the five routines and the sampler as a whole show no evidence of dependence on either processor family at 50,000 measurements per class, in repeated runs, with valid controls.

The timing measurements were taken with the masks drawn at the published radius, 510504. The replacements do not depend on the radius and are unchanged at 510577, where the identity tests and the count of released slots of Section 6.5 were run again and pass.

#### 6.5 What remains, and what has been done

A result of no evidence means that no dependence was found at that number of measurements on that machine. It is not a proof of constant time. The test observes total time only. It does not observe what a process on the same processor could learn from caches or from the branch predictor, nor power or emanations. The sampler remains floating-point code with its algorithm as published. We report four further points in full.

1.  Square root and division. The code measured for Section 7 handed secret values to two instructions of the processor, the square root and the division, in four places. The sampler takes a square root of a secret value for each coordinate pair. It divides once by the norm of the vector of samples. The norm test that decides the release of a response divides secret values. And the logarithm divides once in every call. We thank the reviewer who pointed out, in the open review, that an earlier text of this section omitted the division inside the logarithm. We found no dependence of the time of these instructions on their operands on the two processor families measured. On other processors, chiefly older ones, the time of these two instructions is known to depend on their operands, and the security of the engine must not depend on which processor runs it. Both operations have therefore been replaced, in all four places, by routines computed on the bit pattern with integer arithmetic in a fixed number of steps, identical to the processor's result bit for bit. The inspection of compiled code now counts the instructions that divide or take a square root in the seven hardened routines, the logarithm among them, and requires that the count be zero.

2.  The first uniform number of the sampler. The published implementation converts a 64-bit integer to a number in the interval from 0 to 1 inclusive, and the value 0 would reach the logarithm. Our first correction excluded 0 by drawing the number from 53 bits, which also truncates the Gaussian tail at about 8.6 standard deviations where the published line reaches about 9.4. The difference is minute, and we disclose it because the distribution of the mask is part of the security argument of the scheme. The line has been restored to the published conversion for every input except 0, which is mapped to the smallest value of the published range, so that the distribution is the published one with the single value 0 removed.

3.  The released slots. The time a party takes to compute its responses follows the number of slots in which it releases a response and, to a smaller degree, which slots they are. Both are carried by the response itself, in which an unreleased slot is transmitted as zeros, so that timing adds nothing to what a recipient already reads, and a protected channel hides those bytes from an outside observer and not the time of the response. The scheme is constructed so that the probability of releasing a response depends on the key piece by no more than the small quantity that the proof of Appendix A bounds. A test now checks for the implementation, without a clock, that the slots released do not tell two key pieces apart: for pairs of key pieces it counts, over many fresh draws for each piece, how many slots and which slots are released, and compares the distributions, and the code must pass it before it is run. With the set of released slots held equal, the timing test found no dependence of the time of a response on the key piece in the pairs it compared.

4.  One observation, explained. The logarithm, original and replacement alike, showed a difference of some tens of nanoseconds on one processor family when one particular fixed input was compared with random inputs, and none for another fixed input. The cause is the input. The fixed input was 0.5, a power of two, for which the reduced argument of the logarithm is exactly zero, so that the routine divided zero by two and multiplied by zero throughout, and a processor may take a different time for a zero operand. With an ordinary fixed input, original and replacement alike showed no dependence. The inputs concerned are the exact powers of two, a negligible fraction of the values the sampler passes, and the division is among those replaced under point 1.

### 7. Evaluation

#### 7.1 Setting

The runs of this section were made on one host with an Intel Xeon processor at 2.10 GHz, two cores, running Linux on the amd64 architecture, with the three parties as three separate processes that communicate over TCP on the loopback interface.

#### 7.2 Correctness

In a run of 1,000 messages every signature was produced by the three processes jointly and verified a second time, in a separate process, by the ML-DSA implementation of the Go standard library. For every signature we also confirmed four refusals: with one bit of the message changed, with one bit of the signature changed, with a different context string, and under the public key of a second, independent ceremony. All 1,000 signatures verified and all 4,000 altered cases were refused. Every ceremony record was verified again from its bytes. The same test program runs with injected loss of messages, in which case signatures are still produced and the parties resynchronise as Section 5.3 describes.

#### 7.3 Key generation

- Ceremonies measured: 80, over 40 independent runs. Every one was accepted by all three parties.

- Largest message of the ceremony: 7,725 bytes, the partial public key with the transcript signature.

#### 7.4 The final test: 2 billion signatures

A proof speaks of the scheme. A run speaks of the engine as built. The engine generates 2 billion signatures, and every one of them is verified by an independent implementation of the standard before it is counted.

The run uses eight machines, each of which holds many groups of three parties side by side. Each group generates its own keys by the ceremony of Section 4 and signs with them, independently of the others. Each signature is produced by the full protocol of Section 5 and verified in full. The run stops when it has reached 2 billion.

The run counts every key generated, every attempt, every rejection and every signature. A signature that fails verification is recorded as a fault and fails the run. Its counts will be published in the repository of this paper when it ends. A run of this kind shows that the engine is reliable and that it conforms to the standard at scale. The security of the scheme rests on the theorem of Appendix A.

### 8. A native post-quantum account

A threshold signature is of use to a custodian only if a ledger accepts it as authority over an asset. The accounts of EVM-compatible ledgers are addressed by 20 bytes derived from an ECDSA public key, and every deployed contract assumes that width. One approach is a contract per wallet that verifies a post-quantum signature. At the scale of custody, which may reach a very large number of wallets, that approach places a contract and its storage on the ledger for every wallet. We took a different one: the account is native to the execution layer.

#### 8.1 Identifier and address

A wallet is identified by 32 bytes computed from both of its public keys:

> W = SHA3-256( 0x0E \|\| "AER-QW-ADDR-V1" \|\| algC \|\| algQ \|\| len(pkC) \|\| pkC \|\| len(pkQ) \|\| pkQ )

where pkC is a compressed secp256k1 public key of 33 bytes, pkQ is an ML-DSA-65 public key of 1,952 bytes, each length is written as two bytes with the most significant first, and algC and algQ are one-byte identifiers of the two algorithms, so that a further algorithm can be admitted later without changing any existing identifier. The address that contracts and tokens see is the last 20 bytes of W. Existing contracts therefore hold assets for such an account, pay it and are called by it without modification. What does not carry over is a signature that a contract checks against the address itself, as the permit of a token does: the wallet's own classical key does not recover to this address, so the owner of a wallet authorises by transaction. Section 8.3 states what the ledger does about any other classical key. The ledger stores W against the account, inside the account's own state and covered by the state root, and stores no public key: every transaction carries both keys, and the ledger recomputes W from them. A wallet thus adds one storage slot to the state, the 32 bytes of W under one fixed key, and verification needs nothing but the transaction and that one stored value.

#### 8.2 The transaction

A new transaction type carries the fields of a classical transaction together with the two algorithm identifiers, the two public keys and the two signatures. Both signatures are made over one hash, which binds a fixed label, the chain identifier, the nonce of the account, the transaction fields and W. A signed transaction can therefore not be replayed on another chain, a second time, or under other keys. The post-quantum signature is a pure ML-DSA-65 signature over that hash with a context string reserved for this purpose. The ledger admits the transaction only if both signatures verify. An account that holds an identifier W refuses every classical transaction from then on. For such an account a forger must forge an ECDSA signature and an ML-DSA signature together, under keys whose identifier equals all 32 bytes of W.

#### 8.3 What the 20-byte address does and does not provide

We state the bound precisely, because it is the weakest link of the construction and the reader should not have to find it. Before an account has been declared, the ledger knows it only by 20 bytes. A different pair of keys whose identifier ends in the same 20 bytes could then be declared in its place. Finding such a pair is a preimage search on 160 bits: about 2^160 operations classically, which is the protection of every address of this family today, and about 2^80 sequential evaluations of the hash for a quantum adversary using Grover's algorithm. That is below the strength of ML-DSA-65. After declaration the ledger compares all 32 bytes at every transaction, and a second pair of keys with the same 20 bytes can neither declare nor send a transaction.

The bound does not end at declaration in one respect. A contract knows an account by its 20 bytes. Many contracts accept an owner's authorisation as a classical signature, which they check by calling the recovery function of the ledger and comparing the result with the owner's address. A classical key whose address equalled the 20 bytes of a wallet would be accepted by such a contract as the wallet, with no transaction from the wallet and no comparison of the 32 bytes. Finding such a key is the same search on 160 bits. The ledger therefore closes it. From the height at which these accounts take effect, the recovery function answers as it does for an invalid signature whenever the recovered address belongs to an account that holds an identifier. No contract that calls it can then take a classical key for a declared wallet. The gas of the function and its answers for every other address are unchanged.

Three cases are outside the reach of the ledger, and the bound of the 20-byte address applies to each for the life of a wallet. The first is a contract that verifies a classical signature in its own code, without the recovery function. The second is any system outside the ledger that accepts a classical signature as the word of an address. The third is another ledger, where the same 20 bytes are an ordinary address that the keys of the wallet do not control. An authorisation that a contract accepted before the declaration also stands after it. The custody platform therefore holds no asset of a declared wallet in a contract of the first kind, relies on no system of the second, and gives the address of a wallet out for this ledger only.

The design therefore requires declaration before use. A declaration is a transaction that carries the two public keys and moves nothing; the ledger writes W against the account if the account holds no identifier, has no code and has sent no transaction. The first transaction of the new type from an account writes W as well, if the account holds none. The custody platform is therefore required to declare every wallet at creation, before its address is communicated to anyone, and to give out the address of no undeclared wallet. That rule is the platform's, and it is not part of the execution service whose status Section 8.4 gives. A wallet created by other software that accepts assets before declaring itself has the protection of an ordinary address and no less.

A second consequence of 160 bits is that a party able to perform about 2^80 classical operations could prepare a contract and a wallet of its own that collide on one address. The design excludes the case in both orders of arrival: the creation of a contract is refused at an address that holds an identifier, and a transaction of the new type is refused from an address that holds code, so that no address is a contract and a wallet at the same time. An address at which a contract was created and destroyed within one transaction holds nothing afterwards, and can later be declared as a wallet like any empty address.

We retain the 20-byte address deliberately. It is what lets every deployed contract and token hold assets for these accounts, pay them and be called by them unchanged. Our position is that the ledger keeps a 20-byte address for as long as Ethereum does, and follows when Ethereum lengthens its address. The exception would be the adoption by Ethereum of the scheme described here, under which the 20-byte address is retained and control is bound to the 32-byte identifier.

#### 8.4 Status

The account, the transaction type and both verifications are implemented in the execution service of the ledger, with the post-quantum verification performed by a maintained open-source implementation of ML-DSA and tested against vectors produced by a separate implementation, that of the Go standard library. The change is merged and inactive: it takes effect at a block height that has not been set on any network. The two rules of Section 8.3 that keep contracts and wallets apart, the rule of Section 8.3 on the recovery function, and three further tightenings of the admission path identified in internal review, are merged as well and are inactive in the same way. A human-readable naming layer for the 32-byte identifiers is designed and is outside the scope of this paper.

### 9. The cost of post-quantum authentication

#### 9.1 Sizes

- ML-DSA-65 signature: 3,309 bytes. ECDSA signature on secp256k1: 64 bytes. Ratio: about 52.

- ML-DSA-65 public key: 1,952 bytes. Compressed secp256k1 public key: 33 bytes. Ratio: about 59.

- A transaction of the new type, carrying both keys and both signatures: about 5,400 bytes, against about 110 bytes for a classical transfer.

These sizes are those of the standard and do not depend on the number of parties: a threshold signature is indistinguishable in form from a single-signer one.

#### 9.2 Compression does not help

General-purpose compression is used in the networking of several ledgers. We tested whether it reduces post-quantum authentication data. We applied three compressors, each stronger than the fast compressor commonly used in ledger networking, to a sample of twenty real ML-DSA-65 signatures and public keys, singly and together. Every output was larger than its input: a signature of 3,309 bytes became 3,320 bytes under DEFLATE at its highest setting, and a public key of 1,952 bytes became 1,963. The byte entropy of both was 7.995 bits per byte. This is as theory predicts, since a signature and a public key are computationally indistinguishable from random strings apart from a few padding bytes in the hint of a signature. The cost of this data cannot be engineered away at the level of encoding. It can be reduced only by sending less of it, for example by aggregating many authorisations under one signature where one signer legitimately authorises many transfers, or by pricing it differently.

#### 9.3 An administered fee bounds the cost

On most public ledgers the fee of a transaction is set by a market for scarce block space, so that the cost of a given number of bytes varies with demand and cannot be known in advance. The ledger considered here sets its fee by a published rule: every transaction pays for the data it carries at a published price per megabyte, USD 60 at the time of writing, settled in the ledger's utility token. The price does not move with congestion. Under that rule a classical transfer costs about USD 0.007 and a transaction of the new type about USD 0.33.

Two consequences follow. The first is predictability: an institution can know the cost of a post-quantum payment before it commits to one, at any level of activity on the ledger. The second is that the cost is a matter of rule and can be bounded by rule. Because the fee is computed by the protocol from the encoded size, the rate applied to authentication data, the public keys and signatures, is a parameter that the protocol can set separately from the rate for other data, as some ledgers already do for witness data. As an illustration, with authentication data counted at one quarter of the general rate a transaction of the new type would cost about USD 0.084, and at one tenth about USD 0.036. The storage and bandwidth that the data consumes are unchanged by such a rate, and the choice of rate is a question of policy that weighs the cost to nodes against the public interest in the adoption of post-quantum authentication. We present the mechanism and do not prescribe the rate.

### 10. What is new

We separate what we adopted from what we contribute. The signature scheme is ML-DSA \[1\]. The threshold arithmetic and its security proof are those of Mithril \[2, 3\], whose authors also describe distributed key generation in their work. To our knowledge the following are new in the form reported here, and we would be grateful to be corrected where prior work exists.

1.  A proof, checked by machine, that the threshold scheme remains unforgeable when its key is generated without a dealer by the ceremony of Section 4, for three parties with all three required, at the parameters of ML-DSA-65. The proof covers an adversary whose two vectors need not come from short pieces, and the nine parallel slots of the scheme as built. It was written by an artificial intelligence and is checked by three independent proof checkers. To our knowledge no proof of the distributed key generation of this scheme existed before, on paper or by machine.

2.  A complete specification and implementation, byte by byte, of the key generation ceremony that the authors of the scheme outline, for the three-of-three case, with the elements the outline leaves open: commitments bound to party and context, a transcript signed with post-quantum keys, a trial signature as the condition of acceptance, a publicly verifiable record, and a defined recovery from divergent outcomes without retransmission.

3.  The construction by which an engine built on proof-of-concept arithmetic cannot emit an invalid signature: every candidate is verified by an independent implementation of the standard inside the only code path that can construct a returned signature.

4.  Branch-free replacements for the floating-point logarithm, sine, cosine, rounding and unsigned integer conversion used by the Gaussian sampler of the scheme, found identical bit for bit to the library routines on every input tested over the sampler's domain, and fixed-step integer replacements for the square root and the division, together with the finding that the integer conversion is itself a secret-dependent branch on one common processor family.

5.  A method of evidence for such replacements that combines large-scale identity testing, inspection of compiled code on two architectures, and controlled statistical timing, with each kind of evidence reported for what it does and does not establish.

6.  A native ledger account under hybrid classical and post-quantum control that preserves the 20-byte address expected by deployed contracts while binding control, from declaration onward, to a 32-byte identifier of both public keys, at a state cost of one storage slot per wallet, with an explicit account of the bound that the 20 bytes impose.

7.  The observation that an administered per-byte fee makes the cost of post-quantum authentication predictable and bounded by rule, with measurements of the incompressibility that makes such a rule necessary.

### 11. Limitations and open questions

1.  The threshold arithmetic is adopted from code that its publishers describe as an academic proof of concept. We have changed a small number of lines, each marked and each listed, and added files around it. We have not rewritten it.

2.  The proof of Appendix A is of the ceremony and the signing protocol as specified, in the model of A.2. It takes one bound from the analysis of the scheme's authors as a premise, cited in A.3.

3.  The engine supports exactly three parties with all three required, at one parameter set. A quorum smaller than the number of parties is supported by the scheme and not yet by the engine.

4.  The sampler remains floating-point code. The evidence of Section 6 concerns timing and compiled branches, on two processor families, and no other channel. The replacements of the square root and of the division, the restoration of the first uniform number and the test of the released slots, all described in Section 6.5, are complete.

5.  An account is bound to its 32-byte identifier from its declaration. Before declaration it has the security of a 20-byte address. After declaration that bound still applies in the three cases that Section 8.3 names.

6.  The runs of Section 7 are from one host. Runs across sites, and under concurrent sessions, have not been made.

7.  The engine is a library, and its measurements were taken with test transports. A party program and the protected channel of Section 3 have been built and are not evaluated here. The party software that runs it inside a secure environment, the protection of key pieces at rest and the restoration of a lost piece are designed and are not evaluated here.

8.  The paper has been in open review since 11 December 2026, and the reports of outside readers are received and answered in its repository. The source of the engine and of the native account has not been reviewed by parties outside AEREDIUM.

### 12. Conclusion

A threshold signature that verifies under the post-quantum standard can be built today on published cryptography. The distance between the published scheme and an engine fit for custody lies elsewhere: in key generation without a dealer, in the guarantee that nothing invalid is ever returned, in the timing behaviour of floating-point arithmetic on secret values, and in the ledger's ability to accept the result at a cost that institutions can bear. We have reported our work on each, with its evidence and its limits. The security of key generation without a dealer is no longer an argument: it is a theorem, and its proof is published for anyone to check. We submit it to the judgement of the research community, and we welcome correction.

### Open review

This paper is published for open review at https://github.com/aeredium/Quantum-Signature-Engine-Review. Comments, corrections and reports of weaknesses are received there as issues, in public, and each is answered there. The review concerns the design as this paper specifies it. The threshold arithmetic that the engine adopts is public \[9\]. The proof of Appendix A is published in the folder proof of that repository, with the scripts that check it. The source of the engine and of the execution service of the ledger is not published with this paper.

### Acknowledgements

This paper is better for its open review. We thank the reviewers whose reports changed it.

Ryan Walker, Independent Researcher. Report 12 showed how much the bound depends on the radius of the masks, and led to the wider radius of Section 5.5. Report 6 led us to state the budget of a key in signing attempts. Report 1 showed that the paper described a sampler the signing engine no longer used, and Section 6.5 now describes the engine as built. Reports 2, 3, 4 and 5 corrected statements in Sections 3, 4.3, 6.1, 8.1 and 8.3 and in Appendix A.6.

a3259454. Report 23 showed that the bound of the 20-byte address did not end at declaration where a contract accepts a classical signature, and led to the rule on the recovery function in Section 8.3.

dimshik777. Report 14 led Appendix A.6 to state that the theorem makes no claim about agreement between the honest parties.

kkaryono668-dev. Report 17 led Section 5.3 to state that a context string longer than 255 bytes is refused, and Appendix A.4 to name a quantity that the statement carries without a number.

We also thank everyone who filed a report or asked a question. Each one is answered in public on the review page.

### References

1.  National Institute of Standards and Technology. Module-Lattice-Based Digital Signature Standard. Federal Information Processing Standards Publication 204, August 2024.

2.  S. Celi, R. del Pino, T. Espitau, G. Niot and T. Prest. Efficient Threshold ML-DSA. In 35th USENIX Security Symposium (USENIX Security 26), Baltimore, MD, August 2026, pages 6305-6324.

3.  S. Celi, R. del Pino, T. Espitau, G. Niot and T. Prest. Efficient Threshold ML-DSA. Cryptology ePrint Archive, Paper 2026/013, 2026.

4.  Mithril Team. Mithril: Efficient Threshold ML-DSA from Secret Sharing with Short Shares. Preview write-up in anticipation of a submission to the NIST Threshold Call, version 1.0, January 2026, and presentation at the NIST Multi-Party Threshold Schemes workshop, January 2026.

5.  R. Canetti, R. Gennaro, S. Goldfeder, N. Makriyannis and U. Peled. UC Non-Interactive, Proactive, Threshold ECDSA with Identifiable Aborts. In ACM Conference on Computer and Communications Security (CCS), 2020.

6.  C. Komlo and I. Goldberg. FROST: Flexible Round-Optimized Schnorr Threshold Signatures. In Selected Areas in Cryptography (SAC), 2020.

7.  O. Reparaz, J. Balasch and I. Verbauwhede. Dude, is my code constant time? In Design, Automation and Test in Europe (DATE), 2017.

8.  G. E. P. Box and M. E. Muller. A Note on the Generation of Random Normal Deviates. The Annals of Mathematical Statistics, 29(2), 1958, pages 610-611.

9.  Threshold-ML-DSA. Source code repository of the threshold scheme, https://github.com/Threshold-ML-DSA/Threshold-ML-DSA. The code adopted in this work is that of commit 4b73be5.

### Appendix A. The security of the key generation ceremony: a theorem checked by machine

#### A.1 Status

This appendix states the theorem that the threshold scheme remains unforgeable when its key is generated by the ceremony of Section 4, for three parties with all three required, and says where its proof is and how to check it. The proof is written in the proof language Lean 4. It was written by an artificial intelligence, Claude Fable 5.2, made by Anthropic, working under the direction of the AEREDIUM technical team. The work began on 8 December 2026 and the proof stood complete on 14 December 2026. It is accepted by three independent proof checkers. The hash of the ceremony and the commitment, message and challenge hashes of the scheme are modelled as a random oracle. The other uses of the hash function, among them the expansion of the matrix seed, are fixed functions of the model. Section A.7 lists what a reviewer should read first.

#### A.2 Model and goal

The adversary corrupts two of the three parties before anything begins and controls them fully. The third party is honest. Every message of the honest party is an answer to the adversary, which sees it before it chooses the messages of its own parties, in every round. For its parties it gives any values of the right shape: any commitments, any random strings and any partial public keys, whether or not a short piece stands behind them. It may run any number of ceremonies, under the same or under different identifiers, see the public key of each before the honest party is bound to it, and let any of them fail. It may run any number of signing sessions with the honest party, in any order and at once, on messages of its choice and on context strings of its choice of at most 255 bytes, under the key of any ceremony the honest party has completed, and it may leave an attempt after it has seen the honest commitments. In the model the honest party signs as soon as round 5 of a ceremony has passed and does not wait for the trial signature. The adversary of the model can therefore do everything an adversary of the engine can do, and more.

The adversary wins if it outputs a message, a context string and a signature that the verifier of ML-DSA-65 accepts under a public key that the honest party took from a ceremony, where the honest party never took part in signing that message and context under that key. The trial message of a ceremony counts as signed. The theorem bounds the probability that it wins. Robustness is not claimed: any one party can prevent a key or a signature. With two honest parties a further property arises, that both hold the same key. It is a different property from unforgeability and is not the subject of this theorem.

#### A.3 What the theorem assumes

The theorem reduces a forgery to two problems, each as the model has it: the matrix of the model is expanded from a 32-byte seed by a fixed function, and its key generation draws independently the values that FIPS 204 derives from one seed.

1.  Unforgeability of single-signer ML-DSA-65 for a key given in full and no signing queries.

2.  Module Learning With Errors, for the distribution of a key piece and for the distributions of the masks and of the response of the scheme.

It takes one premise from the analysis of the scheme's authors: their bound on the length of a challenge times a key piece (\[2\], Section 3.4), which for three parties with all three required at ML-DSA-65 is 931.45. The premise enters the bound of A.4 through the term negl.

Everything else, except one quantity of the ceremony that A.4 names, is proven here for a model of ML-DSA-65 with the parameters of the scheme as built: the law of key generation, the entropy of the hashes, the shape of the verifier, the shape and the law of the response, and the rejection bound, which is proven by counting points in whole numbers at the value 2^-80, for the radius of the masks that Section 5.5 gives.

#### A.4 The theorem

For an adversary that runs at most n_c ceremonies, starts at most q_S signing attempts and makes at most q hash queries, with S = 9 q_S the number of slots it can start and q' the hash budget of the simulated game:

    advantage  <=  ceremonyLoss(q, n_c)
       +  n_c * [ hashLoss(S, q')  +  negl
                  +  S * c * ( e_mask + e_resp + 2 eps / (1 - eps) )
                  +  renyi(S) * ( e_nma + e_mlwe + e_mlwe' + q' / 2^512 ) ]

Here ceremonyLoss is the sum of the collision terms of the ceremony's commitments and of one guessing term, which is n_c times q times the largest probability that the partial public key of an honest piece equals a given vector, a probability that the statement carries as a quantity and to which the proof gives no number; hashLoss is the sum of the random-oracle terms of signing; eps is 2^-80; c is (3M - 2) / (M - 1), where M is the ratio of the two point counts of the rejection step and is proven to be at least 2.757, so that c is at most 3.57; renyi is the factor of the underlying analysis; e_mask and e_resp are advantages against Module Learning With Errors for the masks and for the response; e_mlwe and e_mlwe' are advantages against Module Learning With Errors for a key piece; and e_nma is the advantage of a forger against single-signer ML-DSA-65 that is given the key in full and makes no signing query. Every adversary named in a term is a program given in the proof and built from the adversary of the game.

The bound carries a term that is added once for each slot of each signing attempt: c times 2 eps / (1 - eps). Counted over every slot of every attempt that a signature takes, it is below 3 × 10^-22 for one signature. It is below 6 × 10^-23 for one attempt, so that one chance in a trillion is kept for the first 18 billion attempts of a key, and for the first 3 billion signatures when the parties sign honestly.

Each term is a definition of the formal statement, where it is written out in full. The theorem is engine2_target_program, and engine2_target_summary gives the same bound with its terms named.

#### A.5 Where the proof is and how to check it

The folder proof of the repository of this paper holds the statement, the proofs, the list of results and the scripts that check them. To check the proof, install Lean 4 with its installer; the folder pins the public release 4.36.0, which carries the two independent checkers. Then run in that folder:

    bash scripts/check-all.sh
    bash scripts/check-negative.sh

The first builds the proof with the kernel of Lean, exports it, and has nanoda and con-ron check the export. Its last line is PF-CHECK: PASS, and the line before it gives the number of theorems. It permits only the three standard axioms of Lean and fails on any other. The second gives the checkers altered proofs and altered reports, and passes only if each is refused.

#### A.6 What the theorem does not cover

- Corruption of a party during or after the ceremony. The theorem is for corruption fixed in advance.

- Agreement between the honest parties on the outcome of a ceremony. The theorem concerns forgery. Section 4.4 describes what a party does when outcomes differ.

- Composition with other protocols beyond the independence of ceremonies under distinct identifiers.

- The exactness of the implementation. The theorem concerns a model in which the sampler is ideal, drawing the masks uniformly among the points of a fine grid in the ball, and the arithmetic is exact. It does not concern floating-point arithmetic or side channels, which Section 6 addresses separately.

- Any quorum smaller than the number of parties, where key pieces are shared among subsets and the theorem would need each piece to be short, which no trial signature shows.

- The work of the reductions. Each adversary named in the bound is a program given in the proof, and no bound on its running time is proven.

The proof folder lists in full what the model takes from the signing code as given, eighteen points of which none is proven of the code, and everything the model leaves out, in its document docs/statement.md.

#### A.7 What a reviewer should check first

The proofs need not be read to be trusted: the checkers do that. What a reviewer should read is the statement, because a proof is worth what it proves.

1.  That the games of the folder Statement are the ceremony of Section 4 and the signing protocol of Section 5.

2.  That the premises of A.3 are the ones a reader accepts.

3.  That the model of ML-DSA-65 in the folder Engine is the scheme.
