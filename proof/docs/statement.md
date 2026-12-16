# The statement

This document explains, definition by definition, the formal statement in `Group101Proof/Statement/`. It is written for a reader with no prior context. A definition is a statement and not a result: no definition described here is proven by being written. What is proven about the definitions is said where each is described: the three steps for named programs, and the bound of the target for a model of the signing code whose commitment hash carries a separating byte (`Group101Proof.Engine.engine2_target`), under the assumptions of that model, which the section "What the model takes from the signing code" lists. The statement is a set of definitions in the proof language Lean 4; the three checkers of this repository accept that the definitions are well formed, and that is all they say about them.

Several propositions of the statement are false for artificial schemes when nothing is assumed of the scheme, of the simulator or of the budgets. Each of them therefore names what it assumes, as premises that are themselves definitions of the statement. The section "What each step assumes" lists every one, and section 6 gives each beside the proposition that carries it.

## What is being stated

Three parties hold one ML-DSA-65 signing key together. ML-DSA-65 is the signature of the standard FIPS 204. No party ever holds the key: each holds a piece, and the three sign together. The key is made by a ceremony of the three parties, without a dealer. The signing protocol is a published scheme whose security proof assumes a trusted dealer.

The claim is this: an adversary who controls two of the three parties, in the ceremony and in every signing session, cannot produce a signature that the standard verifier accepts on a message the honest party never took part in signing, except with a probability bounded by a sum of named terms.

## Sources

- **The ceremony specification** is the specification of the ceremony of the signing engine. Its text is in `spec/ceremony.md`.
- **The paper** is "Efficient Threshold ML-DSA", 35th USENIX Security Symposium, 2026, in its full version, which is also report 2026/013 of the Cryptology ePrint Archive. The full version was read whole. Figures, sections, theorems and games are cited by their numbers there. The appendices that matter most here are Appendix A (parameters), Appendix D (key generation without a dealer) and Appendix G (the formal unforgeability theorem, Theorem G.1, and its proof by Games 1 to 13). The paper's text is not kept in this repository.
- **The library** is VCVio, the Lean library for proofs about cryptographic games that this repository builds on.

## How to read the Lean files

- `Statement/Basic.lean`: the parameters, the hash of the ceremony, how probabilities are taken.
- `Statement/Ceremony.lean`: rounds 1 to 5 of the ceremony.
- `Statement/Signing.lean`: the three signing rounds, the slots, the gate, a signing session.
- `Statement/Game.lean`: the adversary, the real game, what a forgery is.
- `Statement/Ideal.lean`: the ideal key generation, the ideal game, the simulated game.
- `Statement/Target.lean`: the terms of the bound, the hypotheses the steps carry, the target, the lemmas.

All names below are in the namespace `Group101Proof.Statement`.

## 1. Parameters and the hash (`Basic.lean`)

**`Party`.** The three parties, numbered 0, 1 and 2. The ceremony specification: "Three parties, numbered 0, 1 and 2".

**`B32`, `B64`.** Strings of 32 and of 64 bytes. The ceremony specification gives every identifier, random string, commitment and matrix seed as 32 bytes, and the context, the seed of a key piece and the hashed transcript as 64 bytes.

**`Scheme`.** One structure that holds everything the statement takes as given. Each field is a parameter. No field is assumed to have any property. The fields are listed under "Every parameter" below.

**`Slot`.** The parallel slots of one signing attempt. The paper, Section 3: "each party i produces K commitments".

**`SchemeComp`.** The computations of ML-DSA and of the threshold scheme: they may sample uniformly and query the scheme's own hash functions.

**`Transcript`.** The ceremony specification, round 4, step 1: "`transcript = ctx64 ‖ c_0 ‖ c_1 ‖ c_2 ‖ r_0 ‖ r_1 ‖ r_2 ‖ d_0 ‖ d_1 ‖ d_2`". The model keeps the ten values apart as fields.

**`HashQuery`, `HashQuery.Out`, `cerSpec`.** The hash H of the ceremony as one oracle. The ceremony specification: "Every hash of the ceremony is one function", `H(label, n, part_1, ..., part_k)`, with seven labels. The model has one kind of input for each label, with the parts that the ceremony specification lists for it, and the output length the ceremony specification gives for it. Inputs under different labels are different inputs by construction, so the labels are kept apart as the ceremony specification keeps them.

**`hashH`, `hCtx`, `hCommitR`, `hRho`, `hKeygen`, `hCommitT`, `hTranscript`, `hTrial`.** One query to H, under each of the seven labels.

**`World`, `worldRuntime`.** The oracles of the real game: uniform sampling, the scheme's own hash functions, and H. Probabilities are taken with every hash a random oracle that starts empty.

**`schemeRuntime`.** How probabilities are taken where there is no ceremony: uniform sampling and the scheme's hash functions as random oracles. It is the setting of the paper's Theorem 3.2, "in the ROM".

**`finMapM`, `firstSomeM`, `allParties`.** Three helpers: do something for every slot; return the first slot that gives a result; run a check for parties 0, 1 and 2.

## 2. The ceremony (`Ceremony.lean`)

Each definition is what one party computes in one round. The same functions serve all three parties.

**`CeremonyInput`.** The ceremony specification, "Inputs of party i": the ceremony identifier `cid`, the group label, and the three long-term public keys in party order.

**`ceremonyContext`.** The ceremony specification: "`ctx64 = H("AER-G101-DKG-CTX-V1", 64, cid, group, lpk_0, lpk_1, lpk_2)`".

**`round1`.** The ceremony specification, round 1: the party reads `k_i` ("Private. Never sent.") and `r_i`, "computes `c_i = H("AER-G101-DKG-COMMIT-R-V1", 32, ctx64, i, r_i)` and broadcasts the payload `c_i`".

**`commitROpens`.** The ceremony specification, round 3, step 1: "Checks for every j, its own included, that `c_j == H("AER-G101-DKG-COMMIT-R-V1", 32, ctx64, j, r_j)`".

**`Round3Out`, `round3`.** The ceremony specification, round 3, steps 1 to 7: the check; "`rho = H("AER-G101-DKG-RHO-V1", 32, ctx64, R)`"; "`seed_i = H("AER-G101-DKG-KEYGEN-V1", 64, ctx64, i, k_i, R)`"; "Derives its key piece from `seed_i`"; "`t_i = A·s1 + s2`"; "`d_i = H("AER-G101-DKG-COMMIT-T-V1", 32, ctx64, i, t_i)`". Round 2 has no function of its own: in it the party sends the `r_i` it drew in round 1.

**`transcriptMessage`, `round4`.** The ceremony specification, round 4: "`m_i = H("AER-G101-DKG-TRANSCRIPT-V1", 64, transcript, i, t_i)`" and "Sets `s_i` to the long-term transcript signature over `m_i`", with the context string `AER-G101-DKG`. This is the transcript signature of round 4.

**`round5`.** The ceremony specification, round 5: for every party j the transcript signature is verified under `lpk_j` and the commitment `d_j` is checked; then the party "sums the three partial public keys coefficient by coefficient modulo q, rounds the sum as ML-DSA does (Power2Round, keeping the high part t1), and packs `rho ‖ t1`". The third check of the ceremony specification, the canonical encoding of `t_j`, cannot fail in the model: a partial public key is a vector modulo q by its type.

**`SigningKey`.** The ceremony specification, round 5: "It builds its private key from `rho`, `tr` and its own piece." The public key is kept beside them for the verification gate.

**`trialMessage`.** The ceremony specification, round 6: "the message is `H("AER-G101-DKG-TRIAL-V1", 64, ctx64, pk_bytes)`".

**`honestCeremony`.** Rounds 1 to 5 run by three honest parties with every message delivered. It shows the ceremony as a protocol of three parties. The security statement does not use it.

### What of the ceremony is not modelled

- **The envelope.** The 48-byte header, its checks, and the rule on a second message from one sender are not modelled. In the model the adversary hands the honest party the values of a round directly.
- **The byte layout.** H takes its parts as values, not as bytes with lengths before them. A partial public key is a vector, not 4,416 bytes. The transcript is ten fields, not 352 bytes.
- **The fault codes.** A failed check gives an empty answer. Which code is raised, which party it names and in which order the checks run are not modelled.
- **Timeouts and missing messages.** The adversary ends a run early by not asking the next query. No clock is modelled.
- **The trial signature as a condition of acceptance, the unaccepted key, and the record.** See "The adversary" below for how round 6 enters.
- **The overwriting of secrets.** The model drops `k_i` from the state after round 3, and no more.

**What ties the model to the bytes, and is not shown here.** That the encoding of a label and its parts into the input of SHAKE-256 is injective, so that different inputs of the model's oracle are different byte strings; that the seven labels cannot collide with each other or with the unlabelled hash inputs of the signing protocol; that packing and unpacking a partial public key are inverse on canonical encodings and that a non-canonical encoding is refused; that the transcript bytes determine the ten fields; that the envelope checks deliver to the state machine exactly one value for each sender and round; and that the fixed functions the model takes as parameters (`expandPiece`, `partialKey`, `publicKey`, `trOf`, the signing algorithms) are what the signing code computes.

## 3. The signing protocol (`Signing.lean`)

**`Round1State`, `signRound1`.** The paper, Figure 6, `ShareSign_1`: "r_i ← χ_r", "w_i := [A I]·r_i", "cmt_i = H_cmt(vk, i, w_i)", for each of the K slots, with one hash over all the slots of the party. The party broadcasts the hash.

**`commitmentsOpen`.** The paper, Figure 6, `ShareSign_3`, line 4: "assert{ ∀ j ∈ act, cmt_j = H_cmt(vk, j, w_j) }".

**`signRound3`.** The paper, Figure 6, `ShareSign_3`: in each slot the sum of the three commitments, the challenge from `tr`, the message and the sum, and the response by rejection sampling. A slot in which the party rejects has no response, and the other slots are answered. Round 2 has no function of its own: the party sends the commitments of round 1.

**`gate`.** Every signature is verified by an independent implementation of FIPS 204 before it is returned. The gate is the standard verifier on the public key, the message and the context string.

**`combineGated`.** The slots are walked in order; a slot with three responses is combined as in the paper's Figure 7 and the candidate goes to the gate; the first candidate the gate accepts is the signature. A slot that does not verify is skipped.

**`honestAttempt`.** One signing attempt by three honest parties. The security statement does not use it.

**`SignQuery`, `SignQuery.Out`, `signSpec`, `SignQuery.refuse`, `SignQuery.startsAttempt`.** What the adversary may ask of the honest party in signing: start a session on a message and a context string; leave the attempt and start the next; give the two other commitment hashes and get the honest commitments; give the two other parties' commitments and get the honest responses slot by slot; give the two other parties' responses and get what the honest party returns.

**`AttemptState`, `Session`, `SignState`, `SignState.init`.** Where the honest party stands in an attempt, the session with its message, context string and attempt number, and all sessions under one key with the list of pairs signed.

**`signImpl`.** The honest party in signing. It answers each round once. A query that does not fit is refused and changes nothing. A session identifier is used once. The pair of a message and a context string is recorded as signed when the session starts.

Three facts of the signing engine are carried as follows. *Every signature is verified before it is returned, and a slot that does not verify is skipped*: `gate` and `combineGated`. *All three parties are required*: every round takes the values of all three parties, the secret of a party in round 3 is its own piece, and a slot is combined only with three responses. *A session is bound to one key, one message and one context string*: the oracle is for one key, and `Session` fixes the message and the context when the session starts.

Two facts of the signing engine are reflected here. The honest party's signing messages depend on the public key only through the 64-byte value `tr`: the commitment hash and the challenge take `tr`, not the public key. The paper writes `H_cmt(vk, i, w_i)` with the whole key `vk`; the engine hashes `tr`, the party number and the commitments. The model follows the engine. Second, the commitment hash and the message hash are one function, so the model gives both the one oracle family `roSpec` and does not give them two independent oracles.

### What of the signing protocol is not modelled

- The arithmetic of the scheme. The algorithms are parameters.
- The payload bytes. A refused slot is an empty slot in the model and all zeros on the wire; both are visible to the adversary.
- The buffering of an envelope that arrives one step early, and the counting of dropped messages.
- The deadline of a round.

## 4. The adversary and the forgery (`Game.lean`)

**`CerQuery`, `CerQuery.Out`, `CerQuery.handle`, `cerQuerySpec`, `CerQuery.refuse`.** What the adversary may ask of the honest party in a ceremony. For each round it gives the messages of its two parties and receives the honest party's next message. A handle, a number the adversary picks, names the ceremony, so that it can run many.

**`CerState`, `CerState.afterRefusal`, `cerStep`.** Where the honest party stands in one ceremony and how it answers. It uses its own values in its own place. The ceremony specification: "A party never takes its own message from the network: it keeps its own value when it makes it." A query that does not fit ends the ceremony for the honest party.

**`keyedSignSpec`, `honestSpec`, `HonestState`, `HonestState.init`, `honestImpl`.** The honest party as a whole: its ceremonies by handle, and its signing sessions under the key of each ceremony. A signing query is answered once the ceremony has passed round 5, and refused before.

**`Adversary`.** Point by point:

- *It corrupts two of the three parties before the ceremony starts.* The adversary names the honest party as a fixed part of itself, before any game step.
- *It sees everything they see.* Every message of the honest party is an answer to a query of the adversary. The adversary may query every hash itself.
- *It speaks for them as it likes.* The values it gives in a query are any values of the right shape: any commitments, any random strings, any partial public keys, any signatures, any long-term public keys for its own parties.
- *It runs any number of signing sessions with the honest party, at once, on messages of its choice.* Sessions are named by identifiers and may be interleaved in any order. The message and the context string are its choice, with no restriction on the context string.
- *It may make any run end early.* It stops asking. It may also leave a signing attempt and start the next.
- It sees which slots the honest party refused, and it decides after it has seen the honest commitments, and so the challenges, whether it lets an attempt be answered.
- It may start many ceremonies, with the same or with different identifiers, under the one long-term key of the honest party. It sees the public key of a ceremony before the honest party is bound to it, and may let a ceremony fail and start another.

**How round 6 enters.** The trial signature is a signing session on the trial message with the trial context string, which the adversary starts like any other. The honest party of the model signs other messages as soon as round 5 has passed and does not wait for a trial signature. The engine's honest party signs nothing else before it has verified a trial signature. The adversary of the model can therefore do everything the adversary of the engine can do, and more. The statement about the model is the stronger one.

**`isForgery`.** A forgery is a signature that the standard verifier of ML-DSA-65 accepts under the public key the honest party took from the ceremony, on a message and context the honest party never took part in signing. The adversary names the ceremony. The honest party took part in signing a pair when a session on it was started under that key. The pair of the trial message and the trial context string always counts as signed, whether or not a session on it was started; this follows the ceremony specification, round 6.

**`realGame`, `realAdvantage`.** The honest party's long-term key pair is generated, the adversary runs, and the game says whether its output is a forgery. The advantage is the probability of a forgery.

**`isCeremonyHash`, `isCeremonyStart`, `isAttemptStart`, `isSchemeHash`, `Adversary.Bounded`.** The resources of an adversary: at most `qH` queries to H, at most `nC` ceremonies started, at most `qS` signing attempts started, and at most `qRO` queries to the hash functions of ML-DSA and of the threshold scheme. The paper's theorem counts the last kind, and its random-oracle terms grow with them.

### What of the adversary is left out, and why

- **Corruption during a run.** The two corrupted parties are fixed before anything starts. The paper's notion and proof are for corruption fixed in advance (Section 2.2 and Definition 2.1). A proof for corruption during a run would need a different technique.
- **Corruption of one party only.** The model has one honest party. With two honest parties the question of agreement arises: do both hold the same key. Agreement rests on the transcript signature and on collision resistance of the hash. It is a different property from unforgeability and has no definition here.
- **The network between honest parties.** With one honest party there is none.
- **Side channels.** The time a computation takes and what else a processor reveals are outside the model.
- **Quantum queries to the hash.** The random oracle answers classical queries.
- **Robustness.** Any one of the three parties can stop a ceremony or a signature. Nothing is claimed about that.

## 5. The ideal key generation (`Ideal.lean`)

**`IdealAdversary`.** The adversary of a world with no ceremony. In a first stage it is given the matrix seed and fixes the partial public keys of its two parties. In a second stage it is given the honest partial public key and the public key, and runs signing sessions.

**`idealKeyGen`.** The honest party's piece is drawn as the dealer of the published scheme draws a piece, and the adversary fixes the partial public keys of its two parties before it sees anything that depends on the honest piece. In order: the matrix seed is drawn uniformly (the paper, Figure 5, line 1); the adversary sees the seed and chooses; then the honest piece is drawn as the dealer draws one (the paper, Figure 5, `RSS`, line 2); then the public key is formed from the sum of the three partial public keys as in round 5 of the ceremony specification.

**What the adversary's partial public keys may be.** Any vectors of the right shape. The type of a partial public key holds every vector of 6 polynomials modulo q. The ideal key generation asks nothing of the adversary's two vectors: no short piece behind them is required, no proof of knowledge, no relation to the matrix. They may depend on the matrix seed. They may not depend on the honest piece, because they are chosen before it is drawn.

**The honest partial public key is handed over in full.** The ceremony publishes each partial public key with all 23 bits of every coefficient, so the low part of the final key, which a FIPS 204 public key leaves out, is public. The ideal adversary is therefore given the honest vector itself, not its rounding.

**`idealGame`, `idealAdvantage`.** The game with the ideal key generation and the honest signer signing with its piece exactly as in the real game.

**`isIdealAttemptStart`, `isIdealSchemeHash`, `isChooseSchemeHash`, `IdealAdversary.Bounded`.** The resources of an ideal adversary: at most `qS` signing attempts started, and at most `qRO` queries to the hash functions of the scheme in its two stages together.

**`SignSimulator`.** A program that stands in for the honest signer. It answers the signing queries and every query to the scheme's hash functions, so that it may choose their answers. By its type it is never given the key piece. It is told the honest party's number, the matrix seed, the honest partial public key and the public key, and nothing else: not the partial public keys of the two other parties. This is what the simulated signer of the paper's Games 7 to 11 uses when all parties are required: the matrix, the partial public key of the secret the honest signer signs with, and the verification key, which that signer holds throughout. The 64-byte value `tr` under the hashes is computed from the public key. The public key itself is needed for the last signing query, in which the honest party combines the three responses and passes the candidate through the gate, both under the public key. A simulator that was told `tr` alone could not answer that query as the honest party does, because `tr` does not determine the public key. The simulator may give a run up: its field `failed` reads its state at the end, and a run in which it says so is lost by the adversary. This is the flag of the paper's Games 2 to 8, which is raised when an answer must be written into a hash at an input that was already asked, or when two answers of a hash collide.

**`SimTrack`, `SimTrack.after`, `SignSimulator.base`, `SignSimulator.tracked`.** The record of sessions started that the simulated game keeps beside the simulator, and the oracles of the simulated game.

**`simGame`, `simAdvantage`.** The ideal game with the honest signer replaced by the simulator. The piece is used to compute the honest partial public key and for nothing else. The adversary wins only in a run the simulator did not give up.

## 6. The terms, the target and the lemmas (`Target.lean`)

The terms are those of the paper's formal theorem, Theorem G.1 of its Appendix G, and of the games of its proof. The paper proves that theorem for a trusted dealer, for one slot in an attempt, and with each hash function a separate random oracle. Section 7 below lists every difference between that setting and this statement.

### What the paper's theorem says

In the paper's letters, for an adversary that makes `Qs` calls to the signing oracles and `Q_Hcmt` and `Q_H` queries to the commitment hash and to the message hash, the advantage is at most the sum of three groups.

- The random-oracle terms: `Qs·Q_Hcmt / q^(n·k)`; `Q_H·Qs²·((2γ2+1)/q)^(k·n)`; `Q_H·Qs / 2^(2κ)`; `(T·Qs·Q_Hcmt + (Q_Hcmt+Qs)²) / 2^(2κ)`; `Q_H² / 2^512`; and a term written as negligible.
- A factor `(1 + 2ε/(1−ε))^Qs` times the sum of twice the Module-LWE advantage for the distribution of a key piece and the advantage against the unforgeability of ML-DSA.
- `Qs·(3M−2)/(M−1)` times the sum of the Module-LWE advantage for the distribution of the secret randomness, the Module-LWE advantage for the distribution of the responses, and `2ε/(1−ε)`.

The bound above was checked against the loss of every game. In two places the statement takes the larger of the form of the theorem and the form of the game, and both are recorded under the definitions they concern: the factor, and the place of the last `2ε/(1−ε)`.

Where each term comes from, game by game:

- Game 2: the honest commitment is drawn only when it is revealed, and the commitment hash is given its answer then. Loss: `Qs·Q_Hcmt / q^(n·k)` and `Qs` times Module-LWE for the secret randomness.
- Game 3: the challenge is drawn in advance and the message hash and the challenge function are given their answers when the last commitment is known. Loss: `Q_H·Qs²·((2γ2+1)/q)^(k·n)`, `Q_H·Qs / 2^(2κ)`, and `Qs` times Module-LWE for the secret randomness.
- Game 4: no collision and no late preimage of the commitment hash. Loss: `(Q_Hcmt·T·Qs + (Q_Hcmt+Qs)²) / 2^(2κ)`.
- Game 5: no two messages with one message hash. Loss: `Q_H² / 2^512`.
- Games 6 and 7: the response is computed when the honest commitment is revealed, and the commitment is computed from the response and the signer's own partial public key. No loss.
- Game 8: the game is lost when a challenge times the signer's secret is longer than the bound `B`. Loss: `Qs` times the number of signing sets times a probability the paper calls negligible.
- Game 9: the commitment of a refused response becomes a uniform vector. Loss: `Qs·M/(M−1)` times the sum of Module-LWE for the secret randomness, Module-LWE for the responses and `2ε/(1−ε)`, and a negligible term.
- Game 10: the response comes from a sampler that does not use the secret. The advantage is multiplied by at most `(1 + ε/(M−1))^Qs`.
- Game 11: the test of Game 8 is removed. No loss.
- Game 12: the public key becomes the rounding of a uniform vector. Loss: Module-LWE for a key piece.
- Game 13: the high part of the vector becomes that of a single-signer key, and the low part is drawn uniformly given the high part. Loss: Module-LWE for a key piece.
- Conclusion: a forger of ML-DSA is built that is handed the public key, asks for no signature, and passes the forgery on. No loss.

### The games behind the terms

**`distinguishAdvantage`.** The distance between the probabilities that a distinguisher answers `true` in the two worlds of a game with a hidden bit.

**`pieceMLWEGame`, `pieceMLWEAdvantage`.** Module-LWE for a key piece. The distinguisher is given the matrix seed and either the partial public key of a dealer-drawn piece, in full, or a uniform vector. It is the problem of the paper's Definition 2.3 for the distribution of a piece, with the matrix given by its seed. The paper's definition draws the matrix uniformly, and its last reduction gives the function that expands a seed into a matrix the answer it needs, as a random oracle. Here that function is fixed. Relating the two needs the expansion of the seed to be modelled as a random oracle or assumed to give a matrix as good as uniform. That is not settled here.

**`maskMLWEGame`, `maskMLWEAdvantage`.** Module-LWE for the distribution of the secret randomness of a slot: the distinguisher is given the matrix seed and either the commitment of a fresh draw or a uniform vector. The paper, Theorem G.1, Games 2, 3 and 9.

**`respMLWEGame`, `respMLWEAdvantage`.** The same for the distribution that an accepted response is to follow, drawn by the parameter `sampleTarget`. The paper, Theorem G.1, Game 9.

**`keyOnlyGame`, `keyOnlyAdvantage`.** Unforgeability of ML-DSA-65 with no signing query. A key pair is made by single-signer key generation; the forger is given the public key, has the hash oracles and no signing oracle, and must produce a message, a context string and a signature that the standard verifier accepts. This is the last term of the paper's theorem. The paper's proof shows which unforgeability is meant: the forger it builds is handed the matrix seed and the high part of the vector `t`, asks for no signature, and forwards the forgery. A forger of this kind is a special case of the forger of the usual game with signing queries, so any bound for that game bounds this term.

The low part of `t` is neither given to that forger nor needed by it. This matters here because the ceremony publishes each partial public key in full. The paper's Game 13 shows how a proof deals with it: the vector `t` is drawn uniformly among the vectors whose high part is that of the single-signer key, so its low part is fresh and uniform, and the partial public key of the hidden secret is set to the difference between `t` and the other partial public keys. A reduction for the ceremony can do the same: it draws a low part, subtracts the adversary's two vectors, and publishes the result as the honest partial public key. The price is the second Module-LWE step.

**What this means for `Group101Proof.mldsa65Unforgeable`.** That name stands for the library's theorem on single-signer ML-DSA-65. The term `keyOnlyAdvantage` is of the kind that theorem bounds, a forger that could ask for signatures and asks for none, but the two are not joined in this repository: the library's theorem is about a signature scheme with an explicit, uniformly drawn matrix in the library's own signature format, and the term here is about the standard verifier and a matrix from a seed.

**`uniformKeyGame`, `uniformKeyAdvantage`.** The uniform-key game: the forger is given a uniform seed and a uniform vector `t`, in full, and must forge under the public key derived from them. The paper's proof passes through a key of this kind in Game 12 and goes on to Game 13. The target does not use this game; `lemmaFinalStepUniform` and `uniformKeyStep` do.

### The terms of the random oracle in the ceremony

**`partialKeyGuess`.** The largest probability, over all seeds and vectors, that the partial public key of a dealer-drawn piece is a given vector.

**`honestHashQueries`.** The number 16: at most 15 queries to H by the honest party in rounds 1 to 5 of one ceremony, and 1 for the trial message.

**`ceremonyLoss`.** The loss of the ceremony in the random-oracle model. These terms are those of this proof. With `Q` the number of queries to H in the whole game, `qH + 16·nC`:

- `Q² / 2^256`: two inputs of H with one output, which would let a commitment be opened in two ways.
- `7·nC·Q / 2^256`: in each ceremony, four commitments of the adversary opened without the opening having been queried before, and three guesses of an honest secret before it is revealed.
- `nC² / 2^256`: two ceremonies in which the honest party draws the same random string.
- `nC·Q·partialKeyGuess`: in each ceremony, a query on the honest partial public key before it is revealed.

`Group101Proof.ceremonyStep_proven` proves the step of the ceremony with these terms and these constants.

### The terms of the paper's theorem

**`modulusQ`, `rkCoeffs`, `gamma2`, `chalSeedBits`, `cmtHashBits`.** The numbers of ML-DSA-65 that the paper's random-oracle terms use: the modulus 8380417; 1,536 coefficients in a vector of 6 polynomials; the rounding range 261888; 384 bits of challenge seed, which is the paper's `2κ`; and 256 bits of commitment hash. The paper gives the commitment hash `2κ` bits. The signing engine's is 32 bytes, and the term takes the engine's length.

**`slotSessions`.** `K·qS`. The paper proves its theorem for one slot in an attempt and says that the general case follows with `K` times as many calls. The statement counts `qS` attempts of `K` slots as `K·qS` signing calls. The engine hashes all the commitments of an attempt in one hash, and the simulation lemma is stated and proven for that form (`Group101Proof.lemmaSimulation_paperSim`).

**`signHashLoss`.** The five random-oracle terms of the paper's theorem, with the numbers above, 3 signers, `Q` signing calls and one number `qRO` in the place of both `Q_Hcmt` and `Q_H`, because the engine has one function for the commitment hash and the message hash.

**`Terms`.** Three quantities of the paper's theorem that stay named.

- `eps` is the paper's `ε` (Lemmas 2.4 and 3.1). It measures the part of the response distribution that the rejection test cannot cover. The paper fixes it by a number `φ`: twice `ε` is the regularised incomplete beta function at `1 − 1/φ²` with parameters `(n(k+ℓ)+1)/2` and `1/2`, and the two radii must satisfy `r'² ≥ r² + B² + 2rB/φ`, where `B` bounds the length of a challenge times a key piece. That bound is the one of the paper's Section 3.4: for three parties with all three required at ML-DSA-65 it is 931.45, and it is taken as a premise (`ShortLaw`). In the statement `ε` is a named parameter. For the model of the scheme it is `2^-80`, proven by a count of grid points (`Group101Proof.Engine.acceptBound_engine`). Section 9 gives the numbers.
- `M` is the rejection parameter of one party, `(r'/r)^(n(k+ℓ))` (the paper, Table 2).
- `negl` is the term the theorem writes as negligible. It stands for the loss of Game 8, and `ShortLaw` ties it to that loss.

**`engineM`.** The number `(510577/510387)^2816`, about 2.852: the value of `M` at the engine's parameters for balls of real space. The radius of the accepted responses, 510387, is that of the paper's Appendix A for ML-DSA-65 with three parties of three. The radius of the masks is 510577, where that appendix has 510504: the signing engine draws its masks at 510577, so that `ε` is small enough for the bound to be of use (section 9). The 9 slots and the factor 6 for the first part of the vector are as published. The theorems for the model do not use this number: their `M` is the quotient of two counts of grid points (section 9).

**`Terms.renyi`.** The factor of the theorem, `(1 + 2ε/(1−ε))^Q`. The hop of Game 10 is written with `(1 + ε/(M−1))^Q`. The two expressions are not the same. The one of the game is the smaller whenever `M` is at least 3/2, as it is at the engine's parameters, so the theorem's form follows from the game there, and the statement takes the theorem's form.

**`Terms.simLoss`.** The additive loss of the theorem: `signHashLoss`, then `Q·(3M−2)/(M−1)` times the sum of the two Module-LWE advantages and `2ε/(1−ε)`, then `negl`. The hop of Game 9 has the last `2ε/(1−ε)` multiplied by `Qs·M/(M−1)`. The statement writes it under the common factor `Q·(3M−2)/(M−1)`, which is the larger.

**`Reductions.finalTerms`.** The sum of `keyOnlyAdvantage` and the Module-LWE advantage for a key piece, twice.

### Every parameter

**The fields of `Scheme`.** Types: messages, context strings, group labels, ML-DSA-65 public keys, long-term private keys, signatures, vectors modulo q, key pieces, masks, challenges, responses, and the inputs of the scheme's hash functions. Numbers: the slots of an attempt and the attempt ceiling. Algorithms and constants:

Each line gives the field, what it stands for, and its source.

- `roSpec`: the hash functions of ML-DSA and of the threshold scheme, as oracles. Source: the paper, Theorem 3.2, "in the ROM".
- `mldsa`: single-signer ML-DSA-65: key generation, signing, the standard verifier. Source: FIPS 204.
- `ctxDKG`, `ctxTrial`: the two reserved context strings. Source: the ceremony specification.
- `msgOfHash`: a 64-byte hash output read as a message. Source: the ceremony specification, rounds 4 and 6.
- `expandPiece`: a key piece from a 64-byte seed. Source: the ceremony specification, round 3, step 5.
- `dealerPiece`: the dealer's draw of one piece. Source: the paper, Figure 5, `RSS`, line 2.
- `partialKey`: `t_i = A·s1 + s2`. Source: the ceremony specification, round 3, step 6.
- `publicKey`: rounding and packing `rho ‖ t1`. Source: the ceremony specification, round 5.
- `trOf`: the 64-byte hash of the public key. Source: the ceremony specification, round 5.
- `sampleMask`: the draw of the secret randomness of a slot. Source: the paper, Figure 6, `ShareSign_1`, line 1.
- `sampleTarget`: the draw of the distribution an accepted response is to follow. Source: the paper, Table 2.
- `commit`: the commitment of a slot. Source: the paper, Figure 6, `ShareSign_1`, line 2.
- `hashCommit`: the commitment hash. Source: the paper, Figure 6, `ShareSign_1`, line 3.
- `challenge`: the challenge of a slot. Source: the paper, Figure 6, `ShareSign_3`, lines 6 to 10.
- `respond`: the response of a party in a slot, or a rejection. Source: the paper, Figure 6, `ShareSign_3`, lines 12 to 14.
- `combine`: the candidate signature of a slot. Source: the paper, Figure 7, `Combine`.

**`Laws`.** Three properties of the parameters, named. The structure is named and is assumed nowhere as a whole. The first of the three is carried by the step of the ceremony under the name `SeedPieceLaw`, and the second, made strong enough to be used, is carried by the final step under the name `KeygenLaw`; both are described under "The hypotheses the steps carry" below.

- `seed_piece`: a piece derived from a uniform seed has the distribution of the dealer's draw. The ceremony specification says the derivation is "exactly as the trusted dealer of the adopted code derives a piece from a 64-byte seed"; the paper draws a piece from its distribution directly, and in its own key generation without a dealer it lets a random oracle give a piece of that distribution directly. That the code's derivation gives the paper's distribution is a fact about the code, and it is not proven here.
- `piece_key`: the public key of one dealer-drawn piece under a uniform seed has the distribution of a single-signer public key. The paper, Section 3.1, calls the pieces "ML-DSA secrets" drawn from the distribution of ML-DSA.
- `combine_verifies`: a candidate that the combination returns is accepted by the standard verifier. The paper, proof of Theorem 3.1: "any signature produced by the scheme is a valid ML-DSA signature".

**`Reductions`.** Seven programs that a proof supplies. Each turns an adversary of one game into an adversary of another: from the real game to the ideal game (`toIdeal`); from the ideal game to a forger of ML-DSA-65 that is given the public key only (`toKeyOnly`); to a forger in the uniform-key game (`toUniformKey`); and four to Module-LWE distinguishers, two for a key piece (`toMLWEHonest`, `toMLWEKey`), one for the secret randomness (`toMLWEMask`) and one for the responses (`toMLWEResp`). The statement says which inequality must hold for them. A bound of this kind means something only if each program does about as much work as the adversary it is built from. The Lean statement does not express that; it is seen on the programs that the proofs give. The paper's theorem says of its own reductions that they run in about the time of the adversary.

**The numbers.** `qH` bounds the adversary's queries to H, `nC` the ceremonies it starts, `qS` the signing attempts it starts, `qRO` its queries to the hash functions of the scheme. Two further numbers stand between `qRO` and the bound. In the step of the ceremony, `qROi` bounds the hash queries of the adversary of the ideal game that `toIdeal` builds: the real adversary's and those of the operations the reduction runs in the honest party's place. How many those are depends on the scheme's own use of its hash. The statement names a bound for each algorithm (`HashCost`, `HashCostBound`) and relates the number to them and to the other numbers (`IdealBudget`). In the simulation lemma, `qROs` is the number at which the random-oracle terms of signing are counted: the hash queries of the adversary of the ideal game and what the signer's own operations and the last verification ask the oracle (`SimBudget`). In the target the first of the two is written `qROm` and the second `qROi`. One further quantity stands in the bound and is no count of queries: `delta`, the term of the hypothesis on the simulator (`SimTransfersUpTo`). See "The hypotheses the steps carry".

### The hypotheses the steps carry

Each definition below is a hypothesis that one or more propositions of the statement carry as a premise. None changes a game, an advantage or a term of the bound. Without them the propositions are false for artificial schemes, as said at the head of this document. The hypotheses of the step of the ceremony and of the final step come first; those of the simulation lemma follow under "The hypotheses of the simulation".

**`SeedPieceLaw`.** A piece derived from a uniform 64-byte seed by `expandPiece` has the distribution of the dealer's draw `dealerPiece`: for every piece, the two probabilities are equal. It is the property `seed_piece` of `Laws`, alone. The step of the ceremony carries this one property and not the whole of `Laws`, because its proof uses no other: the two other properties of `Laws` speak of the public key of single-signer key generation and of the combination, and neither occurs in rounds 1 to 5. Carrying the weaker hypothesis makes the step the stronger statement.

Why it holds for the model of the scheme. The ceremony specification, round 3, step 5 says that the party derives its piece from the seed "exactly as the trusted dealer of the adopted code derives a piece from a 64-byte seed". In the model the dealer's draw is, by definition, that derivation applied to a uniform 64-byte seed, so the two sides are the same function applied to a 64-byte seed and the law is an identity (`Group101Proof.Engine.seedPieceLaw_engine2`). Whether that draw is the distribution the paper writes for a piece is a separate fact about the code, which this hypothesis does not state and the step of the ceremony does not need. The hypothesis is consistent: `Group101Proof.seedPieceLaw_unitScheme` proves it for a scheme with one value in every type, and `Group101Proof.seedPieceLaw_of_laws` derives it from `Laws`.

**`HashCost`, `HashCostBound`.** `HashCost` is seven numbers, one for each algorithm of the scheme that the honest party runs and that may query the hash functions of the scheme: `keygen` (key generation of the long-term signature), `sign` (the long-term signature of round 4), `verify` (the verification of a long-term signature in round 5), `hashCommit` (the commitment hash of signing round 1), `challenge` (the challenge of one slot), `combine` (the combination of one slot) and `gate` (the verification gate on one candidate). `HashCostBound S c` says, with one field for each algorithm, that on every path and for every input the algorithm makes at most that many queries to the hash functions of the scheme. The bounds are uniform in the inputs, which may be of types that are not finite. The other algorithms of `Scheme` (`sampleMask`, `respond`, the fixed functions) cannot query a hash by their types and need no bound.

Why it holds for the model of the scheme. The commitment hash, the challenge and the combination each make a fixed small number of calls to SHAKE-256 (one hash over the commitments of a party; the message hash and the challenge hash; the challenge hash again inside the combination), and the gate is one run of the standard verifier, which hashes the public key, the message and the challenge a fixed number of times. Key generation of ML-DSA makes a fixed number of calls. Signing is different: the signing algorithm of FIPS 204 repeats until a candidate passes its tests, and the standard sets no ceiling on the repetitions, so no fixed number bounds its hash queries on every path. The hypothesis holds for a signing algorithm with a ceiling on its attempts, and the long-term signature of the model has a ceiling of 64. In the model each algorithm is a program over the hash oracle, and the numbers are 0 for key generation, 65 for long-term signing, 2 for verification, 1 for the commitment hash, 2 for the challenge, 2 for the combination and 2 for the gate (`Group101Proof.Engine.hashCostBound_engine2`). That the ceiling changes the distribution of long-term signatures by a negligible amount is a term this statement does not have. The hypothesis is consistent: `Group101Proof.hashCostBound_unitScheme` proves it with every number zero for a scheme with one value in every type, and `Group101Proof.hashCostBound_of_le` shows that the numbers may be any upper bounds.

**`honestSchemeCost`, `IdealBudget`.** `honestSchemeCost S c nC qS` is what the honest party's own operations cost in hash queries in a whole game: `c.keygen`, once; `c.sign + 3·c.verify` in each of `nC` ceremonies; and in each of `qS` signing attempts `4·c.hashCommit + K·(c.challenge + c.combine + c.gate)`, with `K` the number of slots (one commitment hash in round 1, three in the check of round 3, and for each slot one challenge, one combination and one pass through the gate). `IdealBudget S c nC qS qRO qROi` is the inequality

    2 · (qRO + honestSchemeCost S c nC qS) ≤ qROi.

The factor 2 has this reason. The resources of an adversary of the ideal game are one bound on its first stage and one on its second, each on every path, and their sum must be at most `qROi` (`IdealAdversary.Bounded`). The adversary that the reduction builds ends its first stage when the real adversary asks the fourth round of the ceremony the reduction picked, and that moment is the real adversary's choice. So each stage may spend the whole of the real adversary's queries and of the honest party's operations, and the sum of the two bounds is twice the whole.

This hypothesis is an inequality between natural numbers and holds whenever `qROi` is chosen large enough: `Group101Proof.idealBudget_double` gives the least such `qROi` for all values of the other numbers. Nothing is true here because a bound is infinite: every number is a natural number.

**`chooseRun`, `simTail`, `simEnd`, `keySum`, `otherSum`, `simGivenSum`, `simSumGame`.** The simulated game with the key handed in as a uniform seed `rho` and a uniform vector `t`, built in parts. `chooseRun` is the first stage of the adversary under the simulator's oracle. `simTail` is what follows it for a given honest partial public key and public key: the setup of the simulator, the second stage, the verification under the simulator's oracle, and the test that no session was started on the pair. `simEnd` adds the simulator's flag. `keySum` is the sum of the three partial public keys with the honest one in its place, and `otherSum` the sum of the adversary's two. `simGivenSum` runs the first stage, sets the honest partial public key to `t` less the adversary's two vectors, and takes the public key of `t`. `simSumGame` draws `rho` and `t` uniformly and plays `simGivenSum`. It is the uniform-key game as the simulator's world sees it. These definitions exist so that the next one can be stated.

**`SimTransfersUpTo`.** The simulator is faithful to the game's oracle, up to a term, for the adversaries within two budgets. It takes a family `F` of forgers of the uniform-key game, one for each adversary of the ideal game, two budgets `qS` and `qRO`, and a term `delta`. It says: for every adversary `A` of the ideal game that starts at most `qS` signing attempts and makes at most `qRO` hash queries, the probability of a win in `simSumGame sim A` is at most `uniformKeyAdvantage S (F A) + delta`. In words: a forgery that the simulator's own answers to the hash accept, in a run the simulator did not give up, is a forgery that the hash of the game accepts, for the forger that `F` builds, except with probability `delta`. No piece, no distribution of a key and no hardness assumption occurs in it. The term `delta` stands in the bound of every proposition that carries the hypothesis: once in the final step, times the factor `renyi` in `paperTheorem`, and times `nC` and the factor in the target.

**`SimTransfers`.** The exact form of the same hypothesis: the inequality with no term, asked of every adversary. No proposition of the statement carries it. For the simulator of the simulation lemma it is false for every family of forgers, in a scheme that meets every other premise of the target (`Group101Proof.target_premises_without_simTransfers`), which is why the propositions carry the form with a term. The exact form gives the form with a term for all budgets and every term (`Group101Proof.simTransfersUpTo_of_exact`), and it holds for the simulator that answers hash queries by lazy sampling and refuses to sign (`Group101Proof.simTransfers_lazySim`).

Why `SimTransfersUpTo` holds, and for what it is proven. It is a property of the simulator and of the forgers, not of the scheme alone. The paper's last reduction asserts of its own simulation that a written answer of the challenge hash is never used for a pair that was not signed (the paper, Appendix G, the conclusion after Game 13); the paper has a separate oracle for each role. For the simulator of this repository, `Group101Proof.paperSim`, less is assured. A seed the simulator wrote stands at an input of the challenge hash made of the message hash of a started session, and a freshly drawn message hash that repeats a drawn one raises the flag. A commitment answer the simulator wrote stands at an input that, where the commitment hash has no separating byte (party 0 of the first model of the signing code, `Group101Proof.Engine.cmt_meets_mu`), is the message-hash input of a pair no session was started on, and a later query there reads the written answer with the flag down. So a written answer can be used for a pair that was not signed, and the hypothesis has a term and is proven under a premise on the verifier.

What is proven is `Group101Proof.stepA_upTo`: for the simulator `paperSim H F coin` and the forger `Group101Proof.stepAForger H F coin`, which forwards the adversary's hash queries to the game's oracle and keeps the written answers in a table of its own, the hypothesis holds with `delta = qROs / 2^512`, where `qROs` is the number that `SimBudget S c qS qRO qROs` gives. Its premises are `EntropyLaw`, `HashCostBound`, `SimBudget` and a slot, which the target carries, and three that the statement does not define (`Group101Proof/StepA/Shape.lean`): `VerifyShape H`, the verifier asks the message hash of the pair it is given and then only the challenge hash at the value read; `ChalMuTied H f`, an input of the challenge hash that is an input of the message hash under `tr` has one value of the message hash fixed by `tr`; and `CmtMuApart H h` for every party `h`, no input of the commitment hash of party `h` is an input of the message hash. The third fails for the commitment hash without a separating byte: in the first model of the signing code, `engineModel`, every commitment input of party 0 is a message-hash input (`Group101Proof.Engine.cmt_meets_mu`), and for that model the hypothesis is not proven and stays a premise (`Group101Proof.Engine.engine_target'`). It holds for the commitment hash with the byte `0xC1` after `tr`: for the second model, `engineModel2`, the three premises are proven (`Group101Proof.Engine.engine2_stepA_premises`), and the hypothesis with them (`Group101Proof.Engine.engine2_stepA`). The hypothesis is consistent: `Group101Proof.simTransfersUpTo_lazySim` proves it, for every scheme, all budgets and every term, for the simulator that answers hash queries by lazy sampling and refuses to sign; and `Group101Proof.target_stepA_premises_satisfiable` shows it together with every other premise of the target for `paperSim` and `stepAForger`, in one scheme.

**`KeygenLaw`.** The law of key generation holds against the oracle. For every program `f` that is given a public key and may query the hash functions of the scheme, the probability that `f` ends with `true` is the same after single-signer key generation as after the draw of a uniform seed and of one piece as the dealer draws it, with the public key formed from the seed and the partial public key of the piece. It is the property `piece_key` of `Laws` for observers that use the same oracle as key generation; `piece_key` alone compares two distributions of a public key and says nothing about the table of the oracle that key generation leaves behind.

Why it holds for the model of the scheme. `Group101Proof.keygenLaw_of_lift` derives it from `Laws.piece_key` whenever key generation makes no query to the hash functions that are modelled as the oracle. In the library's model of ML-DSA with an explicit matrix, key generation only samples, so the law reduces to `piece_key`. For the standard's key generation, which expands a seed by SHAKE, the same holds once the expansion is taken as a fixed function, as this statement takes the expansion of the matrix seed. Key generation of the model asks the oracle nothing and draws a matrix seed and a 64-byte seed independently, so its public key is that of a seed and one dealer-drawn piece (`Group101Proof.Engine.keygenLaw_engine2`). The hypothesis is consistent: `Group101Proof.keygenLaw_unitScheme`.

**All five together.** `Group101Proof.statement_hypotheses_satisfiable` proves that the five hypotheses above hold together for one scheme, one set of numbers, one simulator and one family of forgers, the hypothesis on the simulator for all budgets and every term. That scheme has one value in every type and its verifier accepts everything, so the theorem is a check of consistency and nothing more.

### The hypotheses of the simulation

The simulation lemma is false when it carries no hypothesis, for seven reasons. The first is met in the type of the simulator: it is told the public key (see `SignSimulator`). The second, that nothing bounds the simulator's work, has no hypothesis; it is treated under `lemmaSimulation`. The other five are met by the definitions below, which `lemmaSimulation` carries. Two are data with laws and are arguments of the lemma; the rest are premises.

**`HashShape`.** The shape of the hash of the scheme. In plain words it assumes this. The commitment hash of signing round 1 is one query to the oracle, at an input from which the hashed values can be read back, and it reads 32 bytes of the answer. The challenge of a slot is one query for the message hash `mu`, then one query at an input made of `mu` and the high part of the summed commitment, whose answer is a seed, then a fixed function of the seed. The structure holds the inputs (`cmtIn`, `muIn`, `chalIn`), the ways to read and to write an answer, the function `high` and the function `ball` from a seed to a challenge, and the laws that say the above. A simulator sends a commitment hash before the commitment exists and fixes a challenge before the commitment is known; it writes the answers at these inputs afterwards, and for that it must know where the scheme asks.

The inputs of the commitment hash and of the message hash are not assumed apart. They are inputs of one oracle and may be the same input. The answer there is read in part by the commitment hash (`cmtRead`) and by the message hash (`muRead`), so an answer at an input of the commitment hash may hold more than the 32 bytes. Three things are assumed of such an answer: one can be made from 32 bytes and a rest (`cmtAns`, with a type `Rest` whose values can be drawn uniformly); the commitment hash reads the 32 bytes back from it whatever the rest (`cmtRead_cmtAns`); and an answer made from 32 uniform bytes and a uniform rest is a uniform answer (`cmtAns_uniform`). A simulator that writes a commitment answer writes the 32 bytes it sent with a fresh rest. Nothing is assumed about how the message hash reads such an answer.

Two separations of inputs are not assumed, and one is. Not assumed: that an input of the commitment hash is no input of the message hash; and that an input of the message hash is no input of the challenge hash. Assumed: that an input of the commitment hash is no input of the challenge hash (`cmt_ne_chal`).

In the paper: Section 3.1, Figure 6, first round, line 3, and third round, lines 6 to 10; Games 2 to 5 of Appendix G write into these hashes. The paper has a separate oracle for each role.

Why it has this form, and for what it is proven. In the first model of the scheme the commitment hash is SHAKE256 of `tr`, the number of the party as one byte and the packed commitments, with 32 bytes read. The message hash `mu` is SHAKE256 of `tr`, a zero byte, the length of the context as one byte, the context and the message, with 64 bytes read. The parties are numbered 0, 1 and 2 and a message has no limit of length. So for party 0 the two inputs can be the same string in that model, and the commitment hash is then the first 32 bytes of `mu` (`Group101Proof.Engine.cmt_meets_mu`). The shape therefore has the two as one oracle. With the oracle of the model taken as SHAKE256 read to 64 bytes, an answer is 64 bytes, the commitment hash reads the first 32, the rest is the other 32, and the three laws of a commitment answer hold as they stand. The challenge hash reads fewer bytes than that; the seed of the model is then the whole answer, and the function `ball` uses the part of it that the engine reads. The separation of the commitment hash from the challenge hash rests on lengths: the input of the challenge hash is the 64 bytes of `mu` and the packed high part, which is 768 bytes at ML-DSA-65 by FIPS 204, and the input of the commitment hash is 65 bytes and the packed commitments of all slots, which are longer. The length of the packed high part is that of the standard. The separation of the message hash from the challenge hash is not assumed because it cannot be had: an input of the message hash can have the length of an input of the challenge hash, and the two are the same string when the value `mu` under the challenge hash is the value `tr`, which nothing excludes of a value of `mu`. In the second model the input of the commitment hash carries the byte `0xC1` after `tr`, and no input of the commitment hash is an input of the message hash (`Group101Proof.Engine.cmtMuApart_engine2`). The shape is given, with its laws, for both models (`Group101Proof.Engine.engineHash`, `Group101Proof.Engine.engineHash2`).

Consistency in the hard case. `Group101Proof.hashScheme` is a scheme in which the input of the commitment hash of party 0 is the input of the message hash of a message (`Group101Proof.hashShape_inputs_meet`), and all hypotheses of the simulation hold for it together.

**`RejShape`.** The shape of the response. In plain words it assumes two things. The response of a party in a slot is made without further coins from a full response `zOf c p m` of the challenge, the piece and the mask, a test `acc` on it, and the part `out` of it that is sent when the test passes. And the commitment is linear: the commitment of the full response is the commitment of the mask plus the challenge times the partial public key of the piece (`mulc`). From the second, the commitment of a slot can be computed back from the response, the challenge and the honest partial public key, without the piece.

In the paper: Section 3.1, Figure 6, third round, lines 12 to 16, with the rejection of Section 2.6; Games 6 and 7 of Appendix G.

Why it holds for the model of the scheme. The response of the paper's scheme is the challenge times the secret plus the secret randomness, the test is a comparison of a length and draws nothing, and the commitment is a matrix applied to a vector. In the model the arithmetic is exact, and the shape is given with its two laws (`Group101Proof.Engine.engineRej2`). The model has no floating point, and the laws are not claimed of floating-point arithmetic.

**`RejLaw`.** The law of the response, for a shape `F`, the terms `T`, a predicate `short` on a challenge and a piece, and a program `coin`. In plain words, for every challenge and piece that are `short` together: a full response that passes the test and lies in an event is at most `M⁻¹` times as likely as a draw of `sampleTarget` that lies in the event, for every event; the test passes with probability at least `(1 − ε)·M⁻¹`; and `coin` says `true` with probability exactly `M⁻¹`. This is the one hypothesis that ties the numbers `ε` and `M` of the bound to the scheme. The coin is that of the sampler that does not use the piece; a program with finitely many coins has such a coin only when `M⁻¹` is a suitable rational number.

In the paper: Section 2.6, Lemmas 2.3 and 2.4; Section 3.2, Lemma 3.1; Appendix G, Lemma G.1; used in Games 9 and 10.

Why it holds for the model of the scheme. For the paper's sampler the two facts follow from a statement about the volumes of balls in real space, followed by a rounding. The abstract scheme has no real vectors: a mask is a value of a type and `sampleMask` a program with finitely many outcomes. In the model a mask is a point of a fine grid and the sampler draws uniformly among the grid points of a ball. The two facts are then counts of grid points, and they are proven in whole numbers, with `ε = 2^-80` and with `M` the quotient of the two counts (`Group101Proof.Engine.rejLaw_engine2`, `Group101Proof.Engine.acceptBound_engine`). The law is proven of that ideal sampler and is not claimed of a sampler in floating-point arithmetic.

**`TermsSane`.** The terms are in the range in which the bound says something: `ε` is below 1, `M` is at least 3/2 and finite, and `negl` is finite. Below `M = 3/2` the factor `1 + ε/(M−1)` of one slot in the paper's Game 10 is not covered by the factor `1 + 2ε/(1−ε)` that `renyi` uses. For the model, whose `M` is the quotient of two counts of grid points, `Group101Proof.Engine.termsSane_engine` proves it for every `ε` below 1 and every finite `negl`, given that the large ball has at least 3/2 as many grid points as the small one, and `Group101Proof.Engine.radiusCount` proves that count.

**`ShortLaw`.** The law of the short challenges, for the shape of the hash, the terms, the predicate `short` and a number `Q`. In plain words: `negl` is at least `Q` times the probability that the challenge made from a uniform seed is not `short` with a piece drawn as the dealer draws it. The lemma takes `Q = K·qS`. It pays, once for each slot of each attempt, for the pairs that the law of the response does not cover.

In the paper: Section 3.2, the bound `B` on the length of a challenge times a secret; Appendix G, Game 8.

What it is for the model of the scheme. It is a relation between the named term `negl`, the predicate `short` and the number of attempts, and it can always be met by taking `negl` large; the bound then says less. For the model the predicate is `Group101Proof.Engine.shortB`: the challenge times the piece has length at most 931.45, the bound of the paper's Section 3.4 for three parties with all three required at ML-DSA-65. The law is a premise of the theorems for the model and is not proven here.

**`EntropyLaw`.** The sizes that the random-oracle terms of signing use, for the shape of the hash. In plain words: a uniform vector is a given vector with probability at most `1/q^(n·k)`; the high part of a uniform vector is a given value with probability at most `((2γ2+1)/q)^(n·k)`; and a uniform answer of the oracle, at any input, is read as a given value of the message hash with probability at most `1/2^512`. These are the numbers of the first, the second and the last term of `signHashLoss`. Nothing is asked for the term of the commitment hash, because by `HashShape` the 32 bytes that the commitment hash reads of a uniform answer are uniform (`Group101Proof.cmtRead_uniform`, `Group101Proof.cmtVal_guess`). Nothing is asked for the term with the length of the challenge seed, because the game sequence of the proof does not use that term.

In the paper: Appendix G, the bounds of Games 2, 3 and 5.

Why it holds for the model of the scheme. A vector of ML-DSA-65 has 1,536 coefficients modulo `q`, the high part of a coefficient takes each of its values for at most `2γ2 + 1` of the `q` residues, and the message hash has 64 bytes. It is proven for the model (`Group101Proof.Engine.entropyLaw_engine2`). The form of the three bounds is the one that the lemmas of `Group101Proof/Proof/` on guessing and on collisions take. The hops of the simulation lemma are proven with the three bounds in this form (`Group101Proof.ideal_le_sim_terms`).

**`SimBudget`.** The budget of the simulation, in the manner of `IdealBudget`. `SimBudget S c qS qRO qROs` is the inequality

    qRO + qS · (4·c.hashCommit + K·(c.challenge + c.combine + c.gate)) + c.verify ≤ qROs.

In plain words: `qROs` is at least the hash queries of the adversary of the ideal game and what the signer's own operations and the last verification ask the oracle in a whole game. The bad events of the simulation are counted against every input the table of the oracle holds when an answer is written, and the table holds these as well as the adversary's. The lemma states its random-oracle terms at `qROs`. Without the hypothesis a scheme whose combination asks the oracle at the input of the next challenge makes the simulation fail while the adversary asks nothing.

In the paper: Theorem G.1 counts the adversary's queries only.

It is an inequality between natural numbers and holds whenever `qROs` is chosen large enough (`Group101Proof.simBudget_exact` gives the least). The hops that write into the oracle are proven with the budget in this form and with the constants of `signHashLoss` at `qROs` (`Group101Proof.ideal_le_sim_terms`, `Group101Proof.asm_terms_le_simLoss`).

**All together.** `Group101Proof.sim_hypotheses_satisfiable` proves that the seven premises of the simulation lemma hold together, with the two shapes, for one scheme, for every number of attempts and with a finite budget. `Group101Proof.target_hypotheses_satisfiable` proves the same for every premise of the target at once. The scheme, `Group101Proof.hashScheme`, has a hash in which the commitment hash of party 0 and the message hash are asked at the same inputs: a message of that scheme is the commitments of an attempt, an answer is twice 32 bytes, the commitment hash reads the first 32 and the message hash reads all 64. Both theorems say that the two inputs meet. The scheme has a sampler that rejects half of its masks with `M = 2` and `ε = 0` and vectors of 1,536 coefficients modulo `q`; its verifier accepts everything and its commitments are the zero vector. So the theorems are checks of consistency and nothing more. In `target_hypotheses_satisfiable` the hypothesis on the simulator is shown for all budgets and every term, for the simulator that only keeps a table. For the simulator of the simulation lemma, `Group101Proof.target_stepA_premises_satisfiable` shows every premise of the target together in another scheme, `Group101Proof.vsScheme`, whose verifier asks the message hash of the message it is given.

### The paper's own game in this statement

**`DealerAdversary`, `dealerGame`, `dealerAdvantage`.** The paper's game for three parties with all three required, with this statement's signing queries: a dealer draws the matrix seed and three pieces, the adversary is given the two pieces of its parties and the public key, signs with the honest party, and wins with a signature on a pair for which no session was started.

**`DealerAdversary.toIdeal`.** An adversary of the paper's game seen as an adversary of the ideal game: in its first stage it draws its two pieces as the dealer would and gives their partial public keys. The ideal game played by this adversary is the paper's game. So the paper's setting is the special case of the ideal game in which the adversary's two vectors are the partial public keys of dealer-drawn pieces that it knows.

**`paperTheorem`.** The paper's Theorem G.1 in this statement's terms. It takes a simulator `sim`, the programs, the terms, the shapes `H` and `F`, the predicate `short`, the coin, the numbers `c`, the budgets `qS`, `qRO` and `qROs`, and the term `delta`. It reads: if the seven hypotheses of the simulation lemma hold (`RejLaw`, `ShortLaw`, `EntropyLaw`, `TermsSane`, at least one slot, `HashCostBound` and `SimBudget`), and `SimTransfersUpTo sim R.toUniformKey qS qRO delta` and `KeygenLaw S` hold, then for every adversary of the paper's game within the budgets `qS` and `qRO`, the advantage is at most `simLoss`, with its random-oracle terms at `qROs`, plus `renyi` times `finalTerms`, plus `renyi` times `delta`. The seven are the premises of the simulation lemma; the two are those of the final step, through which the final terms are reached. It is a definition of a proposition. `Group101Proof.paperTheorem_paperSim` proves it for the simulator `paperSim` and named programs, and `Group101Proof.paperTheorem_stepA` gives its bound with the hypothesis on the simulator discharged at `delta = qROs / 2^512`. Its setting differs from that of the paper's proof in the points of section 7: several slots, one oracle for two roles of the hash, a shorter commitment hash, a matrix from a fixed function.

The two lemmas below say the same for every adversary of the ideal game. Restricted to the adversaries that `DealerAdversary.toIdeal` gives, they are `paperTheorem`. What they add to the paper is exactly the case in which no short piece stands behind the adversary's two vectors.

### The target

**`target`.** It takes a simulator `sim`, the programs `R`, the terms `T`, the shapes `H` of the hash and `F` of the response, the predicate `short` and the coin of the law of the response, the numbers `c` of hash queries of the scheme's algorithms, the budgets `qH`, `nC`, `qS`, `qRO`, `qROm` and `qROi`, and the term `delta`. It carries eleven premises, those of its three steps:

- from the step of the ceremony: `SeedPieceLaw S`, `HashCostBound S c` and `IdealBudget S c nC qS qRO qROm`;
- from the simulation lemma: `RejLaw F T short coin`, `ShortLaw H T short (K·qS)`, `EntropyLaw H`, `TermsSane T`, `0 < S.slots` and `SimBudget S c qS qROm qROi`; the bounds `HashCostBound S c` serve this step too;
- from the final step: `SimTransfersUpTo sim R.toUniformKey qS qROm delta` and `KeygenLaw S`. The budgets of the first are those of the adversary of the ideal game that the step of the ceremony builds.

Under them, for every adversary within the bounds `qH`, `nC`, `qS`, `qRO`:

    advantage ≤ ceremonyLoss(qH, nC)
              + nC · ( simLoss(K·qS, qROi) + renyi(K·qS) · ( keyOnlyAdvantage + pieceMLWE + pieceMLWE ) )
              + nC · renyi(K·qS) · delta

Each term and where it comes from:

- `ceremonyLoss`: the terms of the random oracle for rounds 1 to 5. They are those of this proof.
- `simLoss`: the additive terms of the paper's theorem.
- `renyi`: the factor of the paper's theorem.
- `keyOnlyAdvantage`: unforgeability of ML-DSA-65 itself, with no signing query.
- `pieceMLWE`, twice: Module-LWE for a key piece, once to hide the honest partial public key and once to return to the key of a single signer.
- `delta`: the term of the hypothesis on the simulator. It pays for the runs in which an answer the simulator wrote into the hash is read by the verification of a pair that was not signed. For the simulator `paperSim` and the forger `stepAForger` it is `qROi / 2^512`.
- The factor `nC`: the adversary sees the public key of a ceremony before the honest party is bound to it and may let ceremonies fail until one pleases it. The proof picks one ceremony in advance and is right once in `nC`.

No term for the long-term signing key appears. Against two corrupted parties everything in rounds 1 to 5 rests on the random oracle; the transcript signature protects agreement between two honest parties, which this statement does not cover.

The target is a definition of a proposition, stated for a simulator, programs and a term given from outside. Two theorems are about it. `Group101Proof.target_paperSim` proves it for the simulator `paperSim H F coin` and the programs built from a family of forgers, for every such family and every term; it then still carries the hypothesis on the simulator as a premise. `Group101Proof.target_stepA` gives its bound for the forger `stepAForger H F coin` with that hypothesis discharged at `delta = qROi / 2^512`, every term written out; its premises are the ten other premises of the target and `VerifyShape H`, `ChalMuTied H f` and `CmtMuApart H h` for every party `h`, described under `SimTransfersUpTo`. Neither is about the signing code itself. The premises are proven for a model of it. For the second model, `engineModel2`, whose commitment hash carries the byte `0xC1` after `tr`, every premise of `target_stepA` is proven but the law of the short challenges, and `Group101Proof.Engine.engine2_target` gives the bound with every term written out. That theorem assumes that `negl` is finite, `ShortLaw`, a key resampler and the adversary within its numbers; a key resampler exists for every scheme (`KeyResampler.fibre`, taken in `Group101Proof.Engine.engine2_target_fibre`), defined by classical choice, and nothing is said of its work. `Group101Proof.Engine.engine2_target_program` removes the resampler from the hypotheses: it is `engine2_target` at the resampler of the model built as a program (`Group101Proof.Engine.engineResampler2`), and what remains is a finite `negl`, `ShortLaw` and the bounds on the adversary. That resampler stands inside the forger of ML-DSA of the bound. It makes 1536 uniform draws, one for each coefficient of the vector, and no hash query; this is read from its definition and is not proven as a count, and one draw from a range that is not a power of two is counted as one step. Nothing here makes `stepAForger`, which that forger runs after the resampler, a program of known work. `engine2_target` and `engine2_target_program` are for the layout of the commitment hash with the separating byte `0xC1` after `tr`, and the signing code carries that byte in the three places that compute the commitment hash: the two routines of round 1 and the check of the opened commitments in round 3. For the first model, `engineModel`, whose commitment hash has no separating byte, `CmtMuApart` fails for party 0 (`Group101Proof.Engine.cmt_meets_mu`). What the two models take from the signing code is listed in the section "What the model takes from the signing code"; none of it is proven of the signing code.

**What the bound is worth in numbers.** The bound has an additive term for every signing call: `(3M−2)/(M−1)·2ε/(1−ε)`, which is at most 3.57 times `2ε/(1−ε)` for the model (section 9). The bound is useful only where the number of signing calls is far below `1/ε`. Section 9 gives the numbers for the model.

**`ceremonyStep`.** What the proof about rounds 1 to 5 shows. It takes the programs `R`, the numbers `c` and the budgets, and carries three premises: `SeedPieceLaw S`, `HashCostBound S c` and `IdealBudget S c nC qS qRO qROi`. Under them, for every adversary within the bounds: the real advantage is at most `nC` times the ideal advantage of the adversary that `toIdeal` builds, plus `ceremonyLoss`, and that adversary starts no more signing attempts than the real one and makes at most `qROi` hash queries. This step is not one of the paper's: its appendix on key generation without a dealer gives an outline and no proof. It is a definition of a proposition; `Group101Proof.ceremonyStep_proven` proves it for the reduction `Group101Proof.toIdeal`.

Each premise is needed. Without `SeedPieceLaw` the honest piece of the ceremony need not have the dealer's distribution, and a scheme whose derivation from a seed is constant gives a real game that is easy and an ideal game that is hard. Without `HashCostBound` the honest party's operations, which the reduction runs itself, may make any number of hash queries, and no `qROi` serves. Without `IdealBudget` the proposition would be claimed for every `qROi`, and it is false for small ones.

The target is exactly what `ceremonyStep` and the two lemmas below give when they are put together, each step being handed its own premises; this is `Group101Proof.target_of_steps`. The step of the ceremony is taken at the budget `qROm` for the adversary of the ideal game, the simulation lemma for an adversary with that budget, with its random-oracle terms at `qROi`, and the final step at the budgets `qS` and `qROm` with the term `delta`.

Two premises tie the number `qROi` of the bound to the real adversary's numbers: `IdealBudget` gives `qROm`, and `SimBudget` gives `qROi` from `qROm`. The least `qROi` that the premises allow is therefore the real adversary's hash queries and the honest party's operations, twice, and what the signer's own operations and the last verification ask the oracle in the game of the simulation. The bound without its last summand is the bound that the exact form `SimTransfers` would give; the last summand, `nC · renyi(K·qS) · delta`, is what the form with a term costs.

### Lemma (a): the honest signer can be simulated without its piece

**`lemmaSimulation`.** It takes the simulator, the reductions, the terms, the shapes `H` and `F`, the predicate `short`, the coin, the numbers `c`, and the budgets `qS`, `qRO` and `qROs`. Under its seven premises, for every adversary of the ideal game that starts at most `qS` signing attempts and makes at most `qRO` hash queries:

    idealAdvantage ≤ renyi(K·qS) · simAdvantage + simLoss(K·qS, qROs)

These are the paper's Games 2 to 11, with the two other partial public keys the adversary's own choice. The simulator is given the seed, the honest partial public key and the public key, and is not given the two other partial public keys at all. It may give a run up, as the paper's games do by a flag.

The seven premises are `RejLaw F T short coin`, `ShortLaw H T short (K·qS)`, `EntropyLaw H`, `TermsSane T`, `0 < S.slots`, `HashCostBound S c` and `SimBudget S c qS qRO qROs`. The shapes `HashShape S` and `RejShape S` are data with laws, so they are arguments. Each is described under "The hypotheses of the simulation". The random-oracle terms are counted at `qROs` and not at the adversary's `qRO`, because the table of the oracle also holds what the signer's own operations asked.

Two things about the form of the proposition must be kept in mind.

- It is stated for a simulator and programs given from outside, and it holds only for particular ones. A simulator that gives every run up makes the right side as small as the additive loss alone, and the proposition is then false for a scheme whose verifier is easy to satisfy. It is proven for the simulator `Group101Proof.paperSim H F coin`, built from the same shapes and coin, and for two named distinguishers (`Group101Proof.lemmaSimulation_paperSim`).
- No hypothesis bounds the work of the simulator, and without such a bound the proposition can be met by a simulator that says nothing: one that searches for a piece with the given partial public key and then signs as the honest party does. The statement has no means to exclude it. The rule is that the lemma counts only for a simulator given as a program whose work is read off it, together with `SimTransfersUpTo` for the same simulator. The simulator of `Group101Proof/Sim/Simulator.lean` draws, for each attempt, one seed, one response and at most one vector for each slot, writes at most one answer for each slot and one more into its table, and looks two commitments up in it.

**How the lemma stands to the paper's proof.**

*The simulator needs no piece of the corrupted parties.* The question is whether the paper's simulated signer uses the pieces of the corrupted parties, which exist in the dealer setting and need not exist here. It does not. In Games 6 to 10 the honest signer's messages are made from four things: the matrix; the challenge, which the game itself draws and writes into the hash; a response drawn first; and the partial public key of the secret that this signer signs with, from which the commitment is computed as the matrix applied to the response, less the challenge times that partial public key. When all parties are required, each party signs with its own single secret, so that partial public key is the honest party's own, in full. The pieces of the corrupted parties appear in the paper's games in two places only: they are handed to the adversary, and in Game 12 their partial public keys are subtracted from the vector `t` to define the partial public key of the hidden secret. The second use needs them as vectors and nothing more. Until Game 11 the game still holds the honest secret, to test the length of a challenge times the secret; Game 11 drops that test, and from there the signer's messages are made without any secret. So the simulator of this statement, which is told the seed, the honest partial public key and the public key, is told what the paper's simulated signer uses.

*What the adversary of this statement may do is inside the paper's game.* The paper's game has one oracle for each signing round, no session identifiers, and a channel wholly in the adversary's hands. Sessions therefore run at once, in any order. The adversary sees the honest commitments after the second round, can compute the challenge, and is free not to ask for the third round. The proof draws the challenge and the response when the honest commitment is revealed, and counts every such moment in its factor whether or not the response is ever asked for. A refused response is visible in the paper's game too, and its commitment, already revealed, is the subject of Game 9.

*The cost.* The additive term `Q·(3M−2)/(M−1)·2ε/(1−ε)` is a statistical distance, summed over all signing calls. It is not a hardness assumption; it is a number, and it grows with every call. The bound is useful only where the number of signing calls is far below `1/ε`.

*Several slots.* The paper's formal proof is for one slot in an attempt. The engine runs 9, hashes the 9 commitments of a party in one hash, and answers some slots of an attempt and refuses others. The lemma is stated and proven for that form.

*One hash under several roles.* The paper's proof has four separate random oracles: the commitment hash, the message hash, the function that turns a challenge seed into a challenge, and the function that turns a seed into the matrix. It writes answers into the first three. In the engine the commitment hash and the message hash are one function. The simulator writes into one and must stay consistent with the other. The statement does not assume the inputs of the two apart: `HashShape` has them as one oracle whose answer the commitment hash reads in part, and the simulator writes a whole answer. The hops that write into the oracle are proven in that form (`Group101Proof.ideal_le_sim_terms`), so the bound of the simulation lemma holds whether or not the inputs meet. Whether they meet matters for the hypothesis on the simulator: see `SimTransfersUpTo`.

*The length of the commitment hash.* The paper's hash has `2κ` bits, 384 at this parameter set. The engine's has 256. The term of Game 4 is written here with 256. It is then the largest of the random-oracle terms of signing.

*The number of attempts.* The factor is bounded only while the number of signing calls stays below about `1/ε`. Section 9.

The lemma is a statement about the given parameters, simulator and terms. Without its premises it is false for badly chosen parameters, for example a response function that reveals the piece; the premises name what excludes them. The premises are proven for a model of the signing code, each but `ShortLaw`, which stays a premise (`Group101Proof.Engine.engine2_premises`, under a finite `negl`). The model assumes what the section "What the model takes from the signing code" lists, and none of that is proven of the signing code itself.

### Lemma (b): what the final step reduces to

**`lemmaFinalStep`.** It takes the simulator, the reductions, two budgets `qS` and `qRO` and a term `delta`. For every adversary of the ideal game that starts at most `qS` signing attempts and makes at most `qRO` hash queries:

    simAdvantage ≤ keyOnlyAdvantage + pieceMLWE + pieceMLWE + delta

The proposition carries two premises: `SimTransfersUpTo sim R.toUniformKey qS qRO delta` and `KeygenLaw S`. Each is needed: without the first, a simulator whose answers to the hash have nothing to do with the hash of the game makes the left side 1 and the right side less, whatever the term below 1; without the second, a key generation that leaves a trace in the oracle makes the game of ML-DSA impossible to win while the simulated game is easy.

With the honest signer simulated, a forgery under a key whose honest part is the partial public key of a dealer-drawn piece, and whose two other parts are any vectors fixed in advance, reduces to a forgery of ML-DSA-65 by a forger that is given the public key only and asks for no signature, and to Module-LWE for a key piece, twice.

**`lemmaFinalStepUniform`, `uniformKeyStep`.** The same step in two halves. The first half ends in the uniform-key game, at the cost of one Module-LWE step: it is Game 12 of the paper. It takes the same budgets and term, carries the one premise `SimTransfersUpTo sim R.toUniformKey qS qRO delta`, and has `delta` in its bound; key generation does not occur in it. The second half goes from the uniform-key game back to ML-DSA-65 itself, at the cost of the second Module-LWE step: it is Game 13 of the paper and its conclusion. It carries the one premise `KeygenLaw S` and has no term. The two halves together give `lemmaFinalStep`; this is `Group101Proof.lemmaFinalStep_of_halves`.

**How the step goes. It is proven for named programs (`Group101Proof.lemmaFinalStep_final`), with the plain game of ML-DSA-65 as its final term.**

*Why it holds.* The paper's Games 12 and 13 and its conclusion are this step for a dealer, and they use the partial public keys of the other secrets as vectors only. In the simulated game the honest piece is used once, to compute the honest partial public key. Replacing that vector by a uniform one is a Module-LWE step in which the distinguisher is given the vector in full. The adversary's two vectors were fixed before the honest piece was drawn, so the sum of a uniform vector and the adversary's two vectors is uniform, and the adversary's choice gives it nothing. This is where the ideal key generation does its work: the order of events is part of the definition. A uniform vector is the same as a uniform high part with a low part drawn uniformly given the high part. A second Module-LWE step replaces the high part by that of a single-signer key and leaves the low part as it was. What remains is a forger that is handed a public key of ML-DSA-65: it draws a low part itself, subtracts the adversary's two vectors, and has the honest partial public key to publish in full.

*The low part of the key.* The ceremony publishes the honest partial public key in full, and the forger of the standard game holds no low part. The paper's Game 13 removes the difficulty: the low part that is published need not be the true low part of any key. No game in which the forger is given the whole vector is needed.

*Answers written into the hash.* The simulator writes answers into the hash, and the forgery must hold for the hash of the game of ML-DSA-65. The paper handles this before the final step: Game 5 gives a run up when two messages have one message hash, at the cost `Q_H² / 2^512`, and its conclusion then notes that a written answer is never used for a message that was not signed. Here the simulator's flag `failed` plays that part and the cost stands in `simLoss`. The flag does not cover every case when the two hash roles are one function, and the hypothesis on the simulator therefore has a term (see `SimTransfersUpTo`). One case is not covered by what is proven: where the pair of a forgery has its message hash at an input at which the simulator wrote a commitment answer, which the shape of the hash allows for party 0, the forger cannot take that answer from the oracle of the game. `SimTransfersUpTo` for the simulator of the simulation lemma is proven where no commitment input of any party is a message-hash input (`Group101Proof.stepA_upTo`), and not for a scheme in which the two meet.

*The matrix.* The paper's last reduction gives the function that expands the seed the matrix of its challenge, as a random oracle. Here the expansion is a fixed function and Module-LWE is stated with the matrix given by its seed. See `pieceMLWEGame` above.

*A property of the rounding.* The step needs that a vector can be drawn uniformly among those that give a stated public key, and that the public key of single-signer key generation is that of a seed and one dealer-drawn piece (`Laws.piece_key`). Both hold for ML-DSA and are not stated for the abstract parameters. The lemma is false for badly chosen parameters.

### How the pieces fit

The step of the ceremony, the simulation lemma and the final step are joined into `target`. Each proof gives its part of `Reductions`, `Terms` and the simulator as explicit programs. All three are proven for named programs (`Group101Proof.ceremonyStep_proven`, `Group101Proof.lemmaSimulation_paperSim`, `Group101Proof.lemmaFinalStep_final`), and the joining is proven (`Group101Proof.target_of_steps`, and for those programs `Group101Proof.target_paperSim`).

The propositions are stated for programs `R` given from outside. Each can be proven only for particular programs: those a proof names. The hypotheses the propositions carry do not change that; they are what remains to be assumed once the programs are the named ones.

## What each step assumes

Every hypothesis, by name, with the proposition that carries it. Each is a definition in `Statement/Target.lean` and is described in section 6 under "The hypotheses the steps carry".

The step of the ceremony, `ceremonyStep`, assumes three things.

- `SeedPieceLaw S`: a piece derived from a uniform 64-byte seed has the distribution of the dealer's draw.
- `HashCostBound S c`: each algorithm of the scheme that the honest party runs makes at most the number of hash queries that `c` gives for it, on every path and for every input.
- `IdealBudget S c nC qS qRO qROi`: `qROi` is at least twice the sum of the real adversary's hash queries and of what the honest party's operations cost in a whole game.

The simulation lemma, `lemmaSimulation`, takes two shapes as data and assumes seven things.

- `HashShape S` (data): the commitment hash is one query to the oracle, of whose answer it reads 32 bytes, and the challenge is two queries. The inputs of the commitment hash and of the message hash may be the same; an answer at an input of the commitment hash can be made from 32 bytes and a rest, reads back as those 32 bytes, and is uniform when both are; an input of the commitment hash is no input of the challenge hash.
- `RejShape S` (data): the response is a full response, a test on it and the part that is sent, and the commitment of the full response is the commitment of the mask plus the challenge times the partial public key.
- `RejLaw F T short coin`: for every challenge and piece that are `short` together, an accepted full response is at most `M⁻¹` times as likely as a draw of the target, for every event, and the test accepts with probability at least `(1 − ε)·M⁻¹`; and the coin says `true` with probability `M⁻¹`.
- `ShortLaw H T short (K·qS)`: `negl` is at least `K·qS` times the probability that the challenge of a uniform seed is not `short` with a dealer-drawn piece.
- `EntropyLaw H`: a uniform vector is a given vector with probability at most `1/q^(n·k)`; its high part is a given value with probability at most `((2γ2+1)/q)^(n·k)`; a uniform answer of the oracle is a given value of the message hash with probability at most `1/2^512`.
- `TermsSane T`: `ε < 1`, `3/2 ≤ M`, `M` finite, `negl` finite.
- `0 < S.slots`: an attempt has at least one slot.
- `HashCostBound S c`: as in the step of the ceremony.
- `SimBudget S c qS qRO qROs`: `qROs` is at least the adversary's hash queries and what the signer's own operations and the last verification ask the oracle.

Nothing in the statement bounds the work of the simulator. That is not a hypothesis and cannot be one here; section 6 says under `lemmaSimulation` what rule stands in its place.

The first half of the final step, `lemmaFinalStepUniform`, assumes one thing.

- `SimTransfersUpTo sim R.toUniformKey qS qRO delta`: for an adversary within the budgets `qS` and `qRO`, a forgery that the simulator's answers to the hash accept, in a run the simulator did not give up, is no more likely than a forgery of the forger `R.toUniformKey` builds under the hash of the game, plus `delta`.

The second half of the final step, `uniformKeyStep`, assumes one thing.

- `KeygenLaw S`: whatever a program that uses the hash does with a public key, it ends with `true` as often after single-signer key generation as after the draw of a seed and of one dealer-drawn piece.

The final step, `lemmaFinalStep`, assumes both: `SimTransfersUpTo sim R.toUniformKey qS qRO delta` and `KeygenLaw S`.

The paper's theorem in this statement's terms, `paperTheorem`, assumes the seven of the simulation lemma, with the two shapes as data, and the two of the final step: `SimTransfersUpTo sim R.toUniformKey qS qRO delta` and `KeygenLaw S`.

The target, `target`, assumes all of them, eleven in number because `HashCostBound S c` serves two steps: `SeedPieceLaw S`, `HashCostBound S c`, `IdealBudget S c nC qS qRO qROm`, `RejLaw F T short coin`, `ShortLaw H T short (K·qS)`, `EntropyLaw H`, `TermsSane T`, `0 < S.slots`, `SimBudget S c qS qROm qROi`, `SimTransfersUpTo sim R.toUniformKey qS qROm delta` and `KeygenLaw S`, with the two shapes as data.

The structure `Laws S` is assumed by no proposition. Its first property is `SeedPieceLaw`; its second gives `KeygenLaw` when key generation makes no hash query; its third, that a candidate the combination returns passes the standard verifier, is used nowhere.

All of them hold together for one scheme (`Group101Proof.target_hypotheses_satisfiable`; the seven of the simulation lemma alone in `Group101Proof.sim_hypotheses_satisfiable`, and the five of the two other steps for a smaller scheme in `Group101Proof.statement_hypotheses_satisfiable`), so no proposition is true for want of anything that satisfies its premises. In that theorem the simulator for which `SimTransfersUpTo` is shown, for all budgets and every term, is the one that only keeps a table and refuses to sign. For the simulator of the simulation lemma, `Group101Proof.target_stepA_premises_satisfiable` shows the premises of the target together, with the term `qROi / 2^512`, in a scheme in which no commitment input is a message-hash input; `Group101Proof.stepA_upTo` proves `SimTransfersUpTo` for that simulator in every such scheme whose verifier has the shape `VerifyShape`.

## 7. The paper's security notion and the game of this statement

The paper's notion is the game of its Definition 2.1 and Figure 1. It is stated here in this document's own words, and then compared with `realGame` point by point.

**The paper's game.** Public parameters are made. The adversary names the corrupted parties, fewer than the number required to sign. A dealer makes the key. The adversary is given the public key and the pieces of the corrupted parties. It then has the random oracles and one signing oracle for each of the three rounds. A call names the set of signers, the message, the honest party that is to act, and the messages of the previous round for all signers; the honest party runs its round and returns its message, or nothing if its round fails. Every message named in any call to a signing oracle is recorded. The adversary wins if it gives a message that was never recorded with a signature that verifies.

**Point by point.**

1. *Who makes the key.* The paper: a dealer. Here: the ceremony, in which the adversary's two partial public keys are any vectors. This is the difference the statement exists for.
2. *Corruption.* Both fix it before the key is made. The paper lets the adversary name any set of fewer parties than are required; here the adversary is two of three and the honest party is part of its description. For three of three the paper's game allows fewer corrupted parties as well; this statement does not treat that case.
3. *How many honest parties.* The paper: one or more, each reached through the oracles. Here: exactly one.
4. *What the adversary is given.* The paper: the public key and the corrupted pieces. Here: the honest party's long-term public key at the start, and everything else as answers, among them the honest partial public key in full.
5. *Sessions.* The paper has no session identifiers. The honest party keeps a set of open commitments and a call is matched to its state by the commitment itself. Any number of signings may be open at once and the adversary orders all calls. Here sessions have identifiers, each is bound to a message and a context string when it starts, attempts inside a session follow one another, and any number of sessions may be open at once. The paper's adversary may attach the message to a first-round commitment at the second round; here the message is fixed before the first round. The paper's adversary can do more.
6. *Which attempts complete.* In both the adversary decides, after it has seen the honest commitments and so the challenge, whether it asks for the response. In both a refused response is visible.
7. *Single use.* In both a first-round state is used once.
8. *What is signed.* The paper has messages and no context string. Here a pair of a message and a context string is signed, as in FIPS 204.
9. *What a forgery is.* The paper: a message never named in any call to a signing oracle. Here: a pair for which no session was started under that key, the trial pair excluded. The two agree once a pair is read as the paper's message.
10. *The count of signing.* The paper counts calls to the signing oracles and proves its theorem for one slot. Here attempts are counted, each of `K` slots.
11. *The random oracles.* The paper: four separate ones, the commitment hash with `2κ` bits. Here: one family for the hashes of the scheme, as in the engine, a commitment hash of 256 bits over all slots of a party and over `tr` in the place of the public key, and a matrix expansion that is a fixed function.
12. *After the third round.* The paper's adversary combines the responses itself. Here a last query returns what the honest party would return, after the verification gate. It gives the adversary nothing it could not compute.
13. *Many keys.* The paper has one key. Here the adversary runs many ceremonies and signs under the key of each.
14. *Corruption during a run.* The paper states its notion for corruption fixed in advance and remarks that for few parties security against corruption during a run follows by guessing, at a loss it gives as at most 5 bits for up to six parties. This statement does not treat corruption during a run.

On points 5, 6, 7 and 12 the adversary of this statement can do no more than the paper's. On points 1, 4, 8, 10, 11 and 13 the settings differ.

## 8. The paper's key generation without a dealer and the ceremony

The ceremony was built from the outline that the paper gives in its Appendix D. This section says what that outline is, what the paper says about it, and what the ceremony adds or changes.

### The paper's outline

The paper's protocol is for any number of parties and any quorum. A secret belongs to each group of parties of a fixed size; the party of lowest number in a group leads it.

- Round 1. The leader of each group draws a 256-bit value for the group and sends it to the other members over a secure channel. Every party draws a 256-bit random string and broadcasts a hash of its own number and the string.
- Round 2. Every party reveals its string.
- Round 3. Every party checks the hashes, and hashes the joined strings to the matrix seed. The leader of each group hashes the group, the group's value and the joined strings to the group's secret, by a hash that returns a secret of the right distribution directly; it computes the partial public key and broadcasts a hash of the group and the partial public key.
- Round 4. Each leader reveals the partial public keys of its groups. Each other member of a group computes the group's secret and partial public key itself and checks the leader's hash. Every party signs, with a long-term key, the messages of rounds 1 to 3 and its own partial public keys.
- Aggregation. Every signature is verified, every revealed partial public key is checked against its hash, the partial public keys are summed and rounded, and the public key results.

When all parties are required, every group is a single party. There is then no value to send to anyone and no channel is needed, no member checks a leader, and each party's partial public key is its own alone. What remains is: commit to a random string, reveal it, derive the matrix seed and one's own secret, commit to one's partial public key, reveal it and sign the transcript, aggregate. That is the ceremony of the ceremony specification, rounds 1 to 5.

### What the paper says about it

The appendix gives pseudocode and an analysis in words: an outline and no proof. It names two requirements: that the secrets of honest parties have the right distribution, so that they stay short, which is what Game 8 of the paper's proof needs; and that the final public key is pseudorandom, which is what Games 12 and 13 need. For the first it argues that the joined random strings are fixed by commit and reveal, so that the hash gives a fresh secret even when a group's value was chosen in bad faith. For the second it argues that one group has only honest members, that its partial public key looks random to the others, and that commit and reveal with the check of the transcript keep the others from steering the sum.

In the outline, a group with one honest member has its partial public key checked by that member, so it is well formed. With all parties required, every party is a group of its own, and nothing in the rounds shows whether a short piece stands behind the partial public key of a corrupted party. This statement therefore lets the adversary's two partial public keys be any vectors.

This statement also covers an adversary that reveals last, sees the key that would result, and stops. The factor `nC` is the cost of that adversary.

### What carries over to `ceremonyStep`, and what does not

- The two requirements carry over as the shape of the proof. The first is `Laws.seed_piece`, which the step carries as `SeedPieceLaw`. The second is the ideal key generation followed by lemma (b).
- The argument for the distribution of an honest secret carries over: a hash of a private value and the joined strings, asked at a point the adversary cannot have asked.
- The argument for the public key carries over, and the statement makes it exact by the order of events in `idealKeyGen`, where the adversary's vectors are fixed before the honest piece is drawn, and by `ceremonyLoss`, which counts the ways the random oracle can fail to enforce that order.
- `ceremonyLoss` and the factor `nC` are the bound of this proof for the step (`Group101Proof.ceremonyStep_proven`).
- That the key cannot be steered holds here up to the adversary that stops a run after it has seen the key, and the factor `nC` pays for that adversary.

**The ideal key generation stands as it is.** The paper's two requirements are what `idealKeyGen` states: an honest piece of the dealer's distribution, and the other partial public keys fixed before anything that depends on it. Nothing in the appendix calls for a different definition. One thing in Appendix G confirms a choice already made: the ideal adversary is handed the honest partial public key in full, and Game 13 shows that a proof can afford this.

### What the ceremony adds or changes, and what each does to the proof

1. *A label for each use of the hash.* The paper uses one hash for both kinds of commitment and separate ones for the seed and the secret. The ceremony has seven labels in one function. Helps: an input under one label is never an input under another, which the statement's oracle has by construction.
2. *The ceremony context in every hash.* The identifier, the group label and the three long-term public keys are hashed to a context that is the first part of every later input. Added by the ceremony. Helps: two ceremonies with different contexts have no hash input in common, which is what lets a proof pick one ceremony and run the others honestly. The statement lets the adversary use an identifier twice and carries a term for two ceremonies with the same honest random string.
3. *The party number in each commitment.* The paper has it too. The same.
4. *A private value that is never sent.* In the paper the value of a group goes to its members. With all parties required it stays with its party. Helps: no channel between parties has to be assumed secret.
5. *The secret from a seed.* The paper lets the hash return a secret directly. The ceremony hashes to a 64-byte seed and expands it as the dealer of the adopted code does. Neutral, given `Laws.seed_piece`, which `ceremonyStep` carries as the premise `SeedPieceLaw`.
6. *Post-quantum long-term keys for the transcript signature.* The paper leaves the long-term signature open. The ceremony uses ML-DSA-65 with a reserved context string. Neutral for unforgeability against two corrupted parties: no term for the long-term key appears in the target. It is what agreement between two honest parties would rest on. It complicates the proof in one respect: the long-term signature uses the same hash function as the threshold scheme, so a simulator that writes answers into that hash must leave the long-term signature working, and the reduction's own long-term operations cost hash queries (`qROi`, with `HashCostBound` and `IdealBudget`).
7. *The signed message.* The paper signs the messages of rounds 1 to 3 with the party's partial public keys. The ceremony signs a hash of the same. The same, up to a collision of the hash.
8. *The check of the encoding.* A partial public key with a coefficient outside the field is refused. Added by the ceremony. Helps: a vector has one encoding, so a commitment binds the vector.
9. *Each party checks its own values too.* Neutral.
10. *The trial signature of round 6.* Added by the ceremony. It is there so that a party does not accept a key that cannot sign. For unforgeability it is one more signing session, on a fixed message, before any other. The statement counts the trial pair as signed and lets the honest party sign other messages without waiting for it, which gives the adversary more than the engine does. Neutral for the bound; it complicates the model by one reserved pair.
11. *The record.* Public values only, the three partial public keys in full among them. Neutral: all of it was sent in the clear before. Not modelled.
12. *The rule for outcomes that differ, and the unaccepted key.* Added by the ceremony. With one honest party it does not bear on unforgeability. It would complicate a proof of agreement between two honest parties. Not modelled.
13. *The envelope, the single use of a ceremony, no message sent twice, the overwriting of secrets.* Added by the ceremony. Neutral in a model with corruption fixed in advance. Not modelled, except that `k_i` is dropped after round 3.
14. *The width of `tr`.* The paper writes 256 bits; the ceremony and FIPS 204 have 64 bytes. Neutral.

## 9. The number of signing attempts

The paper's Theorem 3.2 states its result for up to `Qs` calls to the signing oracles, with `Qs = 2 / (K·I)`, where `I` is the regularised incomplete beta function at `1 − 1/φ²` with parameters `(n(k+ℓ)+1)/2` and `1/2`. Since twice `ε` is that same value, `Qs = 1/(K·ε)`: the number of attempts of `K` slots for which the factor of Game 10 stays below a small constant.

What this proof takes, and what it proves, for the model of the scheme:

- The bound `B` on the length of a challenge times a key piece is that of the paper's Section 3.4: 931.45 for three parties with all three required at ML-DSA-65. It is taken as a premise (`ShortLaw`, with the predicate `Group101Proof.Engine.shortB`).
- `ε` is `2^-80`. This is proven by counting grid points in whole numbers (`Group101Proof.Engine.acceptBound_engine`).
- `M` is the quotient of the numbers of grid points of the two balls, of radii 510577 and 510387. It is proven to be at least `(5049/5000)^104`, which is more than 2.757 (`Group101Proof.Engine.card_ball_ratio_lower`). It is not the number `(510577/510387)^2816` that the statement names `engineM`. An upper bound of the quotient is not proven.
- `(3M−2)/(M−1)` is `3 + 1/(M−1)`. With `M` at least 2.757 it is therefore at most 3.57.

**What the numbers mean.** The factor `(1 + 2ε/(1−ε))^Q` stays below a small constant only while the number `Q` of signing calls is far below `1/ε`. The additive term of the bound is `(3M−2)/(M−1)·2ε/(1−ε)` for every signing call, and an attempt of 9 slots is 9 calls. These are bounds of a proof and not attacks. The quantity `ε` is taken for the longest vector the bound `B` allows.

In numbers, for the model: the additive term of one attempt of 9 slots is at most `9 · 3.57 · 2ε/(1−ε)`, which is below `6 × 10^-23`. Added over the attempts of a key, whoever causes them, it stays below one in a trillion for the first 18 billion attempts, and the factor `(1 + 2ε/(1−ε))^Q` is then below `1 + 10^-12`. At the radius 510504 of the paper's Appendix A the count of this proof gave `2^-30` for `ε`, and the paper's own formula gives about `2^-36`; with either value the additive term reaches one in a million within fewer than 500 signatures. That is why the radius of the masks is 510577.

## What the model takes from the signing code

The theorem for the scheme is about a model, `Group101Proof.Engine.engineModel2`. Each line below is one thing the model takes as given. None is proven of the signing code: the theorem is about the model.

1. SHAKE-256, where the scheme uses it for the commitment hash, the message hash and the challenge hash, is one random function from byte strings to 64 uniform bytes. The three hashes read the first 32 bytes, all 64 and the first 48.
2. The other uses of SHAKE-256 are fixed functions: the matrix of a seed, the key piece of a 64-byte seed, SampleInBall, the hash `tr` of a public key, and the mask and the private seed of long-term signing. No theorem uses a property of them.
3. The dealer's draw of the model is the key piece derived from 64 uniform bytes. The paper's dealer draws a piece uniformly from the box of the standard. The model takes the first in the place of the second.
4. The sampler of the model is ideal: it draws the masks of an attempt uniformly and independently among the points of a fine grid in the weighted ball. The sampler of the signing code computes in floating point, and the model takes the ideal sampler in its place.
5. The arithmetic of the model is exact: the sum, the sum of squares, the comparison with the squared radius and the rounding.
6. The model rounds a value half upward, and its grid has no point half way between two integers.
7. The packing of a vector into 4,416 bytes and of a high part into 768 bytes is one-to-one, as FIPS 204 specifies for canonical values, and a value that is not canonical is refused.
8. The long-term signature has a ceiling of 64 on its attempts and returns a fixed value at the ceiling.
9. Key generation of the model draws independent values where the key generation of FIPS 204 derives its values from one seed by SHAKE-256. The derivation of a key piece in the ceremony is the derivation of the secret vectors in the key generation of FIPS 204.
10. The verification, the long-term signing, the combination and the rounding functions of the model follow FIPS 204 and the signing code, and are taken to compute what these compute.
11. A mask coordinate of the model is read modulo q. The weighted ball lies inside the range of the centred values: 6 times 510577 is below q/2.
12. The rejection parameter of the theorem is the quotient of two counts of grid points, and not the number `(510577/510387)^2816`. Section 9 says what is proven of the quotient.
13. A response of the model is a vector modulo q and a signature is its three parts. The byte packing of responses, public keys and signatures is not in the model.
14. Whether a string is an input of the commitment hash is decided in the model by classical choice and not by a parser.
15. The signing code carries the byte `0xC1` in the three places that compute the commitment hash: the two routines of round 1 and the check of the opened commitments in round 3. The model has that layout: the input of its commitment hash is `tr`, the byte `0xC1`, the number of the party and the nine packed commitments.
16. A message hash is taken over `tr`, the byte `0x00`, the length of the context, the context and the message, which is the form of FIPS 204. The model has no message hash of another form.
17. A signature of the model is a structured value and always decodes, so the verifier of the model always asks the message hash and the challenge hash.
18. The pre-hash form of the standard is not in the model.

Beside these, the bound on the length of a challenge times a key piece is a premise of the theorem (`ShortLaw`), as section 9 says.

## Everything left out of the model, in one list

1. The envelope and its checks.
2. The byte layout of every value, and the encoding of hash inputs.
3. The fault codes, the party a fault names, and the order of checks.
4. Timeouts, deadlines and missing messages, except as the adversary's choice not to ask.
5. The trial signature as a condition of acceptance; the unaccepted key; acceptance from the record of another party.
6. The record and its two verifications.
7. The overwriting of secrets, beyond dropping `k_i` after round 3.
8. Corruption during a run, and corruption of fewer than two parties.
9. Agreement between two honest parties.
10. The transport and who sent an envelope.
11. Side channels, and the floating-point arithmetic of the sampler. The scheme's sampling is a parameter.
12. Quantum queries to the hash.
13. Robustness.
14. The work done by the reductions.
15. The hash `tr` of the public key as a random oracle: it is a fixed function in the model.
16. Any number of parties other than three, and any quorum other than all three.
17. The function that expands the matrix seed as a random oracle: it is a fixed function in the model, and a random oracle in the paper's proof.
18. The case of one corrupted party and two honest ones, which the paper's game allows.

## The ceremony specification and the signing code

For the parts of the ceremony that are modelled, rounds 1 to 5 and the trial message, no disagreement between the ceremony specification and the signing code was found. The comparison rests on a reading of the code and of its documents. It is not a proof.

Two matters are recorded for completeness. The ceremony specification says "A new ceremony needs a new one" of the ceremony identifier. That is a duty of the caller, and the model lets the adversary use an identifier as often as it likes. The second is between the paper and the engine: the commitment hash takes the whole public key in the paper and the value `tr` in the engine, as said in section 3.
