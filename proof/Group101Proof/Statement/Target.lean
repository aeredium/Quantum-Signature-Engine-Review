/-
The statement, part 6: the terms of the bound, the target, and the lemmas it is made from.

Nothing is proven in this file, and nothing in it is a theorem. The target and the lemmas are
definitions of propositions. The proofs are in the other folders, for the programs and the model
given there; `docs/statement.md` explains each definition and says what each step assumes.

The terms are those of the formal unforgeability theorem of the paper (its Appendix G,
Theorem G.1) and of its game hops, Games 2 to 13. Each definition names the game it comes from.
-/
import Group101Proof.Statement.Ideal

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

variable (S : Scheme)

/-! ## The games behind the named terms -/

/-- The distance between the probabilities that a distinguisher answers `true` in the two worlds
of a game with a hidden bit. -/
noncomputable def distinguishAdvantage (G : Bool → SchemeComp S Bool) : ℝ≥0∞ :=
  ENNReal.ofReal |((schemeRuntime S).evalDist (G true) {true}).toReal -
    ((schemeRuntime S).evalDist (G false) {true}).toReal|

/-- **The Module-LWE game of a key piece.** The distinguisher is given the matrix seed and a
vector, which is the partial public key of a piece drawn as the dealer draws it (`real = true`) or
a uniform vector (`real = false`). It is the problem of the paper's Definition 2.3 for the
distribution `χ_s` of a key piece, with the matrix given by its seed. The vector is given in full.
The paper's proof uses it twice (Games 12 and 13). -/
def pieceMLWEGame (D : B32 → S.Rk → SchemeComp S Bool) (real : Bool) : SchemeComp S Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let t ← (if real then (liftM (S.partialKey rho <$> S.dealerPiece) : SchemeComp S S.Rk)
    else (liftM ($ᵗ S.Rk : ProbComp S.Rk) : SchemeComp S S.Rk))
  D rho t

/-- The advantage of a distinguisher in the Module-LWE game of a key piece. -/
noncomputable def pieceMLWEAdvantage (D : B32 → S.Rk → SchemeComp S Bool) : ℝ≥0∞ :=
  distinguishAdvantage S (pieceMLWEGame S D)

/-- **The Module-LWE game of the secret randomness.** The distinguisher is given the matrix seed
and either the commitment of a freshly drawn secret randomness or a uniform vector. It is the
problem of the paper's Definition 2.3 for the distribution `χ_r` (the paper, Table 2), with the
matrix given by its seed. The paper's proof uses it in Games 2, 3 and 9. -/
def maskMLWEGame (D : B32 → S.Rk → SchemeComp S Bool) (real : Bool) : SchemeComp S Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let w ← (if real then (liftM (S.commit rho <$> S.sampleMask) : SchemeComp S S.Rk)
    else (liftM ($ᵗ S.Rk : ProbComp S.Rk) : SchemeComp S S.Rk))
  D rho w

/-- The advantage of a distinguisher in the Module-LWE game of the secret randomness. -/
noncomputable def maskMLWEAdvantage (D : B32 → S.Rk → SchemeComp S Bool) : ℝ≥0∞ :=
  distinguishAdvantage S (maskMLWEGame S D)

/-- **The Module-LWE game of the response distribution.** As `maskMLWEGame`, with the draw of
`χ_z` in the place of the draw of `χ_r`. The paper's proof uses it in Game 9, where the
commitment of a slot the honest party refused is replaced by a uniform vector. -/
def respMLWEGame (D : B32 → S.Rk → SchemeComp S Bool) (real : Bool) : SchemeComp S Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let w ← (if real then (liftM (S.commit rho <$> S.sampleTarget) : SchemeComp S S.Rk)
    else (liftM ($ᵗ S.Rk : ProbComp S.Rk) : SchemeComp S S.Rk))
  D rho w

/-- The advantage of a distinguisher in the Module-LWE game of the response distribution. -/
noncomputable def respMLWEAdvantage (D : B32 → S.Rk → SchemeComp S Bool) : ℝ≥0∞ :=
  distinguishAdvantage S (respMLWEGame S D)

/-- **Unforgeability of ML-DSA-65 with no signing query.** A key pair is made by single-signer
key generation. The forger is given the public key and nothing else of the key, has the hash
oracles and no signing oracle, and must give a message, a context string and a signature that the
standard verifier accepts. This is what the last step of the paper's proof reduces to (Appendix G,
"Conclusion"): its forger is handed the matrix seed and the high part of the vector `t`, asks for
no signature, and passes the forgery on. The low part of `t` is not given to it and it does not
need it: the paper's Game 13 draws the vector `t` uniformly among the vectors with the given high
part. -/
def keyOnlyGame (F : S.PK → SchemeComp S (S.Msg × S.Ctx × S.Sig)) : SchemeComp S Bool := do
  let (pk, _) ← S.mldsa.keygen
  let (msg, ctx, sig) ← F pk
  S.mldsa.verify pk (msg, ctx) sig

/-- The advantage of a forger that is given the public key and asks for no signature. -/
noncomputable def keyOnlyAdvantage (F : S.PK → SchemeComp S (S.Msg × S.Ctx × S.Sig)) : ℝ≥0∞ :=
  (schemeRuntime S).evalDist (keyOnlyGame S F) {true}

/-- **The uniform-key game.** For a uniformly random matrix and a uniformly random vector, the
forger is given both and access to the random oracle, and must give a message and a signature that
verify under the public key derived from them. The matrix is given by a uniform seed, and the vector
is given in full. The paper's proof passes through a key of this kind (Game 12) and does not end
there. -/
def uniformKeyGame (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    SchemeComp S Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let t ← ($ᵗ S.Rk : ProbComp S.Rk)
  let (msg, ctx, sig) ← F rho t
  S.mldsa.verify (S.publicKey rho t) (msg, ctx) sig

/-- The advantage of a forger in the uniform-key game. -/
noncomputable def uniformKeyAdvantage
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) : ℝ≥0∞ :=
  (schemeRuntime S).evalDist (uniformKeyGame S F) {true}

/-! ## The terms of the random oracle in the ceremony -/

/-- **The best chance of guessing an honest partial public key**: the largest probability, over
all matrix seeds and all vectors, that the partial public key of a piece drawn as the dealer draws
it is that vector. -/
noncomputable def partialKeyGuess : ℝ≥0∞ :=
  ⨆ (rho : B32) (t : S.Rk), Pr{let x ← S.partialKey rho <$> S.dealerPiece}[x = t]

/-- The number of queries to the hash `H` that the honest party makes in one ceremony and in the
check of one forgery, at most: 15 in rounds 1 to 5 and 1 for the trial message. -/
def honestHashQueries : ℕ := 16

/-- **The loss of the ceremony in the random-oracle model.** These terms are those of this
proof; the paper states its bound for a key made by a dealer.
`Q` is the number of queries to `H` in the whole game: `qH` by the adversary and at most 16 by the
honest party in each of `nC` ceremonies. The terms, with every commitment 256 bits long:

* `Q^2 / 2^256`: two different inputs of `H` with one output, which would let a commitment be
  opened in two ways;
* `7·nC·Q / 2^256`: in each ceremony, four commitments of the adversary (`c_j` and `d_j` of two
  parties) opened without the opening having been queried before, and three guesses of an honest
  secret before it is revealed (`r_h` under its commitment, `r_h` in the matrix seed, `k_h`);
* `nC^2 / 2^256`: two ceremonies in which the honest party draws the same `r_h`;
* `nC·Q·partialKeyGuess`: in each ceremony, a query on the honest partial public key before it is
  revealed. -/
noncomputable def ceremonyLoss (qH nC : ℕ) : ℝ≥0∞ :=
  let Q : ℝ≥0∞ := (qH + honestHashQueries * nC : ℕ)
  (Q ^ 2 + 7 * nC * Q + (nC : ℝ≥0∞) ^ 2) / 2 ^ 256 + nC * Q * partialKeyGuess S

/-! ## The terms of the paper's theorem -/

/-- The modulus `q` of ML-DSA (FIPS 204). -/
def modulusQ : ℕ := 8380417

/-- The number of coefficients of a vector of the type `Rk` at ML-DSA-65: 256 coefficients in
each of 6 polynomials (the paper's `n·k`). -/
def rkCoeffs : ℕ := 256 * 6

/-- The rounding range `γ2` of ML-DSA-65 (FIPS 204): `(q − 1) / 32`. -/
def gamma2 : ℕ := 261888

/-- The length in bits of the challenge seed of ML-DSA-65 (FIPS 204: 48 bytes; the paper's `2κ`). -/
def chalSeedBits : ℕ := 384

/-- The length in bits of the commitment hash of signing round 1 in the signing engine: 32 bytes.
The paper gives this hash `2κ` bits; the engine's is shorter, and the term below takes the
engine's length. -/
def cmtHashBits : ℕ := 256

/-- **The number of single-slot signing sessions.** The paper proves its theorem for one slot in
an attempt and says that the case of `K` slots follows with `K` times as many calls (Appendix G,
before Theorem G.1). `qS` attempts of `K` slots are counted as `K·qS` calls. -/
def slotSessions (qS : ℕ) : ℕ := S.slots * qS

/-- **The random-oracle terms of signing**, as the paper's Theorem G.1 has them, with `Q` the
number of signing calls and `qRO` the number of hash queries. The paper counts the queries to its
commitment hash and to its message hash apart; the engine has one function for both, so one number
bounds each. In the order of the paper's games:

* Game 2, an honest commitment asked of the commitment hash before it is revealed:
  `Q·qRO / q^(n·k)`;
* Game 3, the input of a challenge asked before the challenge is chosen:
  `qRO·Q²·((2γ2+1)/q)^(n·k)` and `qRO·Q / 2^(2κ)`;
* Game 4, a preimage or a collision of the commitment hash, with 3 signers:
  `(3·Q·qRO + (qRO+Q)²) / 2^(bits of the commitment hash)`;
* Game 5, two messages with one 512-bit message hash: `qRO² / 2^512`. -/
noncomputable def signHashLoss (Q qRO : ℕ) : ℝ≥0∞ :=
  (Q : ℝ≥0∞) * qRO / (modulusQ : ℝ≥0∞) ^ rkCoeffs
    + (qRO : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 * (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs
    + (qRO : ℝ≥0∞) * Q / 2 ^ chalSeedBits
    + (3 * (Q : ℝ≥0∞) * qRO + ((qRO : ℝ≥0∞) + Q) ^ 2) / 2 ^ cmtHashBits
    + (qRO : ℝ≥0∞) ^ 2 / 2 ^ 512

/-- **The three quantities of the paper's theorem that stay named.**

* `eps` is the `ε` of the paper's Lemmas 2.4 and 3.1: the part of the response distribution that
  the rejection test cannot cover. The paper fixes it through a number `φ` by
  `2ε = I_(1−1/φ²)((n(k+ℓ)+1)/2, 1/2)` and `r'² ≥ r² + B² + 2rB/φ`, where `B` bounds the length of
  a challenge times a key piece. The bound is that of the paper's Section 3.4: for three parties
  with all three required at ML-DSA-65 it is 931.45. It is taken as a premise (`ShortLaw`).
* `M` is the rejection parameter of one party, `(r'/r)^(n(k+ℓ))` (the paper, Table 2). Its value
  at the engine's parameters is `engineM`.
* `negl` is the term the paper's theorem writes as negligible. It stands for the chance, in
  Game 8, that a challenge times the honest piece is longer than `B` in one of the signing calls;
  `ShortLaw` ties it to that chance. -/
structure Terms where
  /-- The `ε` of the paper's Lemmas 2.4 and 3.1. -/
  eps : ℝ≥0∞
  /-- The rejection parameter `M` of one party. -/
  M : ℝ≥0∞
  /-- The term the paper's theorem writes as negligible. -/
  negl : ℝ≥0∞

/-- **The rejection parameter at the engine's parameters**: `(r'/r)^(n(k+ℓ))` with `r = 510387`
(the target radius of the paper, Appendix A, parameters for ML-DSA 65, three of three),
`r' = 510577` (the radius of the masks is 510577) and `n(k+ℓ) = 256·11 = 2816`. It is about
2.852. -/
noncomputable def engineM : ℝ≥0∞ := ((510577 : ℝ≥0∞) / 510387) ^ 2816

/-- **The factor of the paper's theorem**: `(1 + 2ε/(1−ε))^Q`, with `Q` the number of signing
calls (Theorem G.1). It comes from Game 10, where the real rejection sampling is replaced by one
that does not use the secret, and the two are compared by a Rényi divergence of infinite order.
The hop of Game 10 itself is written with `(1 + ε/(M−1))^Q`, which is the smaller of the two when
`M` is at least 3/2; the theorem's form is taken here. -/
noncomputable def Terms.renyi (T : Terms) (Q : ℕ) : ℝ≥0∞ :=
  (1 + 2 * T.eps / (1 - T.eps)) ^ Q

/-! ## The programs a proof must supply -/

/-- **The programs a proof must supply.** Each turns an adversary of one game into an adversary of
another. They are parameters: the statement says which inequality must hold for them, and the
proofs give them as explicit programs. The bound means something only if each of them does about
as much work as the adversary it is built from; that is seen on the programs when they are given,
and is not expressed here. The paper's theorem says of its own that they run in about the time of
the adversary. -/
structure Reductions where
  /-- From an adversary of the real game to an adversary of the ideal game: it runs the ceremony
  for the real adversary, reads the adversary's partial public keys from its queries to `H`, and
  picks one ceremony. -/
  toIdeal : Adversary S → IdealAdversary S
  /-- From an adversary of the ideal game to a forger of ML-DSA-65 that is given the public key
  only (the paper's adversary against the unforgeability of ML-DSA, Appendix G, "Conclusion"). -/
  toKeyOnly : IdealAdversary S → (S.PK → SchemeComp S (S.Msg × S.Ctx × S.Sig))
  /-- From an adversary of the ideal game to a forger in the uniform-key game. -/
  toUniformKey : IdealAdversary S → (B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
  /-- From an adversary of the ideal game to a Module-LWE distinguisher for a key piece: the step
  that replaces the honest partial public key by a uniform vector (the paper's Game 12). -/
  toMLWEHonest : IdealAdversary S → (B32 → S.Rk → SchemeComp S Bool)
  /-- From an adversary of the ideal game to a Module-LWE distinguisher for a key piece: the step
  that replaces the uniform sum by a vector whose high part is that of a single-signer key (the
  paper's Game 13). -/
  toMLWEKey : IdealAdversary S → (B32 → S.Rk → SchemeComp S Bool)
  /-- From an adversary of the ideal game to a Module-LWE distinguisher for the secret randomness
  (the paper's Games 2, 3 and 9). -/
  toMLWEMask : IdealAdversary S → (B32 → S.Rk → SchemeComp S Bool)
  /-- From an adversary of the ideal game to a Module-LWE distinguisher for the response
  distribution (the paper's Game 9). -/
  toMLWEResp : IdealAdversary S → (B32 → S.Rk → SchemeComp S Bool)

variable {S}

/-- **The additive loss of replacing the honest signer by a simulator**, as the paper's
Theorem G.1 has it, for `Q` signing calls and `qRO` hash queries:

* the random-oracle terms of signing (`signHashLoss`, Games 2 to 5);
* `Q·(3M−2)/(M−1)` times the sum of the Module-LWE advantage for `χ_r`, the Module-LWE advantage
  for `χ_z`, and `2ε/(1−ε)` (Games 2, 3 and 9). The last of the three is a statistical distance and
  is no hardness assumption. The hop of Game 9 has it multiplied by `Q·M/(M−1)`; it is written
  here under the common factor, which is the larger;
* the term the theorem writes as negligible. -/
noncomputable def Terms.simLoss (T : Terms) (R : Reductions S) (Q qRO : ℕ)
    (A : IdealAdversary S) : ℝ≥0∞ :=
  signHashLoss Q qRO
    + Q * ((3 * T.M - 2) / (T.M - 1)) *
        (maskMLWEAdvantage S (R.toMLWEMask A) + respMLWEAdvantage S (R.toMLWEResp A)
          + 2 * T.eps / (1 - T.eps))
    + T.negl

/-- **The final terms**, as the paper's Theorem G.1 has them: the advantage of a forger of
ML-DSA-65 that is given the public key and asks for no signature, and the Module-LWE advantage for
a key piece, twice (Games 12 and 13). -/
noncomputable def Reductions.finalTerms (R : Reductions S) (A : IdealAdversary S) : ℝ≥0∞ :=
  keyOnlyAdvantage S (R.toKeyOnly A) + pieceMLWEAdvantage S (R.toMLWEHonest A) +
    pieceMLWEAdvantage S (R.toMLWEKey A)

/-! ## The hypotheses the steps carry

The propositions of the section "The target and the lemmas" are false for artificial schemes
when nothing is assumed
(`Proof/Plan.md`, section 4, and `Final/Plan.md`, section 1, give the counter-arguments). Every
assumption they need is a definition of this section, and each proposition names the ones it
uses as premises. None of them changes a game, an advantage or a term of the bound.
`Sim/Plan.md`, section 2, gives the counter-arguments for the simulation lemma. -/

variable (S)

/-- **The law of the seed of a piece** (`Proof/Plan.md`, C1). A piece derived from a uniform
64-byte seed has the distribution of the dealer's draw. It is the field `seed_piece` of `Laws`,
alone: the step of the ceremony uses no other property of the parameters, so it carries this
one and not the whole of `Laws`. The ceremony specification, round 3, step 5 says the derivation is
"exactly as the trusted dealer of the adopted code derives a piece from a 64-byte seed"; the paper,
Figure 5, draws "s_I ← χ". -/
def SeedPieceLaw : Prop :=
  ∀ p : S.Piece,
    Pr{let x ← S.expandPiece <$> ($ᵗ B64 : ProbComp B64)}[x = p] =
      Pr{let x ← S.dealerPiece}[x = p]

/-- **The numbers of hash queries of the scheme's own algorithms** (`Proof/Plan.md`, C2): one
number for each algorithm that the honest party runs and that may query the hash functions of
the scheme. They are numbers only; `HashCostBound` says what they bound. -/
structure HashCost where
  /-- Key generation of the long-term signature. -/
  keygen : ℕ
  /-- Signing with the long-term key (the ceremony specification, round 4). -/
  sign : ℕ
  /-- Verification of a long-term signature (the ceremony specification, round 5). -/
  verify : ℕ
  /-- The commitment hash of signing round 1. -/
  hashCommit : ℕ
  /-- The challenge of one slot. -/
  challenge : ℕ
  /-- The combination of one slot. -/
  combine : ℕ
  /-- The verification gate on one candidate. -/
  gate : ℕ

/-- **The hash queries of the scheme's own algorithms are bounded** (`Proof/Plan.md`, C2). On
every path and for every input, each algorithm makes at most the number of queries to the hash
functions of the scheme that `c` gives for it. One field for each algorithm. The bounds are
uniform in the inputs: an input may be of a type that is not finite. Without such bounds no
number bounds the hash queries of the adversary of the ideal game that runs the honest party's
operations itself. -/
structure HashCostBound (c : HashCost) : Prop where
  keygen : S.mldsa.keygen.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.keygen
  sign : ∀ pk sk m,
    (S.mldsa.sign pk sk m).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.sign
  verify : ∀ pk m sig,
    (S.mldsa.verify pk m sig).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.verify
  hashCommit : ∀ tr i w,
    (S.hashCommit tr i w).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.hashCommit
  challenge : ∀ tr msg ctx w,
    (S.challenge tr msg ctx w).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.challenge
  combine : ∀ pk msg ctx w z,
    (S.combine pk msg ctx w z).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.combine
  gate : ∀ pk msg ctx sig,
    (gate S pk msg ctx sig).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) c.gate

/-- **What the honest party's own operations cost in hash queries, in a whole game**: one key
generation of the long-term signature; in each of `nC` ceremonies one long-term signature
(round 4) and three verifications (round 5); in each of `qS` signing attempts four commitment
hashes (one in round 1, three in the check of round 3) and, for each slot, one challenge, one
combination and one pass through the gate. -/
def honestSchemeCost (c : HashCost) (nC qS : ℕ) : ℕ :=
  c.keygen + nC * (c.sign + 3 * c.verify) +
    qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate))

/-- **The budget of the adversary of the ideal game** (`Proof/Plan.md`, C3). The adversary that
the reduction builds asks the hash functions of the scheme what the real adversary asks and what
the honest party's operations ask, which the reduction runs itself. The factor 2 is there
because the resources of an adversary of the ideal game are one bound for its first stage and
one for its second, on every path, and the moment at which the first stage ends is the real
adversary's choice: each stage may spend the whole. -/
def IdealBudget (c : HashCost) (nC qS qRO qROi : ℕ) : Prop :=
  2 * (qRO + honestSchemeCost S c nC qS) ≤ qROi

/-! ### The hypotheses of the simulation

`lemmaSimulation` is false for artificial schemes when nothing is assumed (`Sim/Plan.md`,
section 2, gives the counter-arguments D3 to D7). What it assumes is named here. Two of the
definitions are data and laws about the scheme (`HashShape`, `RejShape`); the others are
propositions. -/

/-- **The shape of the hash of the scheme** (`Sim/Plan.md`, D3). What it assumes, in plain
words: the commitment hash of signing round 1 is one query to the oracle, at an input from which
the hashed values can be read back, and it reads 32 bytes of the answer; the challenge of a slot
is one query for the message hash `mu`, then one query at an input made of `mu` and the high
part of the summed commitment, whose answer is a seed, then a fixed function `ball` of the seed.
A simulator that sends a commitment hash before the commitment exists, and fixes a challenge
before the commitment is known, writes the answers at these inputs afterwards.

The inputs of the commitment hash and of the message hash are not assumed apart. They are
inputs of one oracle and may be the same input; the answer there is read in part by the
commitment hash (`cmtRead`) and by the message hash (`muRead`). So an answer at an input of the
commitment hash may hold more than the 32 bytes. What is assumed of it: an answer can be made
from 32 bytes and a rest (`cmtAns`), the commitment hash reads the 32 bytes back
(`cmtRead_cmtAns`), and an answer made from uniform 32 bytes and a uniform rest is a uniform
answer (`cmtAns_uniform`). A simulator that writes a commitment answer writes the 32 bytes it
sent with a fresh rest. Nothing is assumed about how the message hash reads such an answer.

The inputs of the message hash and of the challenge hash are not assumed apart either. One
separation is assumed: an input of the commitment hash is no input of the challenge hash
(`cmt_ne_chal`).

In the first model of the scheme (`Engine/Model.lean`) the commitment hash is SHAKE256 of `tr`,
the number of the party as one byte and the packed commitments, with 32 bytes read, and the
message hash is SHAKE256 of `tr`, a zero byte, the length of the context, the context and the
message, with 64 bytes read. For party 0 the two inputs can be the same string in that model, and
the commitment hash is then the first 32 bytes of the message hash; this is why the two are one
oracle here. In the second model (`Engine/Model2.lean`) the input of the commitment hash carries
the byte `0xC1` after `tr`, and no input of the commitment hash is an input of the message hash. The
input of the challenge hash is the 64 bytes of `mu` and the packed high part, 768 bytes at ML-DSA-65
by FIPS 204; an input of the commitment hash is 65 bytes and the packed commitments of all slots,
which are longer. The two lengths differ, and that is the separation assumed; the length of the
packed high part is that of the standard. A message has no limit of
length, so an input of the message hash can have the length of an input of the challenge hash,
and it is the same string when the value `mu` there is the value `tr`. Nothing excludes that
of a value of `mu`, so no separation of the message hash from the challenge hash is assumed.

In the paper: Section 3.1, Figure 6, first round, line 3 (the commitment hash), and third
round, lines 6 to 10 (the message hash, the high part, the seed and the challenge); in the proof
of Appendix G, Games 2 to 5 write into these hashes and count their collisions. The paper has a
separate oracle for each role. -/
structure HashShape where
  /-- The values of the message hash. -/
  Mu : Type
  /-- The high parts of a vector. -/
  High : Type
  /-- The challenge seeds. -/
  Seed : Type
  /-- What an answer at an input of the commitment hash holds beside its 32 bytes. -/
  Rest : Type
  [decMu : DecidableEq Mu]
  [sampSeed : SampleableType Seed]
  [sampRest : SampleableType Rest]
  /-- The input of the commitment hash. -/
  cmtIn : B64 → Party → (Slot S → S.Rk) → S.ιRO
  /-- An answer at an input of the commitment hash, made from its 32 bytes and a rest. -/
  cmtAns : ∀ tr i w, B32 → Rest → S.roSpec.Range (cmtIn tr i w)
  /-- The 32 bytes that the commitment hash reads of an answer at one of its inputs. -/
  cmtRead : ∀ tr i w, S.roSpec.Range (cmtIn tr i w) → B32
  /-- The hashed values, read off an input of the commitment hash. -/
  cmtOf : S.ιRO → Option (B64 × Party × (Slot S → S.Rk))
  /-- The 32 bytes of an answer, for an input of the commitment hash. -/
  cmtVal : (t : S.ιRO) → S.roSpec.Range t → Option B32
  /-- The input of the message hash. It may be an input of the commitment hash. -/
  muIn : B64 → S.Msg → S.Ctx → S.ιRO
  /-- An answer at an input of the message hash as a value `mu`. -/
  muRead : ∀ tr msg ctx, S.roSpec.Range (muIn tr msg ctx) → Mu
  /-- The value `mu` of an answer, for an input of the message hash. -/
  muVal : (t : S.ιRO) → S.roSpec.Range t → Option Mu
  /-- The high part of a vector. -/
  high : S.Rk → High
  /-- The input of the challenge hash. -/
  chalIn : Mu → High → S.ιRO
  /-- A seed as an answer at an input of the challenge hash. -/
  seedAns : ∀ mu hi, Seed → S.roSpec.Range (chalIn mu hi)
  /-- An answer at an input of the challenge hash as a seed. -/
  seedRead : ∀ mu hi, S.roSpec.Range (chalIn mu hi) → Seed
  /-- The challenge of a seed. -/
  ball : Seed → S.Chal
  /-- The commitment hash is the one query, of whose answer it reads 32 bytes. -/
  hashCommit_eq : ∀ tr i w, S.hashCommit tr i w =
    cmtRead tr i w <$> (liftM (S.roSpec.query (cmtIn tr i w)) : SchemeComp S _)
  /-- The challenge is the two queries and the fixed function. -/
  challenge_eq : ∀ tr msg ctx w, S.challenge tr msg ctx w =
    (liftM (S.roSpec.query (muIn tr msg ctx)) : SchemeComp S _) >>= fun a =>
      (liftM (S.roSpec.query (chalIn (muRead tr msg ctx a) (high w))) : SchemeComp S _) >>=
        fun b => pure (ball (seedRead (muRead tr msg ctx a) (high w) b))
  /-- The commitment hash reads the 32 bytes of an answer made from them back, whatever the
  rest. -/
  cmtRead_cmtAns : ∀ tr i w v r, cmtRead tr i w (cmtAns tr i w v r) = v
  /-- An answer made from uniform 32 bytes and a uniform rest is a uniform answer. -/
  cmtAns_uniform : ∀ tr i w (u : S.roSpec.Range (cmtIn tr i w)),
    Pr{let x ← (do
        let v ← ($ᵗ B32 : ProbComp B32)
        let r ← ($ᵗ Rest : ProbComp Rest)
        return cmtAns tr i w v r : ProbComp (S.roSpec.Range (cmtIn tr i w)))}[x = u] =
      Pr{let x ← ($ᵗ S.roSpec.Range (cmtIn tr i w) :
        ProbComp (S.roSpec.Range (cmtIn tr i w)))}[x = u]
  /-- Reading a written seed gives it back. -/
  seedRead_seedAns : ∀ mu hi s, seedRead mu hi (seedAns mu hi s) = s
  /-- Every answer at an input of the challenge hash is a seed written. -/
  seedAns_seedRead : ∀ mu hi u, seedAns mu hi (seedRead mu hi u) = u
  /-- An input of the commitment hash determines the hashed values. -/
  cmtOf_cmtIn : ∀ tr i w, cmtOf (cmtIn tr i w) = some (tr, i, w)
  /-- Only the inputs of the commitment hash are read as such. -/
  cmtIn_of_cmtOf : ∀ t x, cmtOf t = some x → cmtIn x.1 x.2.1 x.2.2 = t
  /-- The 32 bytes of an answer at an input of the commitment hash. -/
  cmtVal_cmtIn : ∀ tr i w u, cmtVal (cmtIn tr i w) u = some (cmtRead tr i w u)
  /-- Only answers at inputs of the commitment hash have 32 bytes read off them. -/
  cmtVal_isSome : ∀ t u, (cmtVal t u).isSome → (cmtOf t).isSome
  /-- The value `mu` of an answer at an input of the message hash. -/
  muVal_muIn : ∀ tr msg ctx a, muVal (muIn tr msg ctx) a = some (muRead tr msg ctx a)
  /-- An input of the message hash determines the pair hashed. -/
  muIn_inj : ∀ tr msg ctx tr' msg' ctx',
    muIn tr msg ctx = muIn tr' msg' ctx' → tr = tr' ∧ msg = msg' ∧ ctx = ctx'
  /-- An input of the challenge hash determines `mu` and the high part. -/
  chalIn_inj : ∀ mu hi mu' hi', chalIn mu hi = chalIn mu' hi' → mu = mu' ∧ hi = hi'
  /-- The inputs of the commitment hash and of the challenge hash are apart. -/
  cmt_ne_chal : ∀ tr i w mu hi, cmtIn tr i w ≠ chalIn mu hi

attribute [instance] HashShape.decMu HashShape.sampSeed HashShape.sampRest

/-- **The shape of the response** (`Sim/Plan.md`, D4). What it assumes, in plain words: the
response of a party in a slot is made in three steps that use no further coin: a full response
`zOf c p m` from the challenge, the piece and the mask; a test `acc` on it; and the part `out`
of it that is sent when the test passes. And the commitment is linear: the commitment of the
full response is the commitment of the mask plus the challenge times the partial public key of
the piece. From the second fact the commitment of a slot can be computed back from the
response, the challenge and the honest partial public key, without the piece.

In the paper: Section 3.1, Figure 6, third round, lines 12 to 16 (the response is the challenge
times the secret plus the randomness, tested by the rejection of Section 2.6, and its first
part is sent); in Appendix G, Games 6 and 7 compute the commitment from the response. -/
structure RejShape where
  /-- The full response of a slot, before the test. -/
  zOf : S.Chal → S.Piece → S.Mask → S.Mask
  /-- The test. -/
  acc : S.Mask → Bool
  /-- The part of the full response that is sent. -/
  out : S.Mask → S.Resp
  /-- A challenge times a vector. -/
  mulc : S.Chal → S.Rk → S.Rk
  /-- The response of the scheme is the tested full response. -/
  respond_eq : ∀ c p m,
    S.respond c p m = pure (if acc (zOf c p m) then some (out (zOf c p m)) else none)
  /-- The commitment of the full response is that of the mask plus the challenge times the
  partial public key. -/
  commit_zOf : ∀ rho c p m,
    S.commit rho (zOf c p m) = S.commit rho m + mulc c (S.partialKey rho p)

variable {S}

/-- **The law of the response** (`Sim/Plan.md`, D5). What it assumes, in plain words, for every
challenge `c` and piece `p` that are `short` together, with the full response `zOf c p m` of a
mask `m` drawn by `sampleMask`, and the target drawn by `sampleTarget`:

* `ratio`: for every event, a full response that passes the test and lies in the event is at
  most `M⁻¹` times as likely as a draw of the target that lies in the event;
* `accept`: the test passes with probability at least `(1 - ε) · M⁻¹`;
* `coin_true`: the program `coin` says `true` with probability exactly `M⁻¹`. It is the coin of
  the sampler that does not use the piece.

`short` is the set of pairs for which the two facts are claimed. `ε` and `M` are those of the
terms, so this is the one hypothesis that ties the numbers of the bound to the scheme.

In the paper: Section 2.6, Lemma 2.3 (the comparison of the two samplers) with Lemma 2.4 (the
hyperball), Section 3.2, Lemma 3.1 (the condition holds for a secret of length at most `B`),
and Appendix G, Lemma G.1 (the bound on acceptance); they are used in Games 9 and 10. Both facts
are finite sums here. For the paper's sampler they follow from a statement about balls in real
space, which is not proven in this repository. -/
structure RejLaw (F : RejShape S) (T : Terms) (short : S.Chal → S.Piece → Prop)
    (coin : ProbComp Bool) : Prop where
  /-- The coin of the ideal sampler has the bias `M⁻¹`. -/
  coin_true : Pr{let b ← coin}[b = true] = T.M⁻¹
  /-- An accepted full response is at most `M⁻¹` times as likely as under the target. -/
  ratio : ∀ c p, short c p → ∀ q : S.Mask → Prop,
    Pr{let z ← F.zOf c p <$> S.sampleMask}[F.acc z = true ∧ q z] ≤
      T.M⁻¹ * Pr{let z ← S.sampleTarget}[q z]
  /-- The test accepts with probability at least `(1 - ε) * M⁻¹`. -/
  accept : ∀ c p, short c p →
    (1 - T.eps) * T.M⁻¹ ≤ Pr{let z ← F.zOf c p <$> S.sampleMask}[F.acc z = true]

/-- **The terms are in the range in which the bound says something** (`Sim/Plan.md`, D6). What
it assumes, in plain words: `ε` is below 1; `M` is at least 3/2 and finite; the term written as
negligible is finite. Below `M = 3/2` the factor `1 + ε/(M - 1)` of one slot is not covered by
the factor `1 + 2ε/(1 - ε)` that `Terms.renyi` uses; the other three conditions keep the bound
finite.

In the paper: Theorem G.1 of Appendix G has the factor in the second form and Game 10 in the
first; Lemma G.1 asks `M > 1` and `ε < 1`. At the engine's parameters `M` is about 2.852. -/
structure TermsSane (T : Terms) : Prop where
  /-- `ε` is below 1. -/
  eps_lt : T.eps < 1
  /-- `M` is at least 3/2. -/
  M_ge : 3 / 2 ≤ T.M
  /-- `M` is finite. -/
  M_top : T.M ≠ ⊤
  /-- The term written as negligible is finite. -/
  negl_top : T.negl ≠ ⊤

/-- **The law of the short challenges** (`Sim/Plan.md`, D6). What it assumes, in plain words:
the term `negl` is at least `Q` times the probability that a challenge made from a uniform seed
is not `short` with a piece drawn as the dealer draws it. `Q` is the number of slot sessions.
With it the pairs of a challenge and the honest piece that the law of the response does not
cover are paid for, once for each slot of each attempt.

In the paper: Section 3.2, the bound `B` on the length of a challenge times a secret, which
holds "with overwhelming probability"; and Appendix G, Game 8, where the game is lost when the
bound fails, at the cost of the number of signing calls times that probability. Here that
probability is tied to the named term `negl`. -/
def ShortLaw (H : HashShape S) (T : Terms) (short : S.Chal → S.Piece → Prop) (Q : ℕ) : Prop :=
  (Q : ℝ≥0∞) *
      Pr{let x ← (do
          let seed ← ($ᵗ H.Seed : ProbComp H.Seed)
          let p ← S.dealerPiece
          return (seed, p) : ProbComp (H.Seed × S.Piece))}[¬ short (H.ball x.1) x.2] ≤
    T.negl

/-- **The sizes that the random-oracle terms of signing use** (`Sim/Plan.md`, D6). What it
assumes, in plain words:

* `rk_guess`: a uniform vector is a given vector with probability at most `1 / q^(n·k)`, the
  number that the first term of `signHashLoss` has (the paper's Game 2);
* `high_guess`: the high part of a uniform vector is a given value with probability at most
  `((2γ2 + 1)/q)^(n·k)`, the number of the second term (the paper's Game 3);
* `mu_guess`: a uniform answer of the oracle, at any input, is read as a given value of the
  message hash with probability at most `1 / 2^512`, the number of the last term (the paper's
  Game 5).

Nothing is asked for the term of the 256-bit commitment hash (the paper's Game 4): by
`HashShape` the 32 bytes that the commitment hash reads of a uniform answer are uniform
(`cmtAns_uniform` with `cmtRead_cmtAns`). Nothing is asked
for the term with the length of the challenge seed either: the game sequence of `Sim/Plan.md`
does not write into the function that turns a seed into a challenge, so it does not use that
term.

In the paper: Appendix G, the bounds of Games 2, 3 and 5, which are stated there for vectors of
`k` polynomials of `n` coefficients modulo `q` and a message hash of 512 bits. The form of the
three fields is the one the lemmas `hidden_input_fresh_of_input_guess` and `collision_bound` of
`Proof/` take. -/
structure EntropyLaw (H : HashShape S) : Prop where
  /-- A uniform vector is a given vector with probability at most `1 / q^(n·k)`. -/
  rk_guess : ∀ x : S.Rk,
    Pr{let u ← ($ᵗ S.Rk : ProbComp S.Rk)}[u = x] ≤ ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹
  /-- The high part of a uniform vector is a given value with probability at most
  `((2γ2 + 1)/q)^(n·k)`. -/
  high_guess : ∀ hi : H.High,
    Pr{let u ← ($ᵗ S.Rk : ProbComp S.Rk)}[H.high u = hi] ≤
      (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs
  /-- A uniform answer is read as a given value of the message hash with probability at most
  `1 / 2^512`. -/
  mu_guess : ∀ (t : S.ιRO) (m : H.Mu),
    Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[H.muVal t u = some m] ≤
      ((2 : ℝ≥0∞) ^ 512)⁻¹

variable (S)

/-- **The budget of the simulation** (`Sim/Plan.md`, D7), in the manner of `IdealBudget`. What
it assumes, in plain words: `qROs` is at least the hash queries of the adversary of the ideal
game, `qRO`, and what the signer's own operations and the last verification ask the oracle in a
whole game: in each of `qS` signing attempts four commitment hashes and, for each slot, one
challenge, one combination and one pass through the gate; and one verification at the end. The
bad events of the simulation are counted against every input the table of the oracle holds when
an answer is written, and the table holds these as well as the adversary's. The random-oracle
terms of the lemma are therefore stated at `qROs`.

In the paper: Theorem G.1 of Appendix G counts the adversary's queries, for separate oracles
and one slot. Here the scheme has one oracle and several slots, so the signer's own queries are
counted as well (`Sim/Plan.md`, section 5, G2 to G5). -/
def SimBudget (c : HashCost) (qS qRO qROs : ℕ) : Prop :=
  qRO + qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) + c.verify ≤ qROs

variable {S}

/-- The first stage of the adversary under the simulator's oracle, from the simulator's first
state: the vectors the adversary chose, its state, and the simulator's state. -/
def chooseRun (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32) :
    ProbComp (((Party → S.Rk) × A.St) × sim.St) :=
  (simulateQ sim.base (A.choose rho)).run sim.init

/-- What follows the first stage in the simulated game, for a given honest partial public key
and public key: the setup of the simulator, the second stage, the verification under the
simulator's oracle, and the test that no session was started on the pair. -/
def simTail (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32) (th : S.Rk) (pk : S.PK)
    (st : A.St) : StateT sim.St ProbComp Bool := do
  sim.setup A.honest rho th pk
  let ((msg, ctx, sig), tr) ← (simulateQ sim.tracked (A.main st th pk)).run ⟨[], []⟩
  let accepted ← simulateQ sim.base (S.mldsa.verify pk (msg, ctx) sig)
  return accepted && !decide ((msg, ctx) ∈ tr.signed)

/-- The same from the outcome `z` of the first stage, with the simulator's flag: the adversary
wins only in a run the simulator did not give up. -/
def simEnd (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × sim.St) (th : S.Rk) (pk : S.PK) : ProbComp Bool := do
  let w ← (simTail sim A rho th pk z.1.2).run z.2
  return w.1 && !sim.failed w.2

/-- The vector the public key is formed from: the three partial public keys summed, with the
honest one in the honest party's place (the ceremony specification, round 5). -/
def keySum (A : IdealAdversary S) (t : Party → S.Rk) (th : S.Rk) : S.Rk :=
  (Function.update t A.honest th) 0 + (Function.update t A.honest th) 1 +
    (Function.update t A.honest th) 2

/-- The sum of the two vectors the adversary chose. -/
def otherSum (A : IdealAdversary S) (t : Party → S.Rk) : S.Rk := keySum A t 0

/-- **The simulated game for a given seed and a given sum.** The first stage runs; the honest
partial public key is the sum less the adversary's two vectors; the public key is that of the
sum. -/
def simGivenSum (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    ProbComp Bool :=
  chooseRun sim A rho >>= fun z =>
    simEnd sim A rho z (t - otherSum A z.1.1) (S.publicKey rho t)

/-- **The simulated game with the key handed in as a uniform seed and a uniform vector.** It is
the uniform-key game as the simulator's world sees it. -/
def simSumGame (sim : SignSimulator S) (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let t ← ($ᵗ S.Rk : ProbComp S.Rk)
  simGivenSum sim A rho t

/-- **The simulator is faithful to the game's oracle, in the exact form** (`Final/Plan.md`,
H-SIM). For the forgers `F A` of the uniform-key game: a win in the simulated game on a
uniform key, in a run the simulator did not give up, is no more likely than a forgery of `F A`
under the game's oracle. No piece and no key distribution occurs. It is false for a simulator
whose oracle has nothing to do with the game's (`Final/Plan.md`, F1).

No proposition of the section "The target and the lemmas" carries this form. It asks an
inequality with no slack of every adversary, and for the simulator of the simulation lemma it
is false for every family of forgers in a scheme that meets every other premise of the target
(`StepA/CounterMain.lean`). The propositions carry `SimTransfersUpTo`, which this form implies
for all budgets and every term. The exact form is kept as the name of what the simulator that
only keeps a table satisfies (`Final/Witness.lean`). -/
def SimTransfers (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) : Prop :=
  ∀ A : IdealAdversary S,
    Pr{let b ← simSumGame sim A}[b = true] ≤ uniformKeyAdvantage S (F A)

/-- **The simulator is faithful to the game's oracle, up to a term, for adversaries within the
budgets** (`Final/PlanAmend.md`). For the forgers `F A` of the uniform-key game and every
adversary of the ideal game that starts at most `qS` signing attempts and makes at most `qRO`
hash queries: a win in the simulated game on a uniform key, in a run the simulator did not give
up, is at most as likely as a forgery of `F A` under the game's oracle, plus `delta`. No piece
and no key distribution occurs. The term `delta` pays for the runs in which an answer the
simulator wrote into the hash is read by the verification of a pair that was not signed; it
enters the bound of every proposition that carries this hypothesis.

For the simulator of the simulation lemma and the forger of `StepA/Forger.lean` it is proven
with `delta = qROs / 2^512`, where `qROs` is the number of `SimBudget`, under a shape of the
verifier and two separations of the inputs of the hash (`StepA/TransferApart.lean`). -/
def SimTransfersUpTo (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) : Prop :=
  ∀ A : IdealAdversary S, A.Bounded qS qRO →
    Pr{let b ← simSumGame sim A}[b = true] ≤ uniformKeyAdvantage S (F A) + delta

variable (S)

/-- **The law of key generation against the oracle** (`Final/Plan.md`, H-KG). Whatever a program
that uses the hash functions of the scheme does with the public key, it ends with `true` as
often after single-signer key generation as after the draw of a seed and of one piece as the
dealer draws it. It is `Laws.piece_key` for observers that use the same oracle as key
generation; `Laws.piece_key` alone does not give it (`Final/Plan.md`, F2). -/
def KeygenLaw : Prop :=
  ∀ f : S.PK → SchemeComp S Bool,
    (schemeRuntime S).evalDist (do
      let (pk, _) ← S.mldsa.keygen
      f pk) {true} =
    (schemeRuntime S).evalDist (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let piece ← (liftM S.dealerPiece : SchemeComp S S.Piece)
      f (S.publicKey rho (S.partialKey rho piece))) {true}

/-! ## The paper's own game, for three parties of three -/

/-- **The adversary of the paper's game.** The paper's notion (Definition 2.1, Figure 1): the
corrupted parties are fixed first, a dealer makes the key, and the adversary is given the public
key and the pieces of the corrupted parties. Here it names the honest party and is given the
matrix seed, the pieces of the two other parties in the order of their numbers after the honest
one, and the public key. -/
structure DealerAdversary where
  /-- The party that stays honest. -/
  honest : Party
  /-- The run, from the matrix seed, the two other pieces and the public key. -/
  main : B32 → S.Piece → S.Piece → S.PK →
    OracleComp ((unifSpec + S.roSpec) + signSpec S) (S.Msg × S.Ctx × S.Sig)

/-- **The paper's game with this statement's signing interface.** The dealer draws a matrix seed
and three pieces (the paper, Figure 5, with one secret for each party when all are required); the
adversary is given the two pieces of its parties and signs with the honest party; it wins with a
signature the standard verifier accepts on a pair for which no session was started. -/
def dealerGame (A : DealerAdversary S) : SchemeComp S Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let p0 ← (liftM S.dealerPiece : SchemeComp S S.Piece)
  let p1 ← (liftM S.dealerPiece : SchemeComp S S.Piece)
  let p2 ← (liftM S.dealerPiece : SchemeComp S S.Piece)
  let p : Party → S.Piece := ![p0, p1, p2]
  let pk := S.publicKey rho (S.partialKey rho p0 + S.partialKey rho p1 + S.partialKey rho p2)
  let key : SigningKey S := ⟨rho, S.trOf pk, pk, p A.honest⟩
  let ((msg, ctx, sig), ss) ←
    (simulateQ ((unifSpec + S.roSpec).passthrough + signImpl S A.honest key)
      (A.main rho (p (A.honest + 1)) (p (A.honest + 2)) pk)).run (SignState.init S)
  let accepted ← S.mldsa.verify pk (msg, ctx) sig
  return accepted && !decide ((msg, ctx) ∈ ss.signed)

/-- The advantage of an adversary in the paper's game. -/
noncomputable def dealerAdvantage (A : DealerAdversary S) : ℝ≥0∞ :=
  (schemeRuntime S).evalDist (dealerGame S A) {true}

/-- **An adversary of the paper's game as an adversary of the ideal game.** In its first stage it
draws the two pieces of its parties as the dealer would and gives their partial public keys; in
its second it runs the dealer adversary with those pieces. The ideal game played by this adversary
is the paper's game: the ideal key generation differs from the dealer only in that the two other
partial public keys may be any vectors, and here they are those of dealer-drawn pieces. -/
def DealerAdversary.toIdeal {S : Scheme} (A : DealerAdversary S) : IdealAdversary S where
  honest := A.honest
  St := B32 × S.Piece × S.Piece
  choose := fun rho => do
    let p1 ← (liftM S.dealerPiece : SchemeComp S S.Piece)
    let p2 ← (liftM S.dealerPiece : SchemeComp S S.Piece)
    let t : Party → S.Rk := Function.update
      (Function.update (fun _ => 0) (A.honest + 1) (S.partialKey rho p1))
      (A.honest + 2) (S.partialKey rho p2)
    return (t, (rho, p1, p2))
  main := fun st _ pk => A.main st.1 st.2.1 st.2.2 pk

/-- **The paper's theorem, for three parties with all three required, in this statement's
terms.** Theorem G.1 of the paper says, for an adversary of its game with `Q` signing calls: the
advantage is at most the additive terms plus the factor times the final terms. Here `Q` is `K`
times the number of attempts, and the bound has one term more: the factor times `delta`, the
term of `SimTransfersUpTo`. This is a definition of a proposition, not proven in this file.
The paper's proof is written for one slot in an attempt and for separate hash oracles;
`docs/statement.md` lists every difference.

It carries the hypotheses of the two lemmas it is made from. From the simulation lemma: the
law of the response (`RejLaw`), the law of the short challenges (`ShortLaw`), the sizes
(`EntropyLaw`), the range of the terms (`TermsSane`), at least one slot, the bounds `c` on the
hash queries of the scheme's own algorithms (`HashCostBound`) and the budget of the simulation
(`SimBudget`), with the shapes `H` and `F` as data; the random-oracle terms are stated at
`qROs`, the number the budget gives. From the final step, through which its final terms are
reached: the simulator `sim` is faithful to the game's oracle for the forgers `R.toUniformKey`,
up to `delta`, for the adversaries within the budgets `qS` and `qRO` of the theorem
(`SimTransfersUpTo`), and the law of key generation holds against the oracle (`KeygenLaw`). -/
def paperTheorem (sim : SignSimulator S) (R : Reductions S) (T : Terms) (H : HashShape S)
    (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost)
    (qS qRO qROs : ℕ) (delta : ℝ≥0∞) : Prop :=
  RejLaw F T short coin → ShortLaw H T short (slotSessions S qS) → EntropyLaw H →
  TermsSane T → 0 < S.slots → HashCostBound S c → SimBudget S c qS qRO qROs →
  SimTransfersUpTo sim R.toUniformKey qS qRO delta → KeygenLaw S →
  ∀ A : DealerAdversary S, A.toIdeal.Bounded qS qRO →
    dealerAdvantage S A ≤
      T.simLoss R (slotSessions S qS) qROs A.toIdeal +
        T.renyi (slotSessions S qS) * R.finalTerms A.toIdeal +
        T.renyi (slotSessions S qS) * delta

/-! ## The target and the lemmas -/

/-- **The target.** For every adversary that makes at most `qH` queries to the
hash `H`, starts at most `nC` ceremonies and at most `qS` signing attempts, and makes at most
`qRO` queries to the hash functions of the scheme, the advantage against the scheme with the
ceremony is at most the sum of:

* the loss of the ceremony in the random-oracle model (`ceremonyLoss`);
* `nC` times the additive loss of the paper's theorem (`Terms.simLoss`), for `K·qS` signing calls;
* `nC` times the factor of the paper's theorem (`Terms.renyi`) times its final terms
  (`Reductions.finalTerms`): unforgeability of ML-DSA-65 with no signing query, and Module-LWE for
  a key piece, twice;
* `nC` times that factor times `delta`, the term of `SimTransfersUpTo`.

`qROm` bounds the hash queries of the adversary of the ideal game that the reduction builds. It
is the real adversary's `qRO` and the queries of the operations that the reduction runs in the
honest party's place; how many those are depends on the scheme's own use of its hash, and
`IdealBudget` relates the numbers. `qROi` is the number at which the random-oracle terms of
signing are counted: `qROm` and what the signer's own operations and the last verification ask
the oracle in the game of the simulation; `SimBudget` relates the two.

The factor `nC` is there because the adversary sees the public key of a ceremony before the
honest party is bound to it, and may let a ceremony fail and start another. This is a definition
of a proposition. It is not proven in this file, and nothing in this file says that it holds.

It carries every hypothesis of the steps it is made from. From the step of the ceremony: the law
of the seed of a piece (`SeedPieceLaw`), the bounds `c` on the hash queries of the scheme's own
algorithms (`HashCostBound`), and the relation of `qROm` to the real adversary's numbers
(`IdealBudget`). From the simulation lemma, with the shapes `H` of the hash and `F` of the
response as data: the law of the response (`RejLaw`), the law of the short challenges
(`ShortLaw`), the sizes (`EntropyLaw`), the range of the terms (`TermsSane`), at least one slot,
and the relation of `qROi` to `qROm` (`SimBudget`); the bounds `c` serve it too. From the final
step: the simulator `sim` is faithful to the game's oracle up to `delta`, for the adversaries
of the ideal game that start at most `qS` signing attempts and make at most `qROm` hash
queries, which are the budgets of the adversary that the step of the ceremony builds
(`SimTransfersUpTo`), and the law of key generation holds against the oracle (`KeygenLaw`). -/
def target (sim : SignSimulator S) (R : Reductions S) (T : Terms) (H : HashShape S)
    (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost)
    (qH nC qS qRO qROm qROi : ℕ) (delta : ℝ≥0∞) : Prop :=
  SeedPieceLaw S → HashCostBound S c → IdealBudget S c nC qS qRO qROm →
  RejLaw F T short coin → ShortLaw H T short (slotSessions S qS) → EntropyLaw H →
  TermsSane T → 0 < S.slots → SimBudget S c qS qROm qROi →
  SimTransfersUpTo sim R.toUniformKey qS qROm delta → KeygenLaw S →
  ∀ A : Adversary S, A.Bounded qH nC qS qRO →
    realAdvantage S A ≤ ceremonyLoss S qH nC +
      nC * (T.simLoss R (slotSessions S qS) qROi (R.toIdeal A) +
        T.renyi (slotSessions S qS) * R.finalTerms (R.toIdeal A)) +
      nC * (T.renyi (slotSessions S qS) * delta)

/-- **The ceremony against the ideal key generation.** What the proof about rounds 1 to 5
shows: an adversary of the real game is turned into an adversary of the ideal game that starts no
more signing attempts and makes at most `qROi` hash queries, and the real advantage is at most
`nC` times the ideal one plus the loss of the ceremony in the random-oracle model. The paper's
appendix on key generation without a dealer gives an outline and no proof, so this step is not one
of the paper's. A definition of a proposition, not proven in this file.

It carries three hypotheses, each needed (`Proof/Plan.md`, section 4): the law of the seed of a
piece (`SeedPieceLaw`), without which the honest piece of the ceremony need not be the dealer's;
the bounds `c` on the hash queries of the scheme's own algorithms (`HashCostBound`), without
which no number bounds the queries of the adversary the reduction builds; and the relation of
`qROi` to the other numbers (`IdealBudget`), without which `qROi` could be too small. -/
def ceremonyStep (R : Reductions S) (c : HashCost) (qH nC qS qRO qROi : ℕ) : Prop :=
  SeedPieceLaw S → HashCostBound S c → IdealBudget S c nC qS qRO qROi →
  ∀ A : Adversary S, A.Bounded qH nC qS qRO →
    (R.toIdeal A).Bounded qS qROi ∧
      realAdvantage S A ≤ nC * idealAdvantage S (R.toIdeal A) + ceremonyLoss S qH nC

/-- **The simulation lemma: the honest signer can be simulated without its piece.** For the
simulator `sim`, which is given the matrix seed, the honest partial public key and the public key
and nothing else, and for every adversary of the ideal game that starts at most `qS` signing
attempts and makes at most `qRO` hash queries: the advantage against the honest signer is at most
the factor of the paper's theorem times the advantage against the simulator, plus the additive
loss of the paper's theorem with its random-oracle terms counted at `qROs`. These are the paper's
Games 2 to 11 with the two other partial public keys the adversary's own choice, any vectors; the
simulator is not given them and no short piece is assumed behind them. The bound is one-sided and
has a factor because the paper compares the real and the simulated responses by a Rényi
divergence. A definition of a proposition, not proven in this file.

It carries seven hypotheses as premises, and takes the two shapes as data (`Sim/Plan.md`,
section 2, gives a counter-argument for each): the shape `H` of the hash (`HashShape`) and the
shape `F` of the response (`RejShape`); the law of the response for the terms, for the pairs of
a challenge and a piece that are `short`, with the coin of the sampler that does not use the
piece (`RejLaw`); the law of the short challenges, at the number of slot sessions (`ShortLaw`);
the sizes that the random-oracle terms use (`EntropyLaw`); the range of the terms (`TermsSane`);
at least one slot; the bounds `c` on the hash queries of the scheme's own algorithms
(`HashCostBound`); and the relation of `qROs` to the other numbers (`SimBudget`).

The proposition is stated for a simulator and programs given from outside. It can hold only for
particular ones, and it counts only for a simulator given as a program whose work is read off
it: a simulator that searches for a piece satisfies it and says nothing (`Sim/Plan.md`, D2). No
hypothesis expresses that. -/
def lemmaSimulation (sim : SignSimulator S) (R : Reductions S) (T : Terms) (H : HashShape S)
    (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost)
    (qS qRO qROs : ℕ) : Prop :=
  RejLaw F T short coin → ShortLaw H T short (slotSessions S qS) → EntropyLaw H →
  TermsSane T → 0 < S.slots → HashCostBound S c → SimBudget S c qS qRO qROs →
  ∀ A : IdealAdversary S, A.Bounded qS qRO →
    idealAdvantage S A ≤
      T.renyi (slotSessions S qS) * simAdvantage S sim A +
        T.simLoss R (slotSessions S qS) qROs A

/-- **The lemma of the final step: what the final step reduces to.** With the honest signer
simulated, a forgery against a key whose honest part is the partial public key of a dealer-drawn
piece and whose two other parts are any vectors the adversary fixed in advance reduces to: a
forgery of ML-DSA-65 by a forger that is given the public key only and asks for no signature, and
Module-LWE for a key piece, twice, plus the term `delta`. These are the paper's Games 12 and 13
and its conclusion. It is stated for the adversaries of the ideal game that start at most `qS`
signing attempts and make at most `qRO` hash queries. A definition of a proposition, not
proven in this file.

It carries two hypotheses, each needed (`Final/Plan.md`, section 1): the simulator is faithful
to the game's oracle for the forgers `R.toUniformKey`, up to `delta`, for the adversaries
within the same budgets (`SimTransfersUpTo`), and the law of key generation holds against the
oracle (`KeygenLaw`). -/
def lemmaFinalStep (sim : SignSimulator S) (R : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞) :
    Prop :=
  SimTransfersUpTo sim R.toUniformKey qS qRO delta → KeygenLaw S →
  ∀ A : IdealAdversary S, A.Bounded qS qRO → simAdvantage S sim A ≤ R.finalTerms A + delta

/-- **The first half of the final step, to the uniform-key game.** With the honest signer
simulated, a forgery reduces to Module-LWE for a key piece, once, and to a forgery in the
uniform-key game (a uniform matrix seed and a uniform vector given in full), plus the term
`delta`. It is the paper's Game 12. It is stated for the adversaries of the ideal game within the
budgets `qS` and `qRO`. A definition of a proposition, not proven in this file.

It carries one hypothesis: the simulator is faithful to the game's oracle for the forgers
`R.toUniformKey`, up to `delta`, for the adversaries within the same budgets
(`SimTransfersUpTo`). Key generation does not occur in this half. -/
def lemmaFinalStepUniform (sim : SignSimulator S) (R : Reductions S) (qS qRO : ℕ)
    (delta : ℝ≥0∞) : Prop :=
  SimTransfersUpTo sim R.toUniformKey qS qRO delta →
  ∀ A : IdealAdversary S, A.Bounded qS qRO →
    simAdvantage S sim A ≤
      uniformKeyAdvantage S (R.toUniformKey A) + pieceMLWEAdvantage S (R.toMLWEHonest A) +
        delta

/-- **From the uniform-key game back to ML-DSA-65 itself.** A forger in the uniform-key game
gives a forger of ML-DSA-65 with the public key only, up to Module-LWE for a key piece, once. It is
the paper's Game 13 and its conclusion. With `lemmaFinalStepUniform` it gives `lemmaFinalStep`. A
definition of a proposition, not proven in this file.

It carries one hypothesis: the law of key generation holds against the oracle (`KeygenLaw`). -/
def uniformKeyStep (R : Reductions S) : Prop :=
  KeygenLaw S →
  ∀ A : IdealAdversary S,
    uniformKeyAdvantage S (R.toUniformKey A) ≤
      keyOnlyAdvantage S (R.toKeyOnly A) + pieceMLWEAdvantage S (R.toMLWEKey A)

/-! ## Properties of the parameters

They are stated here so that they have a name. The propositions above carry what they assume
as premises of their own: `SeedPieceLaw` is the first of the three properties below, and
`KeygenLaw` is the second made strong enough to be used. The structure itself is assumed
nowhere. -/

/-- **Properties of the parameters, named.**

* `seed_piece`: a piece derived from a uniform 64-byte seed has the distribution of the dealer's
  draw. The ceremony specification, round 3, step 5 says the derivation is "exactly as the trusted
  dealer of the adopted code derives a piece from a 64-byte seed"; the paper, Figure 5, draws
  "s_I ← χ".
* `piece_key`: the public key of one dealer-drawn piece under a uniform matrix seed has the
  distribution of a public key of single-signer key generation. The paper, Section 3.1: the
  pieces are "ML-DSA secrets" drawn "from χ_s".
* `combine_verifies`: a candidate that `combine` returns is accepted by the standard verifier. The
  paper, proof of Theorem 3.1: "any signature produced by the scheme is a valid ML-DSA
  signature". -/
structure Laws : Prop where
  seed_piece : ∀ p : S.Piece,
    Pr{let x ← S.expandPiece <$> ($ᵗ B64 : ProbComp B64)}[x = p] =
      Pr{let x ← S.dealerPiece}[x = p]
  piece_key : letI : MeasurableSpace S.PK := ⊤
    (schemeRuntime S).evalDist (Prod.fst <$> S.mldsa.keygen) =
      (schemeRuntime S).evalDist (do
        let rho ← ($ᵗ B32 : ProbComp B32)
        let piece ← (liftM S.dealerPiece : SchemeComp S S.Piece)
        return S.publicKey rho (S.partialKey rho piece))
  combine_verifies : ∀ pk msg ctx w z,
    (schemeRuntime S).evalDist (do
      match ← S.combine pk msg ctx w z with
      | some sig => gate S pk msg ctx sig
      | none => return true) {false} = 0

end Group101Proof.Statement
