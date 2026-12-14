/-
The statement, part 1: the parameters and the hash.

Nothing is proven in this file. It fixes the vocabulary of the statement: the three parties, the
byte strings, the algorithms that are taken as given (ML-DSA-65 and the published threshold
scheme), and the one hash `H` of the ceremony as a random oracle whose labels are kept apart.

Sources. "The ceremony specification" is the specification of the ceremony of the signing
engine, `spec/ceremony.md`. "The paper" is "Efficient Threshold ML-DSA", 35th USENIX Security
Symposium, 2026, in its full version. Every definition names the place it stands for.
`docs/statement.md` explains each one.
-/
import LatticeCrypto.MLDSA.Params
import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

/-- The three parties. The ceremony specification, "What the ceremony does": "Three parties,
numbered 0, 1 and 2". -/
abbrev Party := Fin 3

/-- A string of 32 bytes: a ceremony identifier, a random string, a commitment, a matrix seed.
The ceremony specification gives each of these as 32 bytes. -/
abbrev B32 := MLDSA.Bytes 32

/-- A string of 64 bytes: the ceremony context, the seed of a key piece, a hashed transcript.
The ceremony specification gives each of these as the first 64 bytes of the hash. -/
abbrev B64 := MLDSA.Bytes 64

/-- **The parameters of the statement.** Everything the statement takes as given enters here, as a
field. Nothing in this structure is assumed to have any property: a property the proofs need
is a separate proposition (`Group101Proof.Statement.Laws`), never a field.

* The types stand for the byte formats of FIPS 204 and of the paper. The byte layout is not
  modelled.
* `roSpec` is the family of hash functions that ML-DSA and the threshold scheme use themselves
  (the paper's `H` and `H_cmt`). The statement runs them as random oracles, as Theorem 3.2 of the
  paper does ("in the ROM").
* `mldsa` is single-signer ML-DSA-65 as a signature scheme of the library VCVio: key generation,
  signing, and the standard verifier of FIPS 204. Its messages are pairs of a message and a
  FIPS 204 context string.
* The remaining fields are the algorithms of the paper's Figures 5, 6 and 7 for three parties with
  all three required, and the two derivations of the ceremony specification, round 3 and round 5. -/
structure Scheme where
  /-- Messages to be signed. -/
  Msg : Type
  /-- FIPS 204 context strings (a signing session is bound to one context string). -/
  Ctx : Type
  /-- The caller's group label (the ceremony specification, "Inputs of party i": "`group`: the
  caller's group label"). -/
  Group : Type
  /-- ML-DSA-65 public keys, the group key and the long-term keys alike (the ceremony specification:
  "an ML-DSA-65 public key of 1,952 bytes"). -/
  PK : Type
  /-- Long-term private keys (the ceremony specification: "Its own long-term transcript private
  key"). -/
  LSK : Type
  /-- ML-DSA-65 signatures (the ceremony specification: "an ML-DSA-65 signature of 3,309 bytes"). -/
  Sig : Type
  /-- Vectors of 6 polynomials modulo q. A partial public key `t_i` and a commitment `w_i` of the
  signing protocol are such vectors (the ceremony specification, round 3, step 6; the paper, Figure
  6, line 2 of `ShareSign_1`). An element of this type is any vector of the right shape. -/
  Rk : Type
  /-- A key piece `(s1, s2)` (the ceremony specification, round 3, step 5). -/
  Piece : Type
  /-- The secret randomness `r_i` of one slot of one signing attempt (the paper, Figure 6,
  line 1 of `ShareSign_1`). -/
  Mask : Type
  /-- The challenge `c` of one slot (the paper, Figure 6, line 10 of `ShareSign_3`). -/
  Chal : Type
  /-- The response `z_i` of one party in one slot (the paper, Figure 6, line 16 of
  `ShareSign_3`). -/
  Resp : Type
  /-- The inputs of the hash functions of ML-DSA and of the threshold scheme. -/
  ιRO : Type
  /-- The hash functions of ML-DSA and of the threshold scheme, as oracles. -/
  roSpec : OracleSpec.{0, 0} ιRO
  /-- The number of parallel slots `K` of one signing attempt (the paper, Table 2: "Number of
  parallel protocol repetitions"). The engine runs 9. -/
  slots : ℕ
  /-- The attempt ceiling of a signing session (the ceremony specification, round 6: "the attempt
  ceiling is that of signing, 64"). -/
  maxAttempts : ℕ
  [decMsg : DecidableEq Msg]
  [decCtx : DecidableEq Ctx]
  [decGroup : DecidableEq Group]
  [decPK : DecidableEq PK]
  [decSig : DecidableEq Sig]
  [decRk : DecidableEq Rk]
  /-- Partial public keys are added "coefficient by coefficient modulo q" (the ceremony
  specification, round 5). -/
  [addRk : AddCommGroup Rk]
  /-- A vector can be drawn uniformly. Used only to state the Module-LWE game of the key piece. -/
  [sampRk : SampleableType Rk]
  [decRO : DecidableEq ιRO]
  [sampRO : ∀ t, SampleableType (roSpec.Range t)]
  /-- Single-signer ML-DSA-65: key generation, signing and the standard verifier (FIPS 204). -/
  mldsa : SignatureAlg (OracleComp (unifSpec + roSpec)) (Msg × Ctx) PK LSK Sig
  /-- The context string of the transcript signature (the ceremony specification: "the context
  string `AER-G101-DKG`"). -/
  ctxDKG : Ctx
  /-- The context string of the trial signature (the ceremony specification, round 6: "the FIPS 204
  context string is `AER-G101-TRIAL`"). -/
  ctxTrial : Ctx
  /-- A 64-byte hash output read as a message to be signed (the ceremony specification, round 4,
  step 3 and round 6). -/
  msgOfHash : B64 → Msg
  /-- The derivation of a key piece from a 64-byte seed (the ceremony specification, round 3, step
  5: "exactly as the trusted dealer of the adopted code derives a piece from a 64-byte seed"). -/
  expandPiece : B64 → Piece
  /-- How the dealer of the paper draws one piece (the paper, Figure 5, `RSS`, line 2:
  "s_I ← χ"). -/
  dealerPiece : ProbComp Piece
  /-- The partial public key of a piece under the matrix of seed `rho` (the ceremony specification,
  round 3, step 6: "`t_i = A·s1 + s2`"). -/
  partialKey : B32 → Piece → Rk
  /-- The public key of a matrix seed and a summed vector (the ceremony specification, round 5:
  "rounds the sum as ML-DSA does (Power2Round, keeping the high part t1), and packs
  `rho ‖ t1`"). -/
  publicKey : B32 → Rk → PK
  /-- The 64-byte value `tr` of a public key (the ceremony specification, round 5: "It sets `tr` to
  SHAKE-256 of those 1,952 bytes, 64 bytes, as ML-DSA does"). It is a fixed function here, not an
  oracle. -/
  trOf : PK → B64
  /-- The draw of the secret randomness of one slot (the paper, Figure 6, `ShareSign_1`, line 1:
  "r_i ← χ_r"). -/
  sampleMask : ProbComp Mask
  /-- The draw of the distribution `χ_z` that an accepted response is to follow (the paper,
  Table 2: `χ_z` is made as `χ_r` is, with the target radius `r` in the place of the radius `r'`).
  The signing protocol never draws from it. It is here so that the Module-LWE problem for `χ_z`,
  which the paper's Theorem 3.2 names, can be stated. -/
  sampleTarget : ProbComp Mask
  /-- The commitment of one slot (the paper, Figure 6, `ShareSign_1`, line 2: "w_i := [A I]·r_i"),
  under the matrix of seed `rho`. -/
  commit : B32 → Mask → Rk
  /-- The commitment hash of round 1 (the paper, Figure 6, `ShareSign_1`, line 3:
  "cmt_i = H_cmt(vk, i, w_i)"). One hash covers all the slots of a party. Its first argument is
  the 64-byte value `tr` and not the whole public key: the engine hashes `tr`, the party number
  and the commitments, and the public key enters only through `tr`. This hash and the hash inside
  `challenge` are computations over the one oracle family `roSpec`; they are not given two
  independent oracles. -/
  hashCommit : B64 → Party → (Fin slots → Rk) → OracleComp (unifSpec + roSpec) B32
  /-- The challenge of one slot from `tr`, the message, the context string and the summed
  commitment (the paper, Figure 6, `ShareSign_3`, lines 6 to 10: "μ := H(tr‖msg)",
  "c̃ := H(μ‖w_⊤)", "c := SampleInBall(c̃)"). -/
  challenge : B64 → Msg → Ctx → Rk → OracleComp (unifSpec + roSpec) Chal
  /-- The response of one party in one slot, or nothing when the party rejects locally (the paper,
  Figure 6, `ShareSign_3`, lines 12 to 14: "z_i ← HRej(c·s_i, r, r', ν, M; r_i)", "if z_i = ⊥ then
  abort"). -/
  respond : Chal → Piece → Mask → ProbComp (Option Resp)
  /-- The candidate signature of one slot from the three commitments and the three responses, or
  nothing when a test of the combination fails (the paper, Figure 7, `Combine`). -/
  combine : PK → Msg → Ctx → (Party → Rk) → (Party → Resp) →
    OracleComp (unifSpec + roSpec) (Option Sig)

attribute [instance] Scheme.decMsg Scheme.decCtx Scheme.decGroup Scheme.decPK Scheme.decSig
  Scheme.decRk Scheme.addRk Scheme.sampRk Scheme.decRO Scheme.sampRO

variable (S : Scheme)

/-- The slots of one signing attempt (the paper, Section 3: "each party i produces K
commitments"). -/
abbrev Slot := Fin S.slots

/-- The computations of ML-DSA and of the threshold scheme: uniform sampling and the scheme's own
hash oracles. -/
abbrev SchemeComp := OracleComp (unifSpec + S.roSpec)

/-- **The transcript of rounds 1 to 3.** The ceremony specification, round 4, step 1:
"`transcript = ctx64 ‖ c_0 ‖ c_1 ‖ c_2 ‖ r_0 ‖ r_1 ‖ r_2 ‖ d_0 ‖ d_1 ‖ d_2`". The fields are kept
apart; the byte layout is not modelled. -/
structure Transcript where
  /-- The ceremony context `ctx64`. -/
  ctx : B64
  /-- The three commitments to the random strings. -/
  c : Party → B32
  /-- The three random strings. -/
  r : Party → B32
  /-- The three commitments to the partial public keys. -/
  d : Party → B32
deriving DecidableEq

/-- **The inputs of the hash `H`, one constructor for each label of the ceremony specification.**
The ceremony specification, "The hash H": "`H(label, n, part_1, ..., part_k)`", with the table of
seven labels. Two inputs under different labels are different inputs, so the labels are kept apart
as the ceremony specification keeps them. The parts are kept as values; the byte layout of the
ceremony specification (lengths before the label and before each part) is not modelled. -/
inductive HashQuery
  /-- Label `AER-G101-DKG-CTX-V1`: "`ctx64 = H(…, 64, cid, group, lpk_0, lpk_1, lpk_2)`". -/
  | ctx (cid : B32) (group : S.Group) (lpk : Party → S.PK)
  /-- Label `AER-G101-DKG-COMMIT-R-V1`: "`c_i = H(…, 32, ctx64, i, r_i)`". -/
  | commitR (ctx : B64) (i : Party) (r : B32)
  /-- Label `AER-G101-DKG-RHO-V1`: "`rho = H(…, 32, ctx64, R)`", `R = r_0 ‖ r_1 ‖ r_2`. -/
  | rho (ctx : B64) (r : Party → B32)
  /-- Label `AER-G101-DKG-KEYGEN-V1`: "`seed_i = H(…, 64, ctx64, i, k_i, R)`". -/
  | keygen (ctx : B64) (i : Party) (k : B32) (r : Party → B32)
  /-- Label `AER-G101-DKG-COMMIT-T-V1`: "`d_i = H(…, 32, ctx64, i, t_i)`". -/
  | commitT (ctx : B64) (i : Party) (t : S.Rk)
  /-- Label `AER-G101-DKG-TRANSCRIPT-V1`: "`m_i = H(…, 64, transcript, i, t_i)`". -/
  | transcript (tr : Transcript) (i : Party) (t : S.Rk)
  /-- Label `AER-G101-DKG-TRIAL-V1`: "`H(…, 64, ctx64, pk_bytes)`". -/
  | trial (ctx : B64) (pk : S.PK)
deriving DecidableEq

/-- The length of the output of `H` under each label: 32 or 64 bytes, as the ceremony specification
gives it for each use. -/
def HashQuery.Out : HashQuery S → Type
  | .ctx .. => B64
  | .commitR .. => B32
  | .rho .. => B32
  | .keygen .. => B64
  | .commitT .. => B32
  | .transcript .. => B64
  | .trial .. => B64

/-- **The hash `H` of the ceremony as one oracle.** The ceremony specification, "The hash H": "Every
hash of the ceremony is one function". The oracle is run as a random oracle (`worldRuntime`). -/
def cerSpec : OracleSpec.{0, 0} (HashQuery S) := HashQuery.Out S

instance (t : HashQuery S) : SampleableType ((cerSpec S).Range t) := by
  cases t <;> exact inferInstanceAs (SampleableType (MLDSA.Bytes _))

/-- **The oracles of the real world.** Uniform sampling, the hash functions of ML-DSA and of the
threshold scheme, and the hash `H` of the ceremony. Every party and the adversary may query all of
them. -/
abbrev World := unifSpec + (S.roSpec + cerSpec S)

/-- One query to the hash `H` of the ceremony. -/
def hashH (q : HashQuery S) : OracleComp (World S) (HashQuery.Out S q) :=
  liftM ((cerSpec S).query q)

/-- `H` under the label `AER-G101-DKG-CTX-V1` (the ceremony specification, "The ceremony context").
-/
def hCtx (cid : B32) (group : S.Group) (lpk : Party → S.PK) : OracleComp (World S) B64 :=
  hashH S (.ctx cid group lpk)

/-- `H` under the label `AER-G101-DKG-COMMIT-R-V1` (the ceremony specification, round 1). -/
def hCommitR (ctx : B64) (i : Party) (r : B32) : OracleComp (World S) B32 :=
  hashH S (.commitR ctx i r)

/-- `H` under the label `AER-G101-DKG-RHO-V1` (the ceremony specification, round 3, step 3). -/
def hRho (ctx : B64) (r : Party → B32) : OracleComp (World S) B32 :=
  hashH S (.rho ctx r)

/-- `H` under the label `AER-G101-DKG-KEYGEN-V1` (the ceremony specification, round 3, step 4). -/
def hKeygen (ctx : B64) (i : Party) (k : B32) (r : Party → B32) : OracleComp (World S) B64 :=
  hashH S (.keygen ctx i k r)

/-- `H` under the label `AER-G101-DKG-COMMIT-T-V1` (the ceremony specification, round 3, step 7). -/
def hCommitT (ctx : B64) (i : Party) (t : S.Rk) : OracleComp (World S) B32 :=
  hashH S (.commitT ctx i t)

/-- `H` under the label `AER-G101-DKG-TRANSCRIPT-V1` (the ceremony specification, round 4, step 2).
-/
def hTranscript (tr : Transcript) (i : Party) (t : S.Rk) : OracleComp (World S) B64 :=
  hashH S (.transcript tr i t)

/-- `H` under the label `AER-G101-DKG-TRIAL-V1` (the ceremony specification, round 6). -/
def hTrial (ctx : B64) (pk : S.PK) : OracleComp (World S) B64 :=
  hashH S (.trial ctx pk)

/-- A computation of ML-DSA or of the threshold scheme, run in the real world. -/
def liftS {α : Type} (x : SchemeComp S α) : OracleComp (World S) α :=
  liftM x

/-- **How probabilities are taken in the real world.** Sampling is uniform, and every hash, that
of the ceremony and those of the scheme, is a lazily sampled random oracle that starts empty. -/
noncomputable def worldRuntime : ProbCompRuntime (OracleComp (World S)) :=
  ProbCompRuntime.rom (S.roSpec + cerSpec S)

/-- **How probabilities are taken where there is no ceremony.** Sampling is uniform and the hash
functions of the scheme are random oracles. It is the setting of Theorem 3.2 of the paper ("in the
ROM") and of the unforgeability game of ML-DSA in the library. -/
noncomputable def schemeRuntime : ProbCompRuntime (SchemeComp S) :=
  ProbCompRuntime.rom S.roSpec

/-- Run an effectful function on every index below `n`, in order, and collect the results. -/
def finMapM {m : Type → Type} [Monad m] {α : Type} : (n : ℕ) → (Fin n → m α) → m (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let a ← f 0
    let rest ← finMapM n (fun i => f i.succ)
    pure (Fin.cons a rest)

/-- Run an effectful function on the indices below `n` in order and return the first result that
is not empty. The later indices are not run. -/
def firstSomeM {m : Type → Type} [Monad m] {α : Type} :
    (n : ℕ) → (Fin n → m (Option α)) → m (Option α)
  | 0, _ => pure none
  | n + 1, f => do
    match ← f 0 with
    | some a => pure (some a)
    | none => firstSomeM n (fun i => f i.succ)

/-- Run a check for party 0, then 1, then 2, and say whether all three passed. The ceremony
specification, rounds 3 and 5: "for every j, its own included". All three checks are run; which
fault code a failing party reports first is not modelled. -/
def allParties {m : Type → Type} [Monad m] (f : Party → m Bool) : m Bool := do
  let b0 ← f 0
  let b1 ← f 1
  let b2 ← f 2
  pure (b0 && b1 && b2)

end Group101Proof.Statement
