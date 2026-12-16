import Group101Proof.Engine.Grid

/-!
# The model of the engine's scheme

`Engine/Plan.md`, section 2, file 3. `engineModel P` is a `Scheme` of the statement that
models ML-DSA-65 with three parties of three, 9 slots, radii 510387 and 510577 and factor 6.

**What the model is and is not.** Its arithmetic is exact and its sampler is ideal
(`Engine/Grid.lean`). It does not contain SHAKE: the one use of SHAKE that the statement runs
as a random oracle is the oracle of the model, with byte strings as inputs and 64 bytes as
answers, and the uses that the statement takes as fixed functions are fields of the parameter
`P : EngineParams`. This is the first model: its commitment
input has no byte `0xC1` after `tr`. It is kept to show why the byte is needed (`cmt_meets_mu`
of `Engine/Hash.lean`). The second model, `engineModel2` of `Engine/Model2.lean`, has the
byte, and that is the layout of the signing code. That the signing code is the second model
is not a theorem;
`Engine/Plan.md`, section 6, lists what it assumes.

**The byte layouts of the three hash inputs** in this first model:

* commitment hash: `tr`, the number of the party as one byte, the nine packed commitments;
  32 bytes are read. The second model (`Engine/Model2.lean`) adds the byte `0xC1` after `tr`;
* message hash (the routine `ComputeMu` of the adopted code): `tr`, a zero byte, the length
  of the context as one byte, the context, the message; 64 bytes are read;
* challenge hash (the routine `ComputeResponses` of the adopted code): `mu`, the packed high
  part; 48 bytes are read, and the challenge is SampleInBall of them.

**The algorithms.** Verification follows FIPS 204, Algorithm 8; long-term signing follows
Algorithm 7 with a ceiling of 64 on its attempts; the combination follows the routine of the signing
code that combines one slot; the commitment, the response and its test follow the routines
`GenThCommitment` and `ComputeResponses` of the adopted code. They were transcribed by hand and were
not run against test vectors. No premise proven in this folder depends on what they compute beyond
the number and the place of their oracle queries, except the commitment and the response,
whose linearity `Engine/Rej.lean` proves.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

noncomputable section

/-! ## Types -/

/-- Byte strings of a fixed length. -/
abbrev Bytes (n : ℕ) : Type := MLDSA.Bytes n

/-- Messages: byte strings. -/
abbrev Msg : Type := List UInt8

/-- Context strings: byte strings of at most 255 bytes (FIPS 204). -/
abbrev Ctx : Type := {l : List UInt8 // l.length ≤ 255}

/-- Public keys: the matrix seed and the high part `t1`, 10 bits a coefficient. -/
abbrev PK : Type := B32 × (Fin 6 → Fin 256 → Fin 1024)

/-- Key pieces: the two vectors `(s1, s2)`. The type does not ask them to be short. -/
abbrev Piece : Type := Vec 5 × Vec 6

/-- Signatures: the 48-byte challenge seed, the response and the hint. -/
abbrev Sig : Type := Bytes 48 × Vec 5 × (Fin 6 → Fin 256 → Bool)

/-- Long-term private keys: the matrix seed, the 32-byte value `K`, the piece and the
vector `t`. -/
abbrev LSK : Type := B32 × B32 × Piece × Vec 6

/-- **The parameters of the model.** The first six are the functions that the standard and
the signing code compute by SHAKE and that the statement takes as fixed functions. Nothing
is assumed of them. The last two are the packings of a vector (23 bits a coefficient, 4,416
bytes) and of a high part (4 bits a coefficient, 768 bytes), assumed one-to-one. -/
structure EngineParams where
  /-- The matrix of a seed: FIPS 204, `ExpandA`, in the coefficient domain. -/
  expandA : B32 → Matrix (Fin 6) (Fin 5) R
  /-- The key piece of a 64-byte seed, derived as the dealer of the adopted code derives it. -/
  expandS : B64 → Piece
  /-- The challenge of a 48-byte seed: FIPS 204, `SampleInBall`. -/
  sampleInBall : Bytes 48 → R
  /-- The 64-byte hash `tr` of a public key, packing included. -/
  trHash : PK → B64
  /-- The mask of long-term signing: FIPS 204, `ExpandMask`. -/
  expandMask : B64 → ℕ → Vec 5
  /-- The private seed of long-term signing from `K`, the fresh 32 bytes and `mu`. -/
  hashPrivate : B32 → B32 → B64 → B64
  /-- The packing of a vector of 6 polynomials, 4,416 bytes. -/
  packW : Vec 6 → Bytes 4416
  /-- The packing of a high part, 768 bytes. -/
  packW1 : HighVec 6 → Bytes 768
  /-- The packing of a vector is one-to-one. -/
  packW_inj : Function.Injective packW
  /-- The packing of a high part is one-to-one. -/
  packW1_inj : Function.Injective packW1

/-- The bytes of a given length are `256^n`. -/
theorem card_Bytes (n : ℕ) : Fintype.card (Bytes n) = 256 ^ n := by
  change Fintype.card (Vector UInt8 n) = 256 ^ n
  rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  norm_num

/-- Powers of powers of two with equal exponents. The numbers stay symbolic. -/
theorem two_pow_pow (a b c d n : ℕ) (h : a * b = c * d) (hn : 2 ^ c = n) :
    (2 ^ a) ^ b = n ^ d := by
  rw [← hn, ← pow_mul, ← pow_mul, h]

theorem two_pow_pow' (a b b' c d m n : ℕ) (h : a * b * b' = c * d) (hm : 2 ^ a = m)
    (hn : 2 ^ c = n) : (m ^ b) ^ b' = n ^ d := by
  rw [← hn, ← hm, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, h]

theorem pow_le_two_pow (x a b c d n : ℕ) (hx : x ≤ 2 ^ a) (h : a * b = c * d)
    (hn : 2 ^ c = n) : x ^ b ≤ n ^ d :=
  (Nat.pow_le_pow_left hx b).trans_eq (two_pow_pow a b c d n h hn)

/-- **The parameters exist**: the two packings can be one-to-one, because a vector has no
more values than 4,416 bytes and a high part no more than 768 bytes. -/
theorem engineParams_nonempty : Nonempty EngineParams := by
  have h1 : Fintype.card (Vec 6) ≤ Fintype.card (Bytes 4416) := by
    rw [card_Vec6, card_Bytes]
    exact pow_le_two_pow q 23 1536 8 4416 256 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Fintype.card (HighVec 6) ≤ Fintype.card (Bytes 768) := by
    rw [card_Bytes, Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_fin]
    exact le_of_eq (two_pow_pow' 4 256 6 8 768 16 256 (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le h1
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le h2
  exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => default, fun _ _ => 0,
    fun _ _ _ => default, e1, e2, e1.injective, e2.injective⟩⟩

/-! ## Bytes of an answer -/

/-- The first 32 bytes of 64. -/
def first32 (a : B64) : B32 := Vector.ofFn fun i : Fin 32 => a.get ⟨i.val, by omega⟩

/-- The last 32 bytes of 64. -/
def last32 (a : B64) : B32 := Vector.ofFn fun i : Fin 32 => a.get ⟨i.val + 32, by omega⟩

/-- 64 bytes from their first 32 and their last 32. -/
def join32 (v r : B32) : B64 :=
  Vector.ofFn fun i : Fin 64 =>
    if h : i.val < 32 then v.get ⟨i.val, h⟩ else r.get ⟨i.val - 32, by omega⟩

/-- The first 48 bytes of 64: the challenge seed of ML-DSA-65. -/
def first48 (a : B64) : Bytes 48 := Vector.ofFn fun i : Fin 48 => a.get ⟨i.val, by omega⟩

/-! ## The oracle and the three inputs -/

/-- The one oracle of the model: byte strings in, 64 bytes out. -/
abbrev roSpec : OracleSpec.{0, 0} (List UInt8) := fun _ => B64

/-- The computations of the model: uniform sampling and the oracle. -/
abbrev EComp : Type → Type := OracleComp (unifSpec + roSpec)

/-- One query to the oracle. -/
def ask (t : List UInt8) : EComp B64 := liftM (roSpec.query t)

/-- The number of a party as one byte. -/
def partyByte (i : Party) : UInt8 := UInt8.ofNat i.val

variable (P : EngineParams)

/-- The input of the commitment hash: `tr`, the party byte, the nine packed commitments. -/
def cmtInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) : List UInt8 :=
  tr.toList ++ (partyByte i :: (List.ofFn fun s => (P.packW (w s)).toList).flatten)

/-- The input of the message hash: `tr`, a zero byte, the length of the context, the
context, the message. -/
def muInput (tr : B64) (msg : Msg) (ctx : Ctx) : List UInt8 :=
  tr.toList ++ (0 :: UInt8.ofNat ctx.val.length :: (ctx.val ++ msg))

/-- The input of the challenge hash: `mu`, the packed high part. -/
def chalInput (mu : B64) (hi : HighVec 6) : List UInt8 :=
  mu.toList ++ (P.packW1 hi).toList

/-- The commitment hash: one query, of whose answer 32 bytes are read. -/
def hashCommit (tr : B64) (i : Party) (w : Fin 9 → Vec 6) : EComp B32 :=
  first32 <$> (liftM (roSpec.query (cmtInput P tr i w)) : EComp B64)

/-- The challenge of a seed: SampleInBall of its first 48 bytes. -/
def ballOf (s : B64) : R := P.sampleInBall (first48 s)

/-- The challenge of a slot: the message hash, the challenge hash, SampleInBall. -/
def challenge (tr : B64) (msg : Msg) (ctx : Ctx) (w : Vec 6) : EComp R :=
  (liftM (roSpec.query (muInput tr msg ctx)) : EComp B64) >>= fun a =>
    (liftM (roSpec.query (chalInput P a (highV w))) : EComp B64) >>= fun b =>
      pure (ballOf P b)

/-! ## Keys -/

/-- The partial public key of a piece: `A·s1 + s2`. -/
def partialKeyOf (A : Matrix (Fin 6) (Fin 5) R) (p : Piece) : Vec 6 := A.mulVec p.1 + p.2

/-- The public key of a seed and a vector: the seed and the high part of Power2Round. -/
def publicKeyOf (rho : B32) (t : Vec 6) : PK := (rho, fun i j => power2C (coeffs (t i) j))

/-- The high part `t1` as a vector: every coefficient times `2^13`. -/
def t1Shift (t1 : Fin 6 → Fin 256 → Fin 1024) : Vec 6 :=
  fun i => ofCoeffs fun j => ((8192 * (t1 i j).val : ℕ) : ZMod q)

/-- Key generation without the oracle: a 32-byte value `K`, a matrix seed and a 64-byte seed,
from which the piece is derived. -/
def keygenP : ProbComp (PK × LSK) := do
  let kk ← ($ᵗ B32 : ProbComp B32)
  let rho ← ($ᵗ B32 : ProbComp B32)
  let seed ← ($ᵗ B64 : ProbComp B64)
  pure (publicKeyOf rho (partialKeyOf (P.expandA rho) (P.expandS seed)),
    (rho, kk, P.expandS seed, partialKeyOf (P.expandA rho) (P.expandS seed)))

/-! ## Verification, long-term signing and the combination -/

/-- The number of set bits of a hint. -/
def hintWeight (h : Fin 6 → Fin 256 → Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin 6 × Fin 256 => h x.1 x.2 = true).card

/-- The hint that leads from the high part of `a` to the high part of `b`: where they
differ. FIPS 204, `MakeHint`. -/
def hintOf (a b : Vec 6) : Fin 6 → Fin 256 → Bool :=
  fun i j => decide (highC (coeffs (a i) j) ≠ highC (coeffs (b i) j))

/-- The high part a verifier recomputes: `UseHint(h, A·z − c·t1·2^d)`. -/
def verifyW1 (pk : PK) (c : R) (sig : Sig) : HighVec 6 :=
  fun i j => useHintC (sig.2.2 i j)
    (coeffs (((P.expandA pk.1).mulVec sig.2.1 - c • t1Shift pk.2) i) j)

/-- **Verification**, FIPS 204, Algorithm 8: the message hash, the recomputed high part, the
challenge hash, and the comparison; with the bound `γ1 − β = 524092` on the response and at
most `ω = 55` set bits of hint. -/
def verify (pk : PK) (m : Msg × Ctx) (sig : Sig) : EComp Bool :=
  (liftM (roSpec.query (muInput (P.trHash pk) m.1 m.2)) : EComp B64) >>= fun mu =>
    (liftM (roSpec.query (chalInput P mu (verifyW1 P pk (P.sampleInBall sig.1) sig))) :
        EComp B64) >>= fun b =>
      pure (normLt sig.2.1 524092 && decide (hintWeight sig.2.2 ≤ 55) &&
        decide (first48 b = sig.1))

/-- Whether every low part of a vector is below `b` in centred absolute value. -/
def lowNormLt (v : Vec 6) (b : ℕ) : Bool :=
  decide (∀ i j, cabs (lowC (coeffs (v i) j)) < b)

/-- One attempt of long-term signing after its challenge: FIPS 204, Algorithm 7, the tests
on the response, on the low part, on `c·t0` and on the hint. -/
def signTry (s1 : Vec 5) (s2 t0 : Vec 6) (ct : Bytes 48) (c : R) (y : Vec 5) (w : Vec 6) :
    Option Sig :=
  if normLt (y + c • s1) 524092 && lowNormLt (w - c • s2) 261692 &&
      normLt (c • t0) 261888 &&
      decide (hintWeight (hintOf (w - c • s2 + c • t0) (w - c • s2)) ≤ 55) then
    some (ct, y + c • s1, hintOf (w - c • s2 + c • t0) (w - c • s2))
  else none

/-- The signature returned when the ceiling is reached. The verifier decides on it as on any
other. -/
def noSig : Sig := (Vector.replicate 48 0, 0, fun _ _ => false)

/-- The attempts of long-term signing, at most `n` of them, each with one query. -/
def signLoop (A : Matrix (Fin 6) (Fin 5) R) (s1 : Vec 5) (s2 t0 : Vec 6) (mu rho2 : B64) :
    ℕ → ℕ → EComp Sig
  | 0, _ => pure noSig
  | n + 1, kappa =>
    (liftM (roSpec.query (chalInput P mu (highV (A.mulVec (P.expandMask rho2 kappa))))) :
        EComp B64) >>= fun b =>
      match signTry s1 s2 t0 (first48 b) (ballOf P b) (P.expandMask rho2 kappa)
          (A.mulVec (P.expandMask rho2 kappa)) with
      | some sig => pure sig
      | none => signLoop A s1 s2 t0 mu rho2 n (kappa + 5)

/-- The ceiling on the attempts of long-term signing. -/
abbrev signCeiling : ℕ := 64

/-- **Long-term signing**, FIPS 204, Algorithm 7 in its hedged form, with a ceiling: 32 fresh
bytes, the message hash, the private seed, and the attempts. -/
def sign (pk : PK) (sk : LSK) (m : Msg × Ctx) : EComp Sig :=
  (liftM ($ᵗ B32 : ProbComp B32) : EComp B32) >>= fun rnd =>
    (liftM (roSpec.query (muInput (P.trHash pk) m.1 m.2)) : EComp B64) >>= fun mu =>
      signLoop P (P.expandA sk.1) sk.2.2.1.1 sk.2.2.1.2
        (sk.2.2.2 - t1Shift (publicKeyOf sk.1 sk.2.2.2).2) mu (P.hashPrivate sk.2.1 rnd mu)
        signCeiling 0

/-- **The combination of one slot** (the paper, Figure 7): the message hash, the sums of the
commitments and of the responses, the challenge hash, and the three tests. -/
def combine (pk : PK) (msg : Msg) (ctx : Ctx) (w : Party → Vec 6) (z : Party → Vec 5) :
    EComp (Option Sig) :=
  (liftM (roSpec.query (muInput (P.trHash pk) msg ctx)) : EComp B64) >>= fun mu =>
    (liftM (roSpec.query (chalInput P mu (highV (w 0 + w 1 + w 2)))) : EComp B64) >>= fun b =>
      pure (
        if normLt (z 0 + z 1 + z 2) 524092 &&
            normLt ((P.expandA pk.1).mulVec (z 0 + z 1 + z 2) - ballOf P b • t1Shift pk.2 -
              (w 0 + w 1 + w 2)) 261888 &&
            decide (hintWeight (hintOf
              ((P.expandA pk.1).mulVec (z 0 + z 1 + z 2) - ballOf P b • t1Shift pk.2)
              (w 0 + w 1 + w 2)) ≤ 55) then
          some (first48 b, z 0 + z 1 + z 2, hintOf
            ((P.expandA pk.1).mulVec (z 0 + z 1 + z 2) - ballOf P b • t1Shift pk.2)
            (w 0 + w 1 + w 2))
        else none)

/-! ## The commitment and the response -/

/-- The commitment of a mask: the matrix times the rounded first part, plus the rounded
second part (the routine `GenThCommitment` of the adopted code). -/
def commitOf (A : Matrix (Fin 6) (Fin 5) R) (m : Mask) : Vec 6 :=
  A.mulVec (rndV m.1) + rndV m.2

/-- The full response: the mask plus the challenge times the piece
(the routine `ComputeResponses` of the adopted code). -/
def zOf (c : R) (p : Piece) (m : Mask) : Mask :=
  (m.1 + embV (c • p.1), m.2 + embV (c • p.2))

/-- The test of a full response: it lies in the ball of radius `r`. -/
def accOf (z : Mask) : Bool := decide (inBall radius z)

/-- The part of a full response that is sent: its first part, rounded. -/
def outOf (z : Mask) : Vec 5 := rndV z.1

/-! ## The scheme -/

/-- The context string of the transcript signature: `AER-G101-DKG`. -/
def ctxDKG : Ctx :=
  ⟨[0x41, 0x45, 0x52, 0x2D, 0x47, 0x31, 0x30, 0x31, 0x2D, 0x44, 0x4B, 0x47], by decide⟩

/-- The context string of the trial signature: `AER-G101-TRIAL`. -/
def ctxTrial : Ctx :=
  ⟨[0x41, 0x45, 0x52, 0x2D, 0x47, 0x31, 0x30, 0x31, 0x2D, 0x54, 0x52, 0x49, 0x41, 0x4C],
    by decide⟩

/-- **The model of the engine's scheme.** -/
def engineModel : Scheme where
  Msg := Msg
  Ctx := Ctx
  Group := List UInt8
  PK := PK
  LSK := LSK
  Sig := Sig
  Rk := Vec 6
  Piece := Piece
  Mask := Mask
  Chal := R
  Resp := Vec 5
  ιRO := List UInt8
  roSpec := roSpec
  slots := 9
  maxAttempts := 64
  sampRO := fun _ => inferInstanceAs (SampleableType B64)
  mldsa := ⟨(liftM (keygenP P) : EComp (PK × LSK)), sign P, verify P⟩
  ctxDKG := ctxDKG
  ctxTrial := ctxTrial
  msgOfHash := fun h => h.toList
  expandPiece := P.expandS
  dealerPiece := P.expandS <$> ($ᵗ B64 : ProbComp B64)
  partialKey := fun rho p => partialKeyOf (P.expandA rho) p
  publicKey := publicKeyOf
  trOf := P.trHash
  sampleMask := sampleBall radius'
  sampleTarget := sampleBall radius
  commit := fun rho m => commitOf (P.expandA rho) m
  hashCommit := hashCommit P
  challenge := challenge P
  respond := fun c p m =>
    pure (if accOf (zOf c p m) then some (outOf (zOf c p m)) else none)
  combine := combine P

end

end Group101Proof.Engine
