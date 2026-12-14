import Group101Proof.Sim.Simulator
import Group101Proof.Proof.Hypotheses

/-!
# The hypotheses of the simulation can be met together

`Sim/Plan.md`, section 3. The simulation lemma of the statement (`lemmaSimulation`) takes the
shape of the hash (`HashShape`) and the shape of the response (`RejShape`) as data and carries
seven premises: the law of the response (`RejLaw`), the law of the short challenges
(`ShortLaw`), the sizes (`EntropyLaw`), the range of the terms (`TermsSane`), at least one
slot, the bounds on the hash queries of the scheme's own algorithms (`HashCostBound`) and the
budget (`SimBudget`). This file gives one scheme, `hashScheme`, for which all of them hold, in
the case that the shape of the hash is written for: an input of its commitment hash, for party
0, is an input of its message hash:

* its hash has two kinds of input. The first is the input of the commitment hash of a party,
  and for party 0 it is also the input of the message hash: a message of this scheme is the
  commitments of an attempt, and the message hash of a message is asked where the commitment
  hash of party 0 on those commitments is asked. The answer there is two strings of 32 bytes;
  the commitment hash reads the first and the message hash reads both. The second kind is the
  input of the challenge hash;
* its mask is one bit, accepted when set, so its sampler rejects half of its masks;
* its vectors are the 1,536 coefficients modulo `q` of ML-DSA-65, so that a uniform vector has
  the entropy that `EntropyLaw` asks, and the message hash has 64 bytes;
* its commitment hash asks the oracle once and its challenge twice.

`sim_hypotheses_satisfiable` says so, and `target_hypotheses_satisfiable` adds the hypotheses
of the two other steps, so that every premise of the amended target holds together for one
scheme. Both say that the two inputs do meet (`hashShape_inputs_meet`). It is a check of
consistency and nothing more: the verifier of `hashScheme` accepts everything and its
commitment is the zero vector.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

instance : NeZero modulusQ := ⟨by unfold modulusQ; omega⟩

/-- The vectors of `hashScheme`: as many coefficients modulo `q` as a vector of ML-DSA-65
has. -/
abbrev WideRk : Type := Fin rkCoeffs → Fin modulusQ

/-- The inputs of the hash of `hashScheme`. `hash tr i w` is the input of the commitment hash
of party `i` on the commitments `w`, and for `i = 0` it is also the input of the message hash
of the message `w`. `chal mu hi` is the input of the challenge hash. -/
inductive FreeIn
  | hash (tr : B64) (i : Party) (w : Fin 1 → WideRk)
  | chal (mu : B32 × B32) (hi : WideRk)
deriving DecidableEq

/-- The answers: two strings of 32 bytes, of which the commitment hash reads the first and
the message hash both; and 32 bytes of seed. -/
def FreeIn.Out : FreeIn → Type
  | .hash .. => B32 × B32
  | .chal .. => B32

instance (t : FreeIn) : SampleableType (FreeIn.Out t) :=
  match t with
  | .hash .. => inferInstanceAs (SampleableType (B32 × B32))
  | .chal .. => inferInstanceAs (SampleableType B32)

/-- A scheme whose commitment hash is one query and whose challenge is two, in which the
message hash of a message is asked where the commitment hash of party 0 on the same vectors
is asked; with a mask of one bit that is accepted when set, and with vectors of 1,536
coefficients modulo `q`. A message is the commitments of an attempt. Every commitment and
every partial public key is the zero vector. -/
def hashScheme : Scheme where
  Msg := Fin 1 → WideRk
  Ctx := Unit
  Group := Unit
  PK := Unit
  LSK := Unit
  Sig := Unit
  Rk := WideRk
  Piece := Unit
  Mask := Bool
  Chal := Unit
  Resp := Unit
  ιRO := FreeIn
  roSpec := FreeIn.Out
  slots := 1
  maxAttempts := 1
  mldsa := ⟨pure ((), ()), fun _ _ _ => pure (), fun _ _ _ => pure true⟩
  ctxDKG := ()
  ctxTrial := ()
  msgOfHash := fun _ _ => 0
  expandPiece := fun _ => ()
  dealerPiece := pure ()
  partialKey := fun _ _ => 0
  publicKey := fun _ _ => ()
  trOf := fun _ => default
  sampleMask := ($ᵗ Bool : ProbComp Bool)
  sampleTarget := pure true
  commit := fun _ _ => 0
  hashCommit := fun tr i w =>
    (liftM ((show OracleSpec FreeIn from FreeIn.Out).query (FreeIn.hash tr i w)) :
      OracleComp (unifSpec + (show OracleSpec FreeIn from FreeIn.Out)) (B32 × B32)) >>= fun a =>
    pure a.1
  challenge := fun tr msg _ w =>
    (liftM ((show OracleSpec FreeIn from FreeIn.Out).query (FreeIn.hash tr 0 msg)) :
      OracleComp (unifSpec + (show OracleSpec FreeIn from FreeIn.Out)) (B32 × B32)) >>= fun a =>
    (liftM ((show OracleSpec FreeIn from FreeIn.Out).query (FreeIn.chal a w)) :
      OracleComp (unifSpec + (show OracleSpec FreeIn from FreeIn.Out)) B32) >>= fun _ =>
    pure ()
  respond := fun _ _ m => pure (if m then some () else none)
  combine := fun _ _ _ _ _ => pure none

/-- The shape of the hash of `hashScheme`. The high part of a vector is the vector. The input
of the message hash of a message is the input of the commitment hash of party 0 on the same
vectors; an answer there is the 32 bytes of the commitment hash and a rest of 32 bytes, and
the message hash is the two together. -/
def hashShape : HashShape hashScheme where
  Mu := B32 × B32
  High := WideRk
  Seed := B32
  Rest := B32
  cmtIn := fun tr i w => FreeIn.hash tr i w
  cmtAns := fun _ _ _ v r => (v, r)
  cmtRead := fun _ _ _ u => u.1
  cmtOf := fun t => match t with
    | .hash tr i w => some (tr, i, w)
    | _ => none
  cmtVal := fun t => match t with
    | .hash .. => fun u => some u.1
    | _ => fun _ => none
  muIn := fun tr msg _ => FreeIn.hash tr 0 msg
  muRead := fun _ _ _ a => a
  muVal := fun t => match t with
    | .hash _ i _ => fun a => if i = 0 then some a else none
    | _ => fun _ => none
  high := fun w => w
  chalIn := fun mu hi => FreeIn.chal mu hi
  seedAns := fun _ _ s => s
  seedRead := fun _ _ u => u
  ball := fun _ => ()
  hashCommit_eq := fun _ _ _ => bind_pure_comp _ _
  challenge_eq := fun _ _ _ _ => rfl
  cmtRead_cmtAns := fun _ _ _ _ _ => rfl
  cmtAns_uniform := fun _ _ _ u => by
    change Pr{let x ← (do
        let v ← ($ᵗ B32 : ProbComp B32)
        let r ← ($ᵗ B32 : ProbComp B32)
        return (v, r) : ProbComp (B32 × B32))}[x = u] =
      Pr{let x ← ($ᵗ (B32 × B32) : ProbComp (B32 × B32))}[x = u]
    rw [SampleableType.uniformSample_prod_eq_bind]
  seedRead_seedAns := fun _ _ _ => rfl
  seedAns_seedRead := fun _ _ _ => rfl
  cmtOf_cmtIn := fun _ _ _ => rfl
  cmtIn_of_cmtOf := fun t x h => by
    cases t with
    | hash tr i w =>
      cases h
      rfl
    | chal mu hi => cases h
  cmtVal_cmtIn := fun _ _ _ _ => rfl
  cmtVal_isSome := fun t u h => by
    cases t with
    | hash tr i w => rfl
    | chal mu hi => cases h
  muVal_muIn := fun _ _ _ _ => rfl
  muIn_inj := fun _ _ _ _ _ _ h => by
    cases h
    exact ⟨rfl, rfl, rfl⟩
  chalIn_inj := fun _ _ _ _ h => by
    cases h
    exact ⟨rfl, rfl⟩
  cmt_ne_chal := fun _ _ _ _ _ h => by cases h

/-- **In `hashScheme` the inputs of the commitment hash and of the message hash do meet**: the
commitment hash of party 0 on the vectors `w` is asked where the message hash of the message
`w` is asked. The hypotheses of the simulation are shown to hold together in that case. -/
theorem hashShape_inputs_meet (tr : B64) (w : Fin 1 → WideRk) :
    hashShape.cmtIn tr 0 w = hashShape.muIn tr w () :=
  rfl

/-- The shape of the response of `hashScheme`: the full response is the mask. -/
def hashRejShape : RejShape hashScheme where
  zOf := fun _ _ m => m
  acc := fun m => m
  out := fun _ => ()
  mulc := fun _ _ => 0
  respond_eq := fun _ _ _ => rfl
  commit_zOf := fun _ _ _ _ => (add_zero (0 : WideRk)).symm

/-- The law of the response holds for `hashScheme`, with a fair coin. -/
theorem rejLaw_hashScheme :
    RejLaw hashRejShape coinTerms (fun _ _ => True) ($ᵗ Bool : ProbComp Bool) where
  coin_true := fairCoin_true
  ratio := fun _ _ _ q => coin_ratio q
  accept := fun _ _ _ => coin_accept

/-- The simulator, for `hashScheme`. It is a term: the arguments of `paperSim` exist
together. -/
def hashSim : SignSimulator hashScheme :=
  paperSim hashShape hashRejShape ($ᵗ Bool : ProbComp Bool)

/-- A string of 64 bytes has `2^512` values. -/
theorem card_B64_cast : (Fintype.card B64 : ℝ≥0∞) = 2 ^ 512 := by
  have h : Fintype.card B64 = 2 ^ 512 := by
    change Fintype.card (Vector UInt8 64) = 2 ^ 512
    rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, ← pow_mul]
  rw [h, Nat.cast_pow, Nat.cast_ofNat]

/-- The vectors of `hashScheme` are as many as the vectors of ML-DSA-65. -/
theorem card_WideRk_cast : (Fintype.card WideRk : ℝ≥0∞) = (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  rw [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]

/-- A uniform vector of `hashScheme` is a given one with probability `1 / q^(n·k)`. -/
theorem wideRk_guess (x : WideRk) :
    Pr{let u ← ($ᵗ WideRk : ProbComp WideRk)}[u = x] = ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_WideRk_cast]

/-- Uniform 64 bytes are given ones with probability `1 / 2^512`. -/
theorem b64_guess (m : B64) :
    Pr{let u ← ($ᵗ B64 : ProbComp B64)}[u = m] = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B64_cast]

/-- Two uniform strings of 32 bytes are given ones with probability `1 / 2^512`. -/
theorem b32pair_guess (m : B32 × B32) :
    Pr{let u ← ($ᵗ (B32 × B32) : ProbComp (B32 × B32))}[u = m] = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  have h : Fintype.card (B32 × B32) = 2 ^ 512 := by
    rw [Fintype.card_prod, card_B32, ← pow_add]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, h, Nat.cast_pow, Nat.cast_ofNat]

/-- **The sizes hold for `hashScheme`**: a uniform vector is a given one with probability
`1 / q^(n·k)`, its high part, which is the vector, likewise, and a uniform answer of twice 32
bytes is a given value of the message hash with probability `1 / 2^512`. -/
theorem entropyLaw_hashScheme : EntropyLaw hashShape where
  rk_guess := fun x => (wideRk_guess x).le
  high_guess := fun hi => by
    refine (wideRk_guess hi).le.trans ?_
    rw [ENNReal.inv_pow]
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [div_eq_mul_inv]
    refine le_mul_of_one_le_left' ?_
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * gamma2))
  mu_guess := fun t m => by
    cases t with
    | hash tr i w =>
      by_cases hi : i = 0
      · subst hi
        exact le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => Option.some.inj hu)
          (b32pair_guess m).le
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
        change (if i = 0 then some u else none) = some m at hu
        rw [ite_eq_right hi] at hu
        cases hu
    | chal mu hi =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by cases hu)
        zero_le

/-- **The law of the short challenges holds for `hashScheme`**, for every number of slot
sessions: every pair of a challenge and a piece is short, so nothing is to be paid. -/
theorem shortLaw_hashScheme (Q : ℕ) : ShortLaw hashShape coinTerms (fun _ _ => True) Q := by
  unfold ShortLaw
  rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h trivial, mul_zero]
  exact zero_le

/-- The numbers of hash queries of the algorithms of `hashScheme`: one for the commitment
hash, two for the challenge, none elsewhere. -/
def hashCost : HashCost := ⟨0, 0, 0, 1, 2, 0, 0⟩

/-- **The hash queries of the algorithms of `hashScheme` are bounded** by `hashCost`. -/
theorem hashCostBound_hashScheme : HashCostBound hashScheme hashCost where
  keygen := trivial
  sign := fun _ _ _ => trivial
  verify := fun _ _ _ => trivial
  hashCommit := fun tr i w => by
    change IsQueryBoundP
      ((liftM ((unifSpec + hashScheme.roSpec).query (Sum.inr (FreeIn.hash tr i w))) :
        OracleComp (unifSpec + hashScheme.roSpec) _) >>= fun a => pure a.1) _ 1
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr Nat.one_pos, fun _ => trivial⟩
  challenge := fun tr msg ctx w => by
    change IsQueryBoundP
      ((liftM ((unifSpec + hashScheme.roSpec).query (Sum.inr (FreeIn.hash tr 0 msg))) :
        OracleComp (unifSpec + hashScheme.roSpec) _) >>= fun a =>
        (liftM ((unifSpec + hashScheme.roSpec).query (Sum.inr (FreeIn.chal a w))) :
          OracleComp (unifSpec + hashScheme.roSpec) _) >>= fun _ => pure ()) _ 2
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (by norm_num), fun a => ?_⟩
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr (by split <;> omega), fun _ => trivial⟩
  combine := fun _ _ _ _ _ => trivial
  gate := fun _ _ _ _ => trivial

variable (S : Scheme)

/-- **The budget of the simulation is met by a finite number, whatever the other numbers
are**: the adversary's hash queries and what the signer's operations and the last verification
ask. -/
theorem simBudget_exact (c : HashCost) (qS qRO : ℕ) :
    SimBudget S c qS qRO
      (qRO + qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) +
        c.verify) :=
  le_refl _

/-- A larger number meets the budget of the simulation too. -/
theorem simBudget_mono (c : HashCost) (qS qRO : ℕ) {q q' : ℕ}
    (h : SimBudget S c qS qRO q) (hq : q ≤ q') : SimBudget S c qS qRO q' :=
  le_trans h hq

/-- **The hypotheses of the simulation lemma hold together for one scheme**: the shape of the
hash and the shape of the response as data, and with them the law of the response with a
sampler that does reject, the law of the short challenges for every number of attempts, the
sizes, terms in range, one slot, the bounds on the hash queries of the scheme's own algorithms,
and a finite budget for all values of the other numbers. A pair of a challenge and a piece that
is short exists, so the law of the response is not claimed of nothing. And the scheme is one
in which an input of the commitment hash of party 0 is an input of the message hash, so the
hypotheses are shown to hold together in the case that the shape of the hash allows. -/
theorem sim_hypotheses_satisfiable :
    ∃ (S : Scheme) (H : HashShape S) (F : RejShape S) (T : Terms)
      (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost),
      RejLaw F T short coin ∧ (∀ qS : ℕ, ShortLaw H T short (slotSessions S qS)) ∧
        EntropyLaw H ∧ TermsSane T ∧ 0 < S.slots ∧ HashCostBound S c ∧
        (∀ qS qRO : ℕ, ∃ qROs : ℕ, SimBudget S c qS qRO qROs) ∧ (∃ c p, short c p) ∧
        (∃ tr w msg ctx, H.cmtIn tr 0 w = H.muIn tr msg ctx) :=
  ⟨hashScheme, hashShape, hashRejShape, coinTerms, fun _ _ => True, _, hashCost,
    rejLaw_hashScheme, fun _ => shortLaw_hashScheme _, entropyLaw_hashScheme,
    termsSane_coinTerms, Nat.one_pos, hashCostBound_hashScheme,
    fun qS qRO => ⟨_, simBudget_exact hashScheme hashCost qS qRO⟩, ⟨(), (), trivial⟩,
    ⟨default, fun _ => 0, fun _ => 0, (), hashShape_inputs_meet _ _⟩⟩

/-- The law of the seed of a piece holds for `hashScheme`: it has one piece. -/
theorem seedPieceLaw_hashScheme : SeedPieceLaw hashScheme := by
  intro p
  have hp : ∀ x : hashScheme.Piece, x = p := fun x => (rfl : (x : Unit) = p)
  rw [prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x,
    prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x]

/-- The law of key generation holds for `hashScheme`: it has one public key. -/
theorem keygenLaw_hashScheme : KeygenLaw hashScheme := by
  intro f
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  simp only [run'_lift_bind]
  have hk : hashScheme.mldsa.keygen = pure ((), ()) := rfl
  have hd : hashScheme.dealerPiece = pure () := rfl
  rw [hk, hd]
  simp only [map_bind]
  exact (OracleComp.prEvent_bind_const _ _).symm

/-- **Every premise of the amended target holds together for one scheme**: the three of the
step of the ceremony, the seven of the simulation lemma and the two of the final step, with
finite budgets for all values of the other numbers. The hypothesis of the final step on the
simulator is shown for all budgets and every term. The simulator for which it is shown is the
one that only keeps a table (`lazySim`), not the simulator of the simulation lemma; for that
one `Final/TargetStepA.lean` shows the premises together for another scheme. The scheme here
is one in which an input of the commitment hash of party 0 is an input of the message
hash. -/
theorem target_hypotheses_satisfiable :
    ∃ (S : Scheme) (H : HashShape S) (F : RejShape S) (T : Terms)
      (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost)
      (sim : SignSimulator S)
      (Fg : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)),
      SeedPieceLaw S ∧ HashCostBound S c ∧
        (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
          IdealBudget S c nC qS qRO qROm ∧ SimBudget S c qS qROm qROi) ∧
        RejLaw F T short coin ∧ (∀ qS : ℕ, ShortLaw H T short (slotSessions S qS)) ∧
        EntropyLaw H ∧ TermsSane T ∧ 0 < S.slots ∧
        (∀ (qS qRO : ℕ) (delta : ℝ≥0∞), Statement.SimTransfersUpTo sim Fg qS qRO delta) ∧
        KeygenLaw S ∧
        (∃ tr w msg ctx, H.cmtIn tr 0 w = H.muIn tr msg ctx) :=
  ⟨hashScheme, hashShape, hashRejShape, coinTerms, fun _ _ => True, _, hashCost,
    lazySim hashScheme, refuseForger, seedPieceLaw_hashScheme, hashCostBound_hashScheme,
    fun nC qS qRO => ⟨_, _, idealBudget_double hashScheme hashCost nC qS qRO,
      simBudget_exact hashScheme hashCost qS _⟩,
    rejLaw_hashScheme, fun _ => shortLaw_hashScheme _, entropyLaw_hashScheme,
    termsSane_coinTerms, Nat.one_pos, simTransfersUpTo_lazySim, keygenLaw_hashScheme,
    ⟨default, fun _ => 0, fun _ => 0, (), hashShape_inputs_meet _ _⟩⟩

end Group101Proof
