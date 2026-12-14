import Group101Proof.Engine.Premises2

/-!
# The second model: the commitment hash with its own byte

`Engine/PlanStepA.md`, file 1. The input of the commitment hash of the signing code is
`tr` (64 bytes), the byte `0xC1`, the number of the party (one byte), the nine packed
commitments. The signing code carries the byte `0xC1` in the three places that compute the
commitment hash: the two routines of round 1 and the check of the opened commitments in
round 3.

The commitment hash is a field of a `Scheme` (`hashCommit`), so the change is a change of the
scheme and not only of the shape of its hash. `engineModel2 P` is `engineModel P` with that one
field replaced by `hashCommit2 P`. Every other field is the field of the first model: the
message hash, the challenge hash, key generation, long-term signing, verification, the
combination, the sampler, the commitment and the response are untouched.

This file gives the model and the premises that do not look at the shape of the hash, each
proven for the second model as `Engine/Cheap.lean` proves it for the first:

* `engine2_slots_pos`, `hashCostBound_engine2` (the same numbers: 0, 65, 2, 1, 2, 2, 2);
* `idealBudget_engine2`, `simBudget_engine2`, with the two numbers written out
  (`engineQROm2_eq`, `engineQROi2_eq`);
* `seedPieceLaw_engine2`, `keygenLaw_engine2`.

The message-hash input of the model is the form of the standard with the byte `0x00` after
`tr`. The pre-hash form of the standard, with the byte `0x01`, is not in the model, as it was
not in the first.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

noncomputable section

variable (P : EngineParams)

/-- The byte that follows `tr` in an input of the commitment hash. -/
def cmtByte : UInt8 := 0xC1

/-- The input of the commitment hash of the second model: `tr`, the byte `0xC1`, the party
byte, the nine packed commitments. -/
def cmtInput2 (tr : B64) (i : Party) (w : Fin 9 → Vec 6) : List UInt8 :=
  tr.toList ++ (cmtByte :: partyByte i :: (List.ofFn fun s => (P.packW (w s)).toList).flatten)

/-- The commitment hash of the second model: one query, of whose answer 32 bytes are read. -/
def hashCommit2 (tr : B64) (i : Party) (w : Fin 9 → Vec 6) : EComp B32 :=
  first32 <$> (liftM (roSpec.query (cmtInput2 P tr i w)) : EComp B64)

/-- **The second model of the engine's scheme**: the first, with the commitment hash at the
input that carries the byte `0xC1`. -/
def engineModel2 : Scheme :=
  { engineModel P with hashCommit := hashCommit2 P }

end

variable (P : EngineParams)

/-- **An attempt of the second model has at least one slot**: it has 9. -/
theorem engine2_slots_pos : 0 < (engineModel2 P).slots := by
  change 0 < 9
  norm_num

/-- The second model has 9 slots and the ceiling 64. -/
theorem engine2_slots : (engineModel2 P).slots = 9 := rfl

theorem engine2_maxAttempts : (engineModel2 P).maxAttempts = 64 := rfl

/-- The queries that are counted in the second model: those to the oracle of the scheme. -/
abbrev hashPred2 : (unifSpec + (engineModel2 P).roSpec).Domain → Prop :=
  fun t => isChooseSchemeHash (engineModel2 P) t = true

noncomputable instance : DecidablePred (hashPred2 P) := fun t =>
  inferInstanceAs (Decidable (isChooseSchemeHash (engineModel2 P) t = true))

/-- A query to the oracle followed by a program that asks at most `n` asks at most `n + 1`. -/
theorem ask_bind_bound2 {α : Type} (t : (engineModel2 P).ιRO)
    (k : (engineModel2 P).roSpec.Range t → SchemeComp (engineModel2 P) α) (n : ℕ)
    (h : ∀ u, IsQueryBoundP (k u) (hashPred2 P) n) :
    IsQueryBoundP
      ((liftM ((engineModel2 P).roSpec.query t) : SchemeComp (engineModel2 P) _) >>= k)
      (hashPred2 P) (n + 1) := by
  change IsQueryBoundP
    ((liftM ((unifSpec + (engineModel2 P).roSpec).query (Sum.inr t)) :
      OracleComp (unifSpec + (engineModel2 P).roSpec) _) >>= k) _ (n + 1)
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (Nat.succ_pos n), fun u => ?_⟩
  have e : (if hashPred2 P (Sum.inr t) then n + 1 - 1 else n + 1) = n := by
    simp [hashPred2, isChooseSchemeHash]
  rw [e]
  exact h u

/-- The attempts of long-term signing, at most `n` of them, ask the oracle at most `n` times,
in the second model as in the first. -/
theorem signLoop_bound2 (A : Matrix (Fin 6) (Fin 5) R) (s1 : Vec 5) (s2 t0 : Vec 6)
    (mu rho2 : B64) (n kappa : ℕ) :
    @IsQueryBoundP _ (unifSpec + (engineModel2 P).roSpec) (engineModel2 P).Sig
      (signLoop P A s1 s2 t0 mu rho2 n kappa) (hashPred2 P) _ n := by
  induction n generalizing kappa with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    refine ask_bind_bound2 P _ _ n fun u => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · exact ih _

/-- **The oracle queries of the algorithms of the second model are bounded** by `engineCost`,
the numbers of the first model. -/
theorem hashCostBound_engine2 : HashCostBound (engineModel2 P) engineCost where
  keygen := liftP_choose_bound (engineModel2 P) (keygenP P)
  sign := fun pk sk m => by
    refine (isQueryBoundP_bind (n := 0) (m := 65)
      (liftP_choose_bound (engineModel2 P) ($ᵗ B32 : ProbComp B32)) fun rnd _ => ?_).mono
        (le_of_eq (Nat.zero_add 65))
    exact ask_bind_bound2 P _ _ 64 fun mu => signLoop_bound2 P _ _ _ _ _ _ 64 0
  verify := fun pk m sig =>
    ask_bind_bound2 P _ _ 1 fun mu => ask_bind_bound2 P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  hashCommit := fun tr i w => by
    change IsQueryBoundP (first32 <$>
      (liftM ((engineModel2 P).roSpec.query (cmtInput2 P tr i w)) :
        SchemeComp (engineModel2 P) B64)) _ 1
    rw [map_eq_bind_pure_comp]
    exact ask_bind_bound2 P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  challenge := fun tr msg ctx w =>
    ask_bind_bound2 P _ _ 1 fun mu => ask_bind_bound2 P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  combine := fun pk msg ctx w z =>
    ask_bind_bound2 P _ _ 1 fun mu => ask_bind_bound2 P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  gate := fun pk msg ctx sig =>
    ask_bind_bound2 P _ _ 1 fun mu => ask_bind_bound2 P _ _ 0 fun b => isQueryBoundP_pure _ _ _

/-- The least budget of the adversary of the ideal game, for the second model. -/
noncomputable def engineQROm2 (nC qS qRO : ℕ) : ℕ :=
  2 * (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS)

/-- The least budget of the simulation, for the second model. -/
noncomputable def engineQROi2 (qS qROm : ℕ) : ℕ :=
  qROm + qS * (4 * engineCost.hashCommit +
    (engineModel2 P).slots * (engineCost.challenge + engineCost.combine + engineCost.gate)) +
      engineCost.verify

/-- **The budget of the ideal adversary holds for the second model**, at its least value. -/
theorem idealBudget_engine2 (nC qS qRO : ℕ) :
    IdealBudget (engineModel2 P) engineCost nC qS qRO (engineQROm2 P nC qS qRO) :=
  idealBudget_double (engineModel2 P) engineCost nC qS qRO

/-- **The budget of the simulation holds for the second model**, at its least value. -/
theorem simBudget_engine2 (qS qROm : ℕ) :
    SimBudget (engineModel2 P) engineCost qS qROm (engineQROi2 P qS qROm) :=
  simBudget_exact (engineModel2 P) engineCost qS qROm

/-- The two budgets as explicit numbers, the numbers of the first model: with 9 slots an
attempt costs 58 queries and a ceremony 71. -/
theorem engineQROm2_eq (nC qS qRO : ℕ) :
    engineQROm2 P nC qS qRO = 2 * (qRO + (nC * 71 + qS * 58)) := by
  simp [engineQROm2, honestSchemeCost, engineCost, engine2_slots]

theorem engineQROi2_eq (qS qROm : ℕ) : engineQROi2 P qS qROm = qROm + qS * 58 + 2 := by
  simp [engineQROi2, engineCost, engine2_slots]

/-- **The law of the seed of a piece holds for the second model**: the dealer's draw is
defined as the derivation applied to a uniform seed. -/
theorem seedPieceLaw_engine2 : SeedPieceLaw (engineModel2 P) := fun _ => rfl

/-- **The law of key generation holds for the second model**, by the proof of the first:
key generation does not ask the oracle, and the commitment hash does not occur. -/
theorem keygenLaw_engine2 : KeygenLaw (engineModel2 P) := by
  intro f
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  simp only [run'_lift_bind]
  refine Eq.trans (congrArg (fun m : ProbComp Bool => Pr{let b ← m}[b = true])
    ((run'_lift_bind (engineModel2 P) (keygenP P) (fun x => f x.1) ∅).trans
      (keygenP_bind P fun pk => (simulateQ (engineModel2 P).roSpec.romImpl (f pk)).run' ∅))) ?_
  refine Eq.trans (prEvent_drop_first _) ?_
  exact (congrArg (fun m : ProbComp Bool => Pr{let b ← m}[b = true])
    (dealer_bind P fun rho piece => (simulateQ (engineModel2 P).roSpec.romImpl
      (f (publicKeyOf rho (partialKeyOf (P.expandA rho) piece)))).run' ∅)).symm

end Group101Proof.Engine
