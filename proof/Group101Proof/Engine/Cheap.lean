import Group101Proof.Engine.Model
import Group101Proof.Proof.Reduction
import Group101Proof.Final.Runtime

/-!
# The cheap premises for the model of the engine

`Engine/Plan.md`, section 2, file 4. For `engineModel P`, with any parameters `P`:

* `engine_slots_pos`: an attempt has 9 slots;
* `hashCostBound_engine`: the numbers of oracle queries of the model's algorithms, read off
  the programs: key generation 0, long-term signing 65 (the message hash and one challenge
  hash for each of at most 64 attempts), verification 2, the commitment hash 1, the challenge
  2, the combination 2, the gate 2;
* `idealBudget_engine`, `simBudget_engine`: the two budgets, at their least values;
* `seedPieceLaw_engine`: the dealer's draw is, by the definition of the model, the derivation
  of the code applied to a uniform 64-byte seed. This is not the uniform draw from the box
  of the paper: the model takes the piece derived from 64 uniform bytes in its place;
* `keygenLaw_engine`: key generation of the model asks the oracle nothing and draws a matrix
  seed and a 64-byte seed independently, so its public key is that of a seed and one
  dealer-drawn piece.

None of these uses a property of the parameters.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

variable (P : EngineParams)

/-- **An attempt of the model has at least one slot**: it has 9. -/
theorem engine_slots_pos : 0 < (engineModel P).slots := by
  change 0 < 9
  norm_num

/-- The model has 9 slots and the ceiling 64. -/
theorem engine_slots : (engineModel P).slots = 9 := rfl

theorem engine_maxAttempts : (engineModel P).maxAttempts = 64 := rfl

/-- The numbers of oracle queries of the algorithms of the model. -/
def engineCost : HashCost := ⟨0, 65, 2, 1, 2, 2, 2⟩

/-- The queries that are counted: those to the oracle of the scheme. -/
abbrev hashPred : (unifSpec + (engineModel P).roSpec).Domain → Prop :=
  fun t => isChooseSchemeHash (engineModel P) t = true

noncomputable instance : DecidablePred (hashPred P) := fun t =>
  inferInstanceAs (Decidable (isChooseSchemeHash (engineModel P) t = true))

/-- A query to the oracle followed by a program that asks at most `n` asks at most `n + 1`. -/
theorem ask_bind_bound {α : Type} (t : (engineModel P).ιRO)
    (k : (engineModel P).roSpec.Range t → SchemeComp (engineModel P) α) (n : ℕ)
    (h : ∀ u, IsQueryBoundP (k u) (hashPred P) n) :
    IsQueryBoundP
      ((liftM ((engineModel P).roSpec.query t) : SchemeComp (engineModel P) _) >>= k)
      (hashPred P) (n + 1) := by
  change IsQueryBoundP
    ((liftM ((unifSpec + (engineModel P).roSpec).query (Sum.inr t)) :
      OracleComp (unifSpec + (engineModel P).roSpec) _) >>= k) _ (n + 1)
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (Nat.succ_pos n), fun u => ?_⟩
  have e : (if hashPred P (Sum.inr t) then n + 1 - 1 else n + 1) = n := by
    simp [hashPred, isChooseSchemeHash]
  rw [e]
  exact h u

/-- The attempts of long-term signing, at most `n` of them, ask the oracle at most `n`
times. -/
theorem signLoop_bound (A : Matrix (Fin 6) (Fin 5) R) (s1 : Vec 5) (s2 t0 : Vec 6)
    (mu rho2 : B64) (n kappa : ℕ) :
    @IsQueryBoundP _ (unifSpec + (engineModel P).roSpec) (engineModel P).Sig
      (signLoop P A s1 s2 t0 mu rho2 n kappa) (hashPred P) _ n := by
  induction n generalizing kappa with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    refine ask_bind_bound P _ _ n fun u => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · exact ih _

/-- **The oracle queries of the algorithms of the model are bounded** by `engineCost`. -/
theorem hashCostBound_engine : HashCostBound (engineModel P) engineCost where
  keygen := liftP_choose_bound (engineModel P) (keygenP P)
  sign := fun pk sk m => by
    refine (isQueryBoundP_bind (n := 0) (m := 65)
      (liftP_choose_bound (engineModel P) ($ᵗ B32 : ProbComp B32)) fun rnd _ => ?_).mono
        (le_of_eq (Nat.zero_add 65))
    exact ask_bind_bound P _ _ 64 fun mu => signLoop_bound P _ _ _ _ _ _ 64 0
  verify := fun pk m sig =>
    ask_bind_bound P _ _ 1 fun mu => ask_bind_bound P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  hashCommit := fun tr i w => by
    change IsQueryBoundP (first32 <$>
      (liftM ((engineModel P).roSpec.query (cmtInput P tr i w)) :
        SchemeComp (engineModel P) B64)) _ 1
    rw [map_eq_bind_pure_comp]
    exact ask_bind_bound P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  challenge := fun tr msg ctx w =>
    ask_bind_bound P _ _ 1 fun mu => ask_bind_bound P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  combine := fun pk msg ctx w z =>
    ask_bind_bound P _ _ 1 fun mu => ask_bind_bound P _ _ 0 fun b => isQueryBoundP_pure _ _ _
  gate := fun pk msg ctx sig =>
    ask_bind_bound P _ _ 1 fun mu => ask_bind_bound P _ _ 0 fun b => isQueryBoundP_pure _ _ _

/-- The least budget of the adversary of the ideal game, for the model. -/
noncomputable def engineQROm (nC qS qRO : ℕ) : ℕ :=
  2 * (qRO + honestSchemeCost (engineModel P) engineCost nC qS)

/-- The least budget of the simulation, for the model. -/
noncomputable def engineQROi (qS qROm : ℕ) : ℕ :=
  qROm + qS * (4 * engineCost.hashCommit +
    (engineModel P).slots * (engineCost.challenge + engineCost.combine + engineCost.gate)) +
      engineCost.verify

/-- **The budget of the ideal adversary holds for the model**, at its least value. -/
theorem idealBudget_engine (nC qS qRO : ℕ) :
    IdealBudget (engineModel P) engineCost nC qS qRO (engineQROm P nC qS qRO) :=
  idealBudget_double (engineModel P) engineCost nC qS qRO

/-- **The budget of the simulation holds for the model**, at its least value. -/
theorem simBudget_engine (qS qROm : ℕ) :
    SimBudget (engineModel P) engineCost qS qROm (engineQROi P qS qROm) :=
  simBudget_exact (engineModel P) engineCost qS qROm

/-- The two budgets as explicit numbers: with 9 slots an attempt costs 58 queries and a
ceremony 71. -/
theorem engineQROm_eq (nC qS qRO : ℕ) :
    engineQROm P nC qS qRO = 2 * (qRO + (nC * 71 + qS * 58)) := by
  simp [engineQROm, honestSchemeCost, engineCost, engine_slots]

theorem engineQROi_eq (qS qROm : ℕ) : engineQROi P qS qROm = qROm + qS * 58 + 2 := by
  simp [engineQROi, engineCost, engine_slots]

/-- **The law of the seed of a piece holds for the model**: the dealer's draw is defined as
the derivation applied to a uniform seed. -/
theorem seedPieceLaw_engine : SeedPieceLaw (engineModel P) := fun _ => rfl

/-- A draw that nothing reads changes no probability. -/
theorem prEvent_drop_first {α : Type} [SampleableType α] (X : ProbComp Bool) :
    Pr{let b ← (do let _ ← ($ᵗ α : ProbComp α); X)}[b = true] = Pr{let b ← X}[b = true] := by
  simp only [map_bind]
  exact OracleComp.prEvent_bind_const _ _

/-- Key generation followed by a program, written out. -/
theorem keygenP_bind (K : PK → ProbComp Bool) :
    (keygenP P >>= fun x => K x.1) = (do
      let _ ← ($ᵗ B32 : ProbComp B32)
      let rho ← ($ᵗ B32 : ProbComp B32)
      let seed ← ($ᵗ B64 : ProbComp B64)
      K (publicKeyOf rho (partialKeyOf (P.expandA rho) (P.expandS seed)))) := by
  simp only [keygenP, bind_assoc, pure_bind]

/-- The dealer's draw followed by a program, written out. -/
theorem dealer_bind (K : B32 → Piece → ProbComp Bool) :
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let piece ← (P.expandS <$> ($ᵗ B64 : ProbComp B64) : ProbComp Piece)
      K rho piece) = (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let seed ← ($ᵗ B64 : ProbComp B64)
      K rho (P.expandS seed)) := by
  simp only [bind_map_left]

/-- **The law of key generation holds for the model.** -/
theorem keygenLaw_engine : KeygenLaw (engineModel P) := by
  intro f
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  simp only [run'_lift_bind]
  refine Eq.trans (congrArg (fun m : ProbComp Bool => Pr{let b ← m}[b = true])
    ((run'_lift_bind (engineModel P) (keygenP P) (fun x => f x.1) ∅).trans
      (keygenP_bind P fun pk => (simulateQ (engineModel P).roSpec.romImpl (f pk)).run' ∅))) ?_
  refine Eq.trans (prEvent_drop_first _) ?_
  exact (congrArg (fun m : ProbComp Bool => Pr{let b ← m}[b = true])
    (dealer_bind P fun rho piece => (simulateQ (engineModel P).roSpec.romImpl
      (f (publicKeyOf rho (partialKeyOf (P.expandA rho) piece)))).run' ∅)).symm

end Group101Proof.Engine
