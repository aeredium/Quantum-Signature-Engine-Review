import Group101Proof.StepA.Transfer

/-!
# Step A on a uniform key, and what it gives for the candidate hypothesis

`StepA/PlanRound1.md`, file 6. The theorem of `StepA/Transfer.lean` is taken over the draw of
the seed and of the vector, and brought to the form of the candidate hypothesis
`SimTransfersUpTo` of `StepA/Repair.lean`.

* `simLastSum`, `StepBadEnd`: the simulated game on a uniform key with its last state, and the
  bad event at its end: the flag is down, no session was started on the pair of the forgery,
  and `StepBad` holds for that pair;
* `stepA_sum`: under `VerifyShape`, for every adversary, a win in `simSumGame` is at most as
  likely as a forgery of `stepAForger` in the uniform-key game, plus the probability of
  the bad event. Nothing else is assumed;
* `simTransfersUpTo_of_stepBad`, `finalStep_of_stepBad`: so a bound `delta` on the probability
  of the bad event, for the adversaries within the budgets, gives `SimTransfersUpTo` for
  `paperSim` and `stepAForger` with the term `delta`, and the final step with that term.

The bound on the bad event is not proven in this file; `StepA/BadBound.lean` proves it
(`stepBadEnd_le`). The two theorems that take it as a premise are reductions.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- **The simulated game on a uniform key, with its last state.** -/
def simLastSum (A : IdealAdversary S) :
    ProbComp (Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H)) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    ($ᵗ S.Rk : ProbComp S.Rk) >>= fun t => simLast H F coin A rho t

/-- **The bad event of step A at the end of the simulated game**: the flag is down, no session
was started on the pair of the forgery, and `StepBad` holds for that pair. -/
def StepBadEnd (w : Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H)) : Prop :=
  w.2.2.failed = false ∧ (w.2.1.1.1, w.2.1.1.2.1) ∉ w.2.1.2.signed ∧
    StepBad H w.2.1.1.1 w.2.1.1.2.1 w.2.2

variable {H}

/-- **Step A on a uniform key, with the bad event left as a probability**, under
`VerifyShape`, for every adversary: a win in the simulated game on a uniform key is at most as
likely as a forgery of `stepAForger` in the uniform-key game, plus the probability of the
bad event at the end of the simulated game. -/
theorem stepA_sum (V : VerifyShape H) (A : IdealAdversary S) :
    Pr{let b ← simSumGame (paperSim H F coin) A}[b = true] ≤
      uniformKeyAdvantage S (stepAForger H F coin A) +
        Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] := by
  unfold uniformKeyAdvantage
  rw [schemeRuntime_evalDist_true]
  unfold uniformKeyGame simSumGame simLastSum
  simp only [run'_lift_bind]
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun rho => ?_
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun t => ?_
  have h := stepA_transfer F coin V A rho t
  rwa [schemeRuntime_evalDist_true] at h

/-- **A bound on the bad event gives the candidate hypothesis.** Under `VerifyShape`: if, for
the adversaries within the budgets, the bad event at the end of the simulated game has
probability at most `delta`, then `SimTransfersUpTo` holds for the simulator of the paper and
the forger `stepAForger`, with the term `delta`. -/
theorem simTransfersUpTo_of_stepBad (V : VerifyShape H) (qS qRO : ℕ) (delta : ℝ≥0∞)
    (hbad : ∀ A : IdealAdversary S, A.Bounded qS qRO →
      Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] ≤ delta) :
    SimTransfersUpTo (paperSim H F coin) (stepAForger H F coin) qS qRO delta :=
  fun A hA => (stepA_sum F coin V A).trans (add_le_add le_rfl (hbad A hA))

/-- **The final step with the probability of the bad event**, under `VerifyShape` and the law
of key generation, for every adversary: the advantage against the simulator of the paper is at
most the final terms of the programs built from `stepAForger`, plus the probability of the bad
event at the end of the simulated game. -/
theorem finalStep_stepA (V : VerifyShape H) (R₀ : Reductions S) (hkg : KeygenLaw S)
    (A : IdealAdversary S) :
    simAdvantage S (paperSim H F coin) A ≤
      (finalReductions (paperSim H F coin) (stepAForger H F coin) (KeyResampler.fibre S)
        R₀).finalTerms A + Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] := by
  refine (simAdvantage_le_simSumGame (paperSim H F coin) A).trans ?_
  refine (add_le_add (stepA_sum F coin V A) le_rfl).trans ?_
  refine (add_le_add (add_le_add
    (uniformKeyAdvantage_le_fibre hkg (stepAForger H F coin A)) le_rfl) le_rfl).trans ?_
  change keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) (stepAForger H F coin A)) +
      pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) (stepAForger H F coin A)) +
      Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] +
      pieceMLWEAdvantage S (honestDistinguisher (paperSim H F coin) A) ≤
    keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) (stepAForger H F coin A)) +
      pieceMLWEAdvantage S (honestDistinguisher (paperSim H F coin) A) +
      pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) (stepAForger H F coin A)) +
      Pr{let w ← simLastSum H F coin A}[StepBadEnd H w]
  exact le_of_eq (by ring)

/-- **The final step from a bound on the bad event**, through `finalStep_upTo`. -/
theorem finalStep_of_stepBad (V : VerifyShape H) (R₀ : Reductions S) (qS qRO : ℕ)
    (delta : ℝ≥0∞)
    (hbad : ∀ A : IdealAdversary S, A.Bounded qS qRO →
      Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] ≤ delta)
    (hkg : KeygenLaw S) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    simAdvantage S (paperSim H F coin) A ≤
      (finalReductions (paperSim H F coin) (stepAForger H F coin) (KeyResampler.fibre S)
        R₀).finalTerms A + delta :=
  finalStep_upTo (paperSim H F coin) (stepAForger H F coin) R₀ qS qRO delta
    (simTransfersUpTo_of_stepBad F coin V qS qRO delta hbad) hkg A hA

end Group101Proof
