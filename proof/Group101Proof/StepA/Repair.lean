import Group101Proof.Final.FinalStep
import Group101Proof.Final.Resample

/-!
# A candidate repair: the hypothesis with an additive term, for bounded adversaries

`SimTransfers` asks an inequality with no slack of
every adversary. `SimTransfersUpTo` is the same inequality with an additive term `delta`, asked
only of the adversaries within the budgets `qS` and `qRO`. Nothing in `Statement/` is changed
by this file: the definition is a candidate, written here so that what follows from it is
proven and not only said.

* `simTransfersUpTo_of_simTransfers`: the hypothesis of the statement gives the candidate, for
  every budget and every term; so every theorem that holds under the candidate holds under the
  hypothesis as it stands;
* `finalStepUniform_upTo`: under the candidate, the first half of the final step holds with
  the term added, for adversaries within the budgets. The steps S1 to S3 of `Final/Plan.md` are
  used as they are;
* `finalStep_upTo`: with the law of key generation, the final step holds with the term added.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The candidate hypothesis.** For every adversary of the
ideal game that starts at most `qS` signing attempts and makes at most `qRO` hash queries: a
win in the simulated game on a uniform key is at most as likely as a forgery of `F A` under the
game's oracle, plus `delta`. -/
def SimTransfersUpTo (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) : Prop :=
  ∀ A : IdealAdversary S, A.Bounded qS qRO →
    Pr{let b ← simSumGame sim A}[b = true] ≤ uniformKeyAdvantage S (F A) + delta

/-- The hypothesis of the statement gives the candidate, for every budget and every term. -/
theorem simTransfersUpTo_of_simTransfers (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (h : SimTransfers sim F) :
    SimTransfersUpTo sim F qS qRO delta :=
  fun A _ => (h A).trans (le_add_right le_rfl)

/-- A larger term meets the candidate too. -/
theorem simTransfersUpTo_mono (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) {delta delta' : ℝ≥0∞} (hd : delta ≤ delta')
    (h : SimTransfersUpTo sim F qS qRO delta) : SimTransfersUpTo sim F qS qRO delta' :=
  fun A hA => (h A hA).trans (add_le_add le_rfl hd)

/-- **The first half of the final step under the candidate.** For an adversary within the
budgets, the advantage against the simulator is at most the advantage of the forger in the
uniform-key game, plus the Module-LWE advantage for a key piece of the distinguisher that runs
the simulated game, plus the term. -/
theorem finalStepUniform_upTo (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (h : SimTransfersUpTo sim F qS qRO delta)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    simAdvantage S sim A ≤
      uniformKeyAdvantage S (F A) + pieceMLWEAdvantage S (honestDistinguisher sim A) +
        delta := by
  refine (simAdvantage_le_simSumGame sim A).trans ?_
  rw [add_right_comm]
  exact add_le_add (h A hA) le_rfl

/-- **The final step under the candidate and the law of key generation.** For an adversary
within the budgets, the advantage against the simulator is at most the final terms of the
programs `finalReductions sim F (KeyResampler.fibre S) R₀`, plus the term. -/
theorem finalStep_upTo (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞)
    (h : SimTransfersUpTo sim F qS qRO delta) (hkg : KeygenLaw S)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    simAdvantage S sim A ≤
      (finalReductions sim F (KeyResampler.fibre S) R₀).finalTerms A + delta := by
  refine (finalStepUniform_upTo sim F qS qRO delta h A hA).trans ?_
  refine add_le_add ?_ le_rfl
  refine (add_le_add (uniformKeyAdvantage_le_fibre hkg (F A)) le_rfl).trans ?_
  change _ ≤ keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) (F A)) +
    pieceMLWEAdvantage S (honestDistinguisher sim A) +
      pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) (F A))
  rw [add_right_comm]

end Group101Proof
