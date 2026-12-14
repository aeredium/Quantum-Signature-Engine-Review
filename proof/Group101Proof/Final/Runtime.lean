import Group101Proof.Statement.Target
import VCVio.EvalDist.ProbabilityBounds

/-!
# Probabilities of the scheme's games as probabilities of plain programs

The advantages of the statement are taken with the hash functions of the scheme as a lazily
sampled random oracle (`schemeRuntime`). The lemmas here turn such an advantage into the
probability of an event of a plain probabilistic program, the form in which the hops of
`Final/Plan.md` are proven:

* `schemeRuntime_evalDist_true`: the advantage is the probability that the run with the oracle
  from the empty table ends with `true`;
* `run'_lift_bind`, `run'_lift`: a step that only samples runs apart from the oracle;
* `le_add_distinguishAdvantage`: in a game with a hidden bit, the probability of `true` in one
  world is at most that in the other world plus the advantage.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **An advantage as the probability of a run.** The probability of `true` under the runtime of
the scheme is the probability that the run with the lazily sampled oracle, from the empty table,
ends with `true`. -/
theorem schemeRuntime_evalDist_true (G : SchemeComp S Bool) :
    (schemeRuntime S).evalDist G {true} =
      Pr{let b ← (simulateQ S.roSpec.romImpl G).run' ∅}[b = true] := by
  rw [prEvent_eq_evalDist_singleton]
  rfl

/-- A step that only samples leaves the table of the oracle as it is: the run of the step
followed by `k` is the step followed by the run of `k` from the same table. -/
theorem run'_lift_bind {α β : Type} (x : ProbComp α) (k : α → SchemeComp S β)
    (c : S.roSpec.QueryCache) :
    (simulateQ S.roSpec.romImpl ((liftM x : SchemeComp S α) >>= k)).run' c =
      x >>= fun a => (simulateQ S.roSpec.romImpl (k a)).run' c := by
  rw [simulateQ_bind]
  exact roSim.run'_liftM_bind _ x _ c

/-- A program that only samples runs as it is. -/
theorem run'_lift {α : Type} (x : ProbComp α) (c : S.roSpec.QueryCache) :
    (simulateQ S.roSpec.romImpl (liftM x : SchemeComp S α)).run' c = x := by
  have h := run'_lift_bind S x (fun a => pure a) c
  simpa using h

/-- The advantage of a program that only samples is its own probability of `true`. -/
theorem schemeRuntime_evalDist_lift (x : ProbComp Bool) :
    (schemeRuntime S).evalDist (liftM x : SchemeComp S Bool) {true} =
      Pr{let b ← x}[b = true] := by
  rw [schemeRuntime_evalDist_true, run'_lift]

/-- Two probabilities differ by at most the distance of their real values. -/
theorem le_add_ofReal_abs_sub {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    x ≤ y + ENNReal.ofReal |x.toReal - y.toReal| := by
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  linarith [le_abs_self (x.toReal - y.toReal)]

/-- **A game with a hidden bit.** The probability of `true` in the world `true` is at most the
probability of `true` in the world `false` plus the advantage. -/
theorem le_add_distinguishAdvantage (G : Bool → SchemeComp S Bool) :
    (schemeRuntime S).evalDist (G true) {true} ≤
      (schemeRuntime S).evalDist (G false) {true} + distinguishAdvantage S G :=
  le_add_ofReal_abs_sub (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)

/-- The same with the two worlds exchanged. -/
theorem le_add_distinguishAdvantage' (G : Bool → SchemeComp S Bool) :
    (schemeRuntime S).evalDist (G false) {true} ≤
      (schemeRuntime S).evalDist (G true) {true} + distinguishAdvantage S G := by
  unfold distinguishAdvantage
  rw [abs_sub_comm]
  exact le_add_ofReal_abs_sub (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)

end Group101Proof
