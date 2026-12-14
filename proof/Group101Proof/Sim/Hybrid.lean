import Group101Proof.Sim.Ratio
import Group101Proof.Proof.Hiding
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Hybrids over sessions

`Sim/Plan.md`, section 5, hops G2, G4 and G8 (the paper's Appendix G, Games 2, 3 and 9). The
paper replaces the commitments of the signing calls one by one and pays a Module-LWE advantage
for each. The statement has one distinguisher for all of them (`Reductions.toMLWEMask`), so
the proof needs the hybrid in the form in which one program draws the place of the
replacement:

* `hybrid_index`: for a chain of games `G 0, …, G (n + 1)`, the first and the last differ by
  `n + 1` times the difference between "draw `i`, play `G i`" and "draw `i`, play `G (i + 1)`".
  It is an identity of probabilities;
* `hybrid_index_le`: the same as a bound with the distance of the two, in the form of
  `distinguishAdvantage`.

For hops that are statistical the library has the sum over the counted queries of a run as a
distance of the two runs. `prEvent_simulateQ_run_le_add_counted` is that theorem for an event,
in the form the hops use.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

/-- A number below `n + 1`, drawn uniformly. -/
def unifIdx (n : ℕ) : ProbComp (Fin (n + 1)) := liftM (unifSpec.query n)

/-- A given number below `n + 1` is drawn with probability `1 / (n + 1)`. -/
theorem prEvent_unifIdx_eq (n : ℕ) (i : Fin (n + 1)) :
    Pr{let y ← unifIdx n}[y = i] = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have key := prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun y => y = i)
  refine key.trans ?_
  have h1 : (Finset.univ.filter fun y : unifSpec.Range n => y = i).card = 1 := by
    rw [Finset.filter_eq' Finset.univ i]
    simp
  have h2 : Fintype.card (unifSpec.Range n) = n + 1 := by
    change Fintype.card (Fin (n + 1)) = n + 1
    rw [Fintype.card_fin]
  rw [h1, h2]
  simp

/-- A game played at a drawn place: the mean of the games at the places. -/
theorem prEvent_unifIdx_bind (n : ℕ) (f : ℕ → ProbComp Prop) :
    ((n + 1 : ℕ) : ℝ≥0∞) * prEvent (unifIdx n >>= fun i => f i.val) =
      ∑ i ∈ Finset.range (n + 1), prEvent (f i) := by
  have key := prEvent_bind_eq_sum_fintype (unifIdx n) (fun i => f i.val) (fun x => x)
  simp only [id_map'] at key
  rw [key]
  simp only [prEvent_unifIdx_eq]
  rw [← Finset.mul_sum, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => prEvent (f i)) (n + 1)

/-- **The hybrid with a drawn place, as an identity.** For games `G 0, …, G (n + 1)`: the first
game, and `n + 1` times the game one step on from a drawn place, weigh as much as the last game
and `n + 1` times the game at the drawn place. -/
theorem hybrid_index (G : ℕ → ProbComp Prop) (n : ℕ) :
    prEvent (G 0) + ((n + 1 : ℕ) : ℝ≥0∞) * prEvent (unifIdx n >>= fun i => G (i.val + 1)) =
      prEvent (G (n + 1)) +
        ((n + 1 : ℕ) : ℝ≥0∞) * prEvent (unifIdx n >>= fun i => G i.val) := by
  rw [prEvent_unifIdx_bind n fun i => G (i + 1), prEvent_unifIdx_bind n G]
  rw [add_comm (prEvent (G 0)), ← Finset.sum_range_succ' (fun i => prEvent (G i)) (n + 1),
    Finset.sum_range_succ (fun i => prEvent (G i)) (n + 1), add_comm]

/-- **The hybrid with a drawn place, as a bound.** The first game is won at most as often as
the last, plus `n + 1` times the distance between the game at a drawn place and the game one
step on from it. The distance is written as `distinguishAdvantage` writes it. -/
theorem hybrid_index_le (G : ℕ → ProbComp Prop) (n : ℕ) :
    prEvent (G 0) ≤ prEvent (G (n + 1)) + ((n + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal |(prEvent (unifIdx n >>= fun i => G i.val)).toReal -
        (prEvent (unifIdx n >>= fun i => G (i.val + 1))).toReal| := by
  set r := prEvent (unifIdx n >>= fun i => G i.val) with hr
  set u := prEvent (unifIdx n >>= fun i => G (i.val + 1)) with hu
  have hid : prEvent (G 0) + ((n + 1 : ℕ) : ℝ≥0∞) * u =
      prEvent (G (n + 1)) + ((n + 1 : ℕ) : ℝ≥0∞) * r := hybrid_index G n
  have hru : r ≤ u + ENNReal.ofReal |r.toReal - u.toReal| := by
    have hrt : r ≠ ⊤ := prEvent_ne_top _
    have hut : u ≠ ⊤ := prEvent_ne_top _
    rw [← ENNReal.ofReal_toReal hrt, ← ENNReal.ofReal_toReal hut,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    linarith [le_abs_self (r.toReal - u.toReal)]
  have hfin : ((n + 1 : ℕ) : ℝ≥0∞) * u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (prEvent_ne_top _)
  have h1 : prEvent (G 0) + ((n + 1 : ℕ) : ℝ≥0∞) * u ≤
      (prEvent (G (n + 1)) + ((n + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal |r.toReal - u.toReal|) + ((n + 1 : ℕ) : ℝ≥0∞) * u := by
    rw [hid, add_assoc, ← mul_add, add_comm (ENNReal.ofReal _)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl hru)
  exact (ENNReal.add_le_add_iff_right hfin).1 h1

section run

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}

/-- **The statistical hybrid over the counted queries of a run, for an event.** Two handlers
answer a counted query from a state that is not bad within the distance `ε`, and answer every
other query from such a state alike; a bad state stays bad under the first. For a program with
at most `q` counted queries, an event of the first run is at most as likely as under the
second, plus `q * ε`, plus the probability that the first run ends in a bad state. -/
theorem prEvent_simulateQ_run_le_add_counted
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (C : ι → Prop) [DecidablePred C] {ε : ℝ≥0∞}
    (hC : ∀ t, C t → ∀ s, ¬ bad s →
      letI : MeasurableSpace (spec.Range t × σ) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (hnC : ∀ t, ¬ C t → ∀ s, ¬ bad s → (impl₁ t).run s = (impl₂ t).run s)
    (hbad : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP C q) (s₀ : σ)
    (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z] +
        ((q : ℝ≥0∞) * ε + Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2]) := by
  let : MeasurableSpace (α × σ) := ⊤
  have h1 := prEvent_le_prEvent_add_measureETVDist ((simulateQ impl₁ oa).run s₀)
    ((simulateQ impl₂ oa).run s₀) p Measurable.of_discrete
  have h2 :=
    OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad
      impl₁ impl₂ bad C hC hnC hbad oa hq s₀
  exact h1.trans (add_le_add le_rfl h2)

end run

end Group101Proof
