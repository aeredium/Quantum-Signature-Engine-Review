import Group101Proof.Proof.HidingCond

/-!
# Hiding, where the answer written afterwards is made from the commitment and fresh coins

`Sim/Plan.md`, section 5, hop G2. `deferred_hiding_cond` of `Proof/HidingCond.lean` asks that
the commitment determine the answer of the oracle: it takes a function `back` with
`back (v y) = y`. The commitment hash of the signing protocol reads 32 bytes of an answer that
may hold more (`HashShape`, `Statement/Target.lean`), so the 32 bytes do not determine the
answer, and that lemma does not apply to it. Here the answer written afterwards is drawn by a
program `fill` from the commitment, and what is asked is that a uniform answer with the
commitment read off it has the distribution of a commitment drawn apart with an answer filled
from it.

* `prEvent_defer_hidden_fill`: the hidden value may be drawn after the second stage, with the
  answer filled from the commitment;
* `hideIdealK`: the ideal game with the filled answer;
* `deferred_hiding_fill`: the statement of `deferred_hiding_cond` for it, with the same cost.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

section Hiding

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {τ ω σ X C : Type}

omit [DecidableEq ι] in
/-- **The hidden value may be drawn after the second stage, with the answer filled from the
commitment.** For a fixed state: drawing `x`, then the answer `y`, running `W` on the
commitment `v s x y` and ending with `G`, which may read the answer, is the same as drawing
the commitment by `unif s`, running `W`, drawing `x`, and filling an answer from the
commitment by `fill s x`; when a uniform answer with its commitment has the distribution of a
commitment drawn by `unif s` with an answer filled from it. -/
theorem prEvent_defer_hidden_fill (g : σ → X → ι)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C) (unif : σ → ProbComp C)
    (fill : (s : σ) → (x : X) → C → ProbComp (spec.Range (g s x)))
    (hjoint : ∀ s x,
      (($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
        (pure (v s x y, y) : ProbComp (C × spec.Range (g s x)))) =ᵈ
      (unif s >>= fun c => fill s x c >>= fun y =>
        (pure (c, y) : ProbComp (C × spec.Range (g s x)))))
    (s : σ) (sampx : ProbComp X) (W : C → ProbComp ω)
    (G : (x : X) → spec.Range (g s x) → ω → ProbComp Prop) :
    prEvent (sampx >>= fun x =>
        ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
          W (v s x y) >>= fun w => G x y w) =
      prEvent (unif s >>= fun c => W c >>= fun w => sampx >>= fun x =>
        fill s x c >>= fun y => G x y w) := by
  have h1 : ∀ x : X,
      prEvent (($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
          W (v s x y) >>= fun w => G x y w) =
        prEvent (unif s >>= fun c => W c >>= fun w => fill s x c >>= fun y => G x y w) := by
    intro x
    have h := ((hjoint s x).bind_left fun p => W p.1 >>= fun w => G x p.2 w).prEvent_eq id
    simp only [id_map, bind_assoc, pure_bind] at h
    rw [h]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
    exact prEvent_bind_bind_swap _ _ _
  rw [OracleComp.prEvent_bind_congr_of_support _ _ _ fun x _ => h1 x, prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
  exact prEvent_bind_bind_swap _ _ _

/-- **The ideal game with a filled answer, with a test and any continuation.** Where `b s`
holds, the commitment is drawn apart from the oracle and is not written; the second stage
runs on it; then the hidden value is drawn, an answer is filled from the commitment and
written at `g s x`, and `E` follows. Where it does not, `Else` follows, as in the real
game. -/
def hideIdealK (g : σ → X → ι) (fill : (s : σ) → (x : X) → C → ProbComp (spec.Range (g s x)))
    (unif : σ → ProbComp C) (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (b : σ → Bool) (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω) (c₀ : spec.QueryCache) : ProbComp ω :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    if b z.1 = true then
      unif z.1 >>= fun c =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
          samp z.1 >>= fun x =>
            fill z.1 x c >>= fun y => E z.1 w.1 x (w.2.cacheQuery (g z.1 x) y)
    else Else z.1 z.2

/-- **Hiding for a running table, with the answer filled from the commitment.** As
`deferred_hiding_cond`, where the commitment need not determine the answer of the oracle: the
answer written after the second stage is drawn by `fill` from the commitment. `hv` says that
the commitment of a uniform answer has the distribution of `unif s`; `hjoint` that a uniform
answer with its commitment has the distribution of a commitment drawn by `unif s` with an
answer filled from it. The cost is the same `q * β`, in both directions. -/
theorem deferred_hiding_fill (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (fill : (s : σ) → (x : X) → C → ProbComp (spec.Range (g s x))) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (hjoint : ∀ s x,
      (($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
        (pure (v s x y, y) : ProbComp (C × spec.Range (g s x)))) =ᵈ
      (unif s >>= fun c => fill s x c >>= fun y =>
        (pure (c, y) : ProbComp (C × spec.Range (g s x)))))
    (A : OracleComp (unifSpec + spec) σ) (b : σ → Bool)
    (D : σ → C → OracleComp (unifSpec + spec) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none) (P : ω → Prop) :
    Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideIdealK g fill unif samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β ∧
      Pr{let a ← hideIdealK g fill unif samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β := by
  -- the real game and the middle game agree up to the flag
  have hstep : Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] +
          Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] ∧
      Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] ≤
        Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] +
          Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] := by
    unfold hideRealC hideMidC
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      by_cases hb : b z.1 = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        simp only [map_bind]
        refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
        exact (afterRealC_afterMidC (g z.1 x) z.2 _ _ P).1
      · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
        exact le_add_right le_rfl
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      by_cases hb : b z.1 = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        simp only [map_bind]
        refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
        exact (afterRealC_afterMidC (g z.1 x) z.2 _ _ P).2
      · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
        exact le_add_right le_rfl
  -- what the middle game returns is what the ideal game returns
  have hmid : Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] =
      Pr{let a ← hideIdealK g fill unif samp A b D E Else c₀}[P a] := by
    unfold hideMidC hideIdealK afterMidC
    simp only [map_bind]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    by_cases hb : b z.1 = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      simp only [map_bind, Functor.map_map]
      exact prEvent_defer_hidden_fill g v unif fill hjoint z.1 (samp z.1)
        (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
        (fun x y w => (fun a => P a) <$> E z.1 w.1 x (w.2.cacheQuery (g z.1 x) y))
    · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
  -- the flag of the middle game: the second stage asked at the hidden input
  have hflag : Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] ≤
      (q : ℝ≥0∞) * β := by
    let A' : OracleComp (unifSpec + spec) σ :=
      A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c
    have hA' : IsQueryBoundP A' (fun t => Sum.elim (fun _ => false) counted t = true) q := hAD
    have key := hidden_input_fresh_of_input_guess counted g hcounted samp β hβ A' hA' c₀
    refine le_trans ?_ key
    have hrun : (simulateQ (unifFwdImpl spec + spec.randomOracle) A').run c₀ =
        (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
          unif z.1 >>= fun c =>
            (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
              pure (z.1, w.2) := by
      simp only [A', simulateQ_bind, StateT.run_bind, roSim.run_liftM, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    rw [hrun]
    unfold hideMidC afterMidC
    simp only [map_bind, bind_assoc, pure_bind, hc₀, true_and]
    refine prEvent_bind_mono_of_support _ _ _ fun z _ => ?_
    by_cases hb : b z.1 = true
    · rw [ite_eq_left hb]
      simp only [map_bind, Functor.map_map]
      refine le_of_eq ?_
      have h := prEvent_defer_hidden g v unif hv z.1 (samp z.1)
        (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
        (fun x _ w => pure ((w.2 (g z.1 x)).isSome = true))
      refine Eq.trans ?_ (h.trans ?_)
      · refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun x _ => ?_
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
        exact prEvent_map_const _ _
      · refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
        rw [map_eq_bind_pure_comp]
        rfl
    · rw [ite_eq_right hb, Functor.map_map]
      refine le_trans (le_of_eq ?_) zero_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun a _ ha => ?_
      exact Bool.false_ne_true ha
  rw [hmid] at hstep
  exact ⟨hstep.1.trans (add_le_add le_rfl hflag), hstep.2.trans (add_le_add le_rfl hflag)⟩

end Hiding

end Group101Proof
