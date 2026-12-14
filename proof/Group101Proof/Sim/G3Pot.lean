import Group101Proof.Sim.G3Hop

/-!
# A bad state reached step by step, with a potential that pays for it

`Sim/Plan.md`, section 5, game G3. A fresh 32-byte value repeats one already seen with
probability at most the number of values seen over `2^256`, and the number of values seen
grows along the run. This file gives the tool that sums these chances over a run, for
handlers whose steps are themselves runs. Nothing here speaks of a scheme.

* `BadLe U bad dead mx u`: whatever is made of the outcome of `mx`, if it has probability 0
  from a dead state and probability at most `U` of the state from every state that is not
  bad, then it has probability at most `u` after `mx`. `U` is a potential: what the rest of
  the run may still cost;
* `BadLe.of_safe`, `mono`, `bind`, `bind_pre`, `map`: how it is built;
* `BadLe.draw`: a draw that leads to a bad state only on an event of probability at most
  `p`, and otherwise to a state of potential at most `c`, with `p + c ≤ u`;
* `BadLe.simulateQ_run`: if every step, from a state that is neither bad nor dead, costs at
  most the potential of the state, so does every run;
* `run_count2`: a bound for each query on the difference of two numbers read off the state,
  summed over a run.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

/-- An event after a first part is at most as likely as an event of the first part, plus a
bound on it after every outcome of the first part outside that event. -/
theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (P : α → Prop) (c : ℝ≥0∞) (h : ∀ a ∈ support mx, ¬P a → prEvent (f a) ≤ c) :
    prEvent (mx >>= f) ≤ Pr{let a ← mx}[P a] + c := by
  have e := prEvent_bind_le_prEvent_add_of_support mx f P (fun y => y) (ε := c)
    (fun a ha hp => by rw [id_map']; exact h a ha hp)
  rwa [id_map'] at e

section Pot

variable {σ τ α β : Type}

/-- **A program costs at most `u` against the potential `U`.** Whatever is made of its
outcome, if it has probability 0 from a dead state, and probability at most `U` of the state
from every possible outcome that is not bad, then it has probability at most `u`. -/
def BadLe (U : σ → ℝ≥0∞) (bad dead : σ → Prop) (mx : ProbComp (α × σ)) (u : ℝ≥0∞) : Prop :=
  ∀ F : α × σ → ProbComp Prop, (∀ z, dead z.2 → prEvent (F z) = 0) →
    (∀ z ∈ support mx, ¬bad z.2 → prEvent (F z) ≤ U z.2) → prEvent (mx >>= F) ≤ u

namespace BadLe

variable {U : σ → ℝ≥0∞} {bad dead : σ → Prop}

/-- A program all of whose outcomes are dead, or not bad and of potential at most `u`. -/
theorem of_safe (mx : ProbComp (α × σ)) (u : ℝ≥0∞)
    (h : ∀ z ∈ support mx, dead z.2 ∨ (¬bad z.2 ∧ U z.2 ≤ u)) : BadLe U bad dead mx u :=
  fun F hd hF => prEvent_bind_le_const mx F u fun z hz => by
    rcases h z hz with hdz | ⟨hb, hu⟩
    · rw [hd z hdz]
      exact zero_le
    · exact (hF z hz hb).trans hu

theorem mono {mx : ProbComp (α × σ)} {u u' : ℝ≥0∞} (h : BadLe U bad dead mx u) (hu : u ≤ u') :
    BadLe U bad dead mx u' := fun F hd hF => (h F hd hF).trans hu

/-- **The cost passes along a bind**, to another state and another potential: the second
part, from an outcome of the first that is not bad, costs at most the potential of that
outcome, and gives only dead states from a dead state. -/
theorem bind {U₂ : τ → ℝ≥0∞} {bad₂ dead₂ : τ → Prop} {mx : ProbComp (α × σ)}
    {f : α × σ → ProbComp (β × τ)} {u : ℝ≥0∞} (h : BadLe U bad dead mx u)
    (hf : ∀ z ∈ support mx, ¬bad z.2 → BadLe U₂ bad₂ dead₂ (f z) (U z.2))
    (hdead : ∀ z, dead z.2 → ∀ w ∈ support (f z), dead₂ w.2) :
    BadLe U₂ bad₂ dead₂ (mx >>= f) u := fun F hd hF => by
  rw [bind_assoc]
  exact h (fun z => f z >>= F)
    (fun z hz => prEvent_bind_eq_zero _ _ fun w hw => hd w (hdead z hz w hw))
    (fun z hz hb => hf z hz hb F hd fun w hw =>
      hF w ((mem_support_bind_iff _ _ _).mpr ⟨z, hz, hw⟩))

/-- The cost passes under a first part that draws without a state. -/
theorem bind_pre {γ : Type} (d : ProbComp γ) {f : γ → ProbComp (α × σ)} {u : ℝ≥0∞}
    (h : ∀ c ∈ support d, BadLe U bad dead (f c) u) : BadLe U bad dead (d >>= f) u :=
  fun F hd hF => by
    rw [bind_assoc]
    exact prEvent_bind_le_const d _ u fun c hc => h c hc F hd fun z hz =>
      hF z ((mem_support_bind_iff _ _ _).mpr ⟨c, hc, hz⟩)

/-- A function of the outcome, to another state and another potential. -/
theorem map {U₂ : τ → ℝ≥0∞} {bad₂ dead₂ : τ → Prop} {mx : ProbComp (α × σ)} {u : ℝ≥0∞}
    (h : BadLe U bad dead mx u) (g : α × σ → β × τ) (hb : ∀ z, bad₂ (g z).2 → bad z.2)
    (hU : ∀ z, U₂ (g z).2 ≤ U z.2) (hd : ∀ z, dead z.2 → dead₂ (g z).2) :
    BadLe U₂ bad₂ dead₂ (g <$> mx) u := fun F hdF hF => by
  rw [bind_map_left]
  exact h (fun z => F (g z)) (fun z hz => hdF _ (hd z hz)) fun z hz hbz =>
    (hF (g z) (by rw [support_map]; exact ⟨z, hz, rfl⟩) fun hb2 => hbz (hb z hb2)).trans (hU z)

/-- **A draw.** The outcome is bad only on an event of probability at most `p`; outside it
the outcome is dead, or not bad and of potential at most `c`; and `p + c ≤ u`. -/
theorem draw {γ : Type} (d : ProbComp γ) (f : γ → α × σ) (P : γ → Prop) (p c u : ℝ≥0∞)
    (hP : Pr{let x ← d}[P x] ≤ p)
    (hgood : ∀ x ∈ support d, ¬P x → dead (f x).2 ∨ (¬bad (f x).2 ∧ U (f x).2 ≤ c))
    (hu : p + c ≤ u) : BadLe U bad dead (d >>= fun x => pure (f x)) u := fun F hd hF => by
  rw [bind_assoc]
  simp only [pure_bind]
  refine le_trans (le_trans (prEvent_bind_le_add d (fun x => F (f x)) P c fun x hx hnp => ?_)
    (add_le_add hP le_rfl)) hu
  rcases hgood x hx hnp with hdz | ⟨hb, hc⟩
  · rw [hd _ hdz]
    exact zero_le
  · exact (hF _ ((mem_support_bind_iff _ _ _).mpr ⟨x, hx, by rw [support_pure]; rfl⟩) hb).trans hc

/-- **The cost of a run.** If every step, from a state that is neither bad nor dead, costs at
most the potential of the state, and every step keeps a dead state dead, then every run from
a state that is not bad costs at most the potential of that state. -/
theorem simulateQ_run {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s, ¬bad s → ¬dead s → BadLe U bad dead ((impl t).run s) (U s))
    (hdead : ∀ t s, dead s → ∀ z ∈ support ((impl t).run s), dead z.2)
    (oa : OracleComp spec α) (s : σ) (hs : ¬bad s) :
    BadLe U bad dead ((simulateQ impl oa).run s) (U s) := by
  by_cases hd : dead s
  · exact of_safe _ _ fun z hz => Or.inl
      (OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl dead
        hdead oa hd z hz)
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure]
    change BadLe U bad dead (pure (a, s)) (U s)
    refine of_safe _ _ fun z hz => Or.inr ?_
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hs, le_refl _⟩
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind]
    refine bind (hstep t s hs hd) (fun z _ hb => ?_) fun z hz w hw =>
      OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl dead
        hdead (k z.1) hz w hw
    by_cases hd' : dead z.2
    · exact of_safe _ _ fun w hw => Or.inl
        (OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl dead
          hdead (k z.1) hd' w hw)
    · exact ih z.1 z.2 hb hd'

end BadLe

end Pot

/-- **A bound for each query on the difference of two numbers, summed over a run**: if each
query raises `a` by at most what it raises `b` by, and by `C` more when it is of the kind
`p`, a program with at most `n` queries of that kind raises `a` by at most what it raises `b`
by, and `C * n` more. -/
theorem run_count2 {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (a b : σ → ℕ) (p : ι → Prop) [DecidablePred p]
    (C : ℕ)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s),
      a w.2 + b s ≤ a s + b w.2 + (if p t then C else 0))
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : oa.IsQueryBoundP p n) (s : σ) (z : α × σ)
    (hz : z ∈ support ((simulateQ impl oa).run s)) : a z.2 + b s ≤ a s + b z.2 + C * n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (x, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hc, hk⟩ := h
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hs := hstep t s w hw
    have hi := ih w.1 (hk w.1) w.2 hz
    by_cases hp : p t
    · have hpos : 0 < n := hc.resolve_left (not_not.2 hp)
      have hm : C * (n - 1) + C = C * n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
        rw [Nat.succ_sub_one, Nat.mul_succ]
      simp only [hp, ↓reduceIte] at hs hi
      omega
    · simp only [hp, ↓reduceIte] at hs hi
      omega

end Group101Proof
