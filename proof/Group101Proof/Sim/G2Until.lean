import Group101Proof.Sim.G2Flag

/-!
# A run that stops, for two handlers on related states that agree until a bad state

`Sim/Plan.md`, section 5, game G2, goal (d4), sub-goal (i). `RelLe` of `Sim/DrawEarly.lean`
compares two programs on two states that are related, away from a bad state of the first. It
is carried over a whole run by `RelLe.simulateQ_run`. The games of (d4) are runs that stop
(`runUntil`), so the same is needed for them:

* `RelLe.same`, `RelLe.and_left`: a program compared with itself, and a relation made
  stronger by what the first program always leaves;
* `RelLe.run_stop`: two handlers whose steps away from the stop compare from related states,
  whose rules for stopping agree on related states, and the first of which keeps a bad state
  bad: their runs that stop compare from related states. The relation is any relation of the
  two states, so it may be the graph of a map of the state; `runUntil_proj_pr` is its case
  with no bad state;
* `runUntil_count`: a bound for each query, summed over a run that stops (`run_count` for
  `runUntil`);
* `prEvent_le_of_not_le`: an event is at most as likely as another when the second fails at
  most as often as the first.

Nothing here speaks of a scheme.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

namespace RelLe

variable {σ τ α : Type} {R : σ → τ → Prop} {bad : σ → Prop}

/-- A program compares with itself, when every outcome that is not bad is related to
itself. -/
theorem same {R : σ → σ → Prop} (mx : ProbComp (α × σ))
    (h : ∀ z ∈ support mx, ¬bad z.2 → R z.2 z.2) : RelLe R bad mx mx := fun F G hF hFG => by
  refine prEvent_bind_mono_of_support mx F G fun z hz => ?_
  by_cases hb : bad z.2
  · exact le_of_eq_of_le (hF z hb) zero_le
  · exact hFG z.1 z.2 z.2 hz hb (h z hz hb)

/-- The relation may be made stronger by a property of every outcome of the first program. -/
theorem and_left {mx : ProbComp (α × σ)} {my : ProbComp (α × τ)} (P : σ → Prop)
    (h : RelLe R bad mx my) (hP : ∀ z ∈ support mx, P z.2) :
    RelLe (fun s t => P s ∧ R s t) bad mx my := fun F G hF hFG =>
  h F G hF fun a s t hm hs hR => hFG a s t hm hs ⟨hP (a, s) hm, hR⟩

/-- **The comparison over a run that stops** (`Sim/Plan.md`, G2, (d4), (i)). Two handlers on
two states, with a relation of the states and a bad state of the first. From related states
with the first not bad: the two rules for stopping agree, and the steps away from the stop
compare. The first handler keeps a bad state bad. Then the runs that stop compare from
related states: whatever is made of where the first run stopped, if it has probability 0 from
a bad state, it is at most as likely as what is made of where the second run stopped on a
related state. -/
theorem run_stop {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT σ ProbComp)) (impl₂ : QueryImpl spec (StateT τ ProbComp))
    (stop₁ : ι → σ → Bool) (stop₂ : ι → τ → Bool)
    (hstop : ∀ t s s', ¬bad s → R s s' → stop₁ t s = stop₂ t s')
    (hstep : ∀ t s s', ¬bad s → R s s' → ¬stop₁ t s = true →
      RelLe R bad ((impl₁ t).run s) ((impl₂ t).run s'))
    (hbad : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (s' : τ) (h : ¬bad s → R s s') :
    RelLe R bad (runUntil impl₁ stop₁ oa s) (runUntil impl₂ stop₂ oa s') := by
  by_cases hb : bad s
  · exact of_bad _ fun z hz => (runUntil_support impl₁ stop₁ bad hbad oa s hb z hz).1
  induction oa using OracleComp.inductionOn generalizing s s' with
  | pure a =>
    rw [runUntil_pure, runUntil_pure]
    exact pure (Sum.inl a : Stopped spec α) s s' h
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, ← hstop t s s' hb (h hb)]
    by_cases hst : stop₁ t s = true
    · rw [ite_eq_left hst, ite_eq_left hst]
      exact pure (Sum.inr ⟨t, k⟩ : Stopped spec α) s s' h
    · rw [ite_eq_right hst, ite_eq_right hst]
      refine bind (hstep t s s' hb (h hb) hst)
        (fun a s1 t1 _ hs1 hR1 => ih a s1 t1 (fun _ => hR1) hs1) fun z hz w hw => ?_
      exact (runUntil_support impl₁ stop₁ bad hbad (k z.1) z.2 hz w hw).1

end RelLe

/-- **A bound for each query, summed over a run that stops**: if each query raises a number
read off the state by at most 1 when it is of the first kind and by at most `C` when it is of
the second, a program with at most `n₁` queries of the first kind and `n₂` of the second has
raised it by at most `n₁ + C * n₂` where its run stops. -/
theorem runUntil_count {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : ι → σ → Bool) (Φ : σ → ℕ)
    (p₁ p₂ : ι → Prop) [DecidablePred p₁] [DecidablePred p₂] (C : ℕ)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s),
      Φ w.2 ≤ Φ s + (if p₁ t then 1 else 0) + (if p₂ t then C else 0))
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h1 : oa.IsQueryBoundP p₁ n₁)
    (h2 : oa.IsQueryBoundP p₂ n₂) (s : σ) (z : Stopped spec α × σ)
    (hz : z ∈ support (runUntil impl stop oa s)) : Φ z.2 ≤ Φ s + n₁ + C * n₂ := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s with
  | pure a =>
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | query_bind t k ih =>
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    rw [ite_eq_right hst] at hz
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    obtain ⟨hc1, hk1⟩ := h1
    obtain ⟨hc2, hk2⟩ := h2
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hs := hstep t s w hw
    have hi := ih w.1 (hk1 w.1) (hk2 w.1) w.2 hz
    by_cases hp1 : p₁ t
    · have hpos1 : 0 < n₁ := hc1.resolve_left (not_not.2 hp1)
      by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
    · by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega

/-- **An event is at most as likely as another when the second fails at most as often as the
first.** Programs that only sample always give a result, so an event and its negation have
probabilities that add to 1. -/
theorem prEvent_le_of_not_le {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : α → Prop)
    (Q : β → Prop) (h : Pr{let b ← my}[¬Q b] ≤ Pr{let a ← mx}[¬P a]) :
    Pr{let a ← mx}[P a] ≤ Pr{let b ← my}[Q b] := by
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true mx P
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true my Q
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  have hne : Pr{let b ← my}[¬Q b] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  refine (ENNReal.add_le_add_iff_right hne).1 ?_
  rw [h₂, ← h₁]
  exact add_le_add le_rfl h

end Group101Proof
