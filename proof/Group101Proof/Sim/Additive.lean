import Group101Proof.Sim.RejectedBranch

/-!
# A one-sided additive bound between two programs, and its sum over a run

`Sim/Plan.md`, section 5, hop G7 (the paper's Appendix G, Game 8). Two games are the same
program except where a rare value is drawn; the first is then won at most as often as the
second plus the chance of the rare value, once for each place where it may be drawn. The
places are the slots of the attempts, which are drawn at a later query than the one that is
counted, so the sum over a run is taken with a potential, as for the factor
(`RatioLe.simulateQ_run`).

* `AddLe mx my e`: whatever follows, an event after `mx` is at most as likely as after `my`,
  plus `e`;
* `AddLe.bind`: two bounds add along a bind;
* `AddLe.slots`: over the slots drawn in order;
* `AddLe.simulateQ_run`: over a run, with a potential that pays for the cost.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

/-- A bound on the possible outputs of a common draw, with an error that depends on the
output, survives the draw with the mean of the error. -/
theorem prEvent_bind_le_add_lintegral {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (e : α → ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + e a) :
    letI : MeasurableSpace α := ⊤
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + ∫⁻ a, e a ∂𝒟[mx] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral', prEvent_bind_eq_lintegral',
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- The same with one error for all outputs. -/
theorem prEvent_bind_le_add_err {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (e : ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + e) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + e := by
  let : MeasurableSpace α := ⊤
  have key := prEvent_bind_le_add_lintegral mx f g (fun _ => e) h
  rwa [lintegral_const, evalDist_apply_univ_eq_one, mul_one] at key

/-- **A one-sided additive bound between two programs.** Whatever program follows, its event
is at most as likely after `mx` as after `my`, plus `e`. -/
def AddLe {α : Type} (mx my : ProbComp α) (e : ℝ≥0∞) : Prop :=
  ∀ K : α → ProbComp Prop, prEvent (mx >>= K) ≤ prEvent (my >>= K) + e

namespace AddLe

variable {α β : Type}

/-- A program compares with itself with no error. -/
theorem refl (mx : ProbComp α) : AddLe mx mx 0 := fun K => by rw [add_zero]

/-- Equal programs compare with no error. -/
theorem of_eq {mx my : ProbComp α} (h : mx = my) : AddLe mx my 0 := h ▸ refl mx

/-- A larger error is a weaker bound. -/
theorem mono {mx my : ProbComp α} {e e' : ℝ≥0∞} (h : AddLe mx my e) (he : e ≤ e') :
    AddLe mx my e' := fun K => (h K).trans (add_le_add le_rfl he)

/-- **The probability of an event is carried over.** -/
theorem prEvent_le {mx my : ProbComp α} {e : ℝ≥0∞} (h : AddLe mx my e) (p : α → Prop) :
    Pr{let x ← mx}[p x] ≤ Pr{let x ← my}[p x] + e := by
  have key := h fun a => pure (p a)
  rwa [bind_pure_comp, bind_pure_comp] at key

/-- **Two bounds add along a bind.** -/
theorem bind {mx my : ProbComp α} {f g : α → ProbComp β} {e₁ e₂ : ℝ≥0∞}
    (h : AddLe mx my e₁) (hf : ∀ a ∈ support mx, AddLe (f a) (g a) e₂) :
    AddLe (mx >>= f) (my >>= g) (e₁ + e₂) := fun K => by
  rw [bind_assoc, bind_assoc]
  calc prEvent (mx >>= fun a => f a >>= K)
      ≤ prEvent (mx >>= fun a => g a >>= K) + e₂ :=
        prEvent_bind_le_add_err mx _ _ e₂ fun a ha => hf a ha K
    _ ≤ prEvent (my >>= fun a => g a >>= K) + e₁ + e₂ :=
        add_le_add (h fun a => g a >>= K) le_rfl
    _ = prEvent (my >>= fun a => g a >>= K) + (e₁ + e₂) := add_assoc _ _ _

/-- The same after a common first part. -/
theorem bind_right (mx : ProbComp α) {f g : α → ProbComp β} {e : ℝ≥0∞}
    (hf : ∀ a ∈ support mx, AddLe (f a) (g a) e) : AddLe (mx >>= f) (mx >>= g) e := by
  have h := bind (refl mx) hf
  rwa [zero_add] at h

/-- The same before a common second part. -/
theorem bind_left {mx my : ProbComp α} {e : ℝ≥0∞} (h : AddLe mx my e) (f : α → ProbComp β) :
    AddLe (mx >>= f) (my >>= f) e := by
  have h' := bind h (fun a _ => refl (f a))
  rwa [add_zero] at h'

/-- A function of the result keeps the bound. -/
theorem map {mx my : ProbComp α} {e : ℝ≥0∞} (h : AddLe mx my e) (f : α → β) :
    AddLe (f <$> mx) (f <$> my) e := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind_left _

/-- **Bounds add over the slots drawn in order.** -/
theorem slots : ∀ (n : ℕ) (f g : Fin n → ProbComp α) (e : ℝ≥0∞),
    (∀ i, AddLe (f i) (g i) e) →
      AddLe (Statement.finMapM n f) (Statement.finMapM n g) ((n : ℝ≥0∞) * e)
  | 0, _, _, _, _ => by
    rw [Nat.cast_zero, zero_mul]
    exact refl _
  | n + 1, f, g, e, h => by
    have he : ((n + 1 : ℕ) : ℝ≥0∞) * e = e + (n : ℝ≥0∞) * e := by
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    change AddLe (f 0 >>= fun a => Statement.finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))
      (g 0 >>= fun a => Statement.finMapM n (fun i => g i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest)) _
    rw [he]
    refine bind (h 0) fun a _ => ?_
    exact bind_left (slots n _ _ e fun i => h i.succ) _

section run

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **The bound over a run, with a potential.** Two handlers answer every query from every
state within the error `cost t s * e`. A potential `pot` on the state pays for the cost: after
a step of the first handler, the cost and the new potential are at most the old potential,
plus one if the query is counted. Then for a program with at most `q` counted queries the two
runs compare within `(pot s₀ + q) * e`. -/
theorem simulateQ_run (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (e : ℝ≥0∞)
    (C : ι → Prop) [DecidablePred C] (cost : ι → σ → ℕ) (pot : σ → ℕ)
    (hstep : ∀ t s, AddLe ((impl₁ t).run s) ((impl₂ t).run s) ((cost t s : ℝ≥0∞) * e))
    (hpot : ∀ t s, ∀ z ∈ support ((impl₁ t).run s),
      cost t s + pot z.2 ≤ pot s + if C t then 1 else 0)
    (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP C q) (s₀ : σ) :
    AddLe ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀)
      (((pot s₀ + q : ℕ) : ℝ≥0∞) * e) := by
  induction oa using OracleComp.inductionOn generalizing q s₀ with
  | pure a => exact (of_eq rfl).mono zero_le
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hb : AddLe ((impl₁ t).run s₀ >>= fun us => (simulateQ impl₁ (k us.1)).run us.2)
        ((impl₂ t).run s₀ >>= fun us => (simulateQ impl₂ (k us.1)).run us.2)
        ((cost t s₀ : ℝ≥0∞) * e + ((pot s₀ + q - cost t s₀ : ℕ) : ℝ≥0∞) * e) := by
      refine bind (hstep t s₀) fun z hz => ?_
      refine (ih z.1 (hcont z.1) z.2).mono (mul_le_mul' (Nat.cast_le.2 ?_) le_rfl)
      have hp := hpot t s₀ z hz
      by_cases hC : C t
      · have hpos : 0 < q := hcan.resolve_left (not_not.2 hC)
        simp only [hC, ↓reduceIte] at hp ⊢
        omega
      · simp only [hC, ↓reduceIte] at hp ⊢
        omega
    refine hb.mono ?_
    rw [← add_mul, ← Nat.cast_add]
    refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
    obtain ⟨z, hz⟩ := OracleComp.support_nonempty ((impl₁ t).run s₀)
    have hp := hpot t s₀ z hz
    by_cases hC : C t
    · have hpos : 0 < q := hcan.resolve_left (not_not.2 hC)
      simp only [hC, ↓reduceIte] at hp
      omega
    · simp only [hC, ↓reduceIte] at hp
      omega

end run

end AddLe

end Group101Proof
