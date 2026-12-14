import Group101Proof.Proof.HidingCond

/-!
# A bound on the ratio of two programs, and its product over a run

`Sim/Plan.md`, section 5, hop G9 (the paper's Appendix G, Game 10, and its Section 2.5). The
paper compares the real rejection sampling with one that does not use the secret by the
divergence of infinite order: every event is at most a factor more likely under the first than
under the second. The library has that divergence for measures in a module with no compiled
object here, and nothing for handlers, so the facts are proven directly, for programs that only
sample:

* `RatioLe mx my r`: every event of `mx` has at most `r` times its probability under `my`;
* `RatioLe.map`, `RatioLe.bind`: the bound passes through a function of the result, and two
  bounds multiply along a bind (the paper's Lemma 2.2: data processing, multiplicativity; the
  preservation of probabilities is the definition);
* `RatioLe.simulateQ_run`: two handlers whose answers compare with the factor `r ^ cost` give
  runs that compare with `r` to the power of the number of counted queries, when a potential on
  the state pays for the cost. The potential is there because the slots of an attempt are drawn
  at a later query than the one that is counted;
* `RatioLe.simulateQ_run_counted`: the case in which the counted queries are the ones that
  differ.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

/-- **A bound on the ratio of two programs.** Every event is at most `r` times as likely under
`mx` as under `my`. -/
def RatioLe {α : Type} (mx my : ProbComp α) (r : ℝ≥0∞) : Prop :=
  ∀ p : α → Prop, prEvent (p <$> mx) ≤ r * prEvent (p <$> my)

namespace RatioLe

variable {α β : Type}

/-- A program compares with itself with the factor 1. -/
theorem refl (mx : ProbComp α) : RatioLe mx mx 1 := fun p => by rw [one_mul]

/-- Equal programs compare with the factor 1. -/
theorem of_eq {mx my : ProbComp α} (h : mx = my) : RatioLe mx my 1 := h ▸ refl mx

/-- A larger factor is a weaker bound. -/
theorem mono {mx my : ProbComp α} {r r' : ℝ≥0∞} (h : RatioLe mx my r) (hr : r ≤ r') :
    RatioLe mx my r' := fun p => (h p).trans (mul_le_mul' hr le_rfl)

/-- **The probability of an event is carried over.** -/
theorem prEvent_le {mx my : ProbComp α} {r : ℝ≥0∞} (h : RatioLe mx my r) (p : α → Prop) :
    Pr{let x ← mx}[p x] ≤ r * Pr{let x ← my}[p x] := h p

/-- **A function of the result keeps the bound.** -/
theorem map {mx my : ProbComp α} {r : ℝ≥0∞} (h : RatioLe mx my r) (f : α → β) :
    RatioLe (f <$> mx) (f <$> my) r := fun p => by
  rw [prEvent_map, prEvent_map]
  exact h _

/-- The bound for the two laws, as measures on the type with every set measurable. -/
theorem measure_le {mx my : ProbComp α} {r : ℝ≥0∞} (h : RatioLe mx my r) :
    letI : MeasurableSpace α := ⊤
    𝒟[mx] ≤ r • 𝒟[my] := by
  let : MeasurableSpace α := ⊤
  refine Measure.le_iff.2 fun s _ => ?_
  have h1 := prEvent_eq_evalDist_of_discrete mx (fun x => x ∈ s)
  have h2 := prEvent_eq_evalDist_of_discrete my (fun x => x ∈ s)
  have h3 := h (fun x => x ∈ s)
  rw [h1, h2] at h3
  simpa using h3

/-- The bound for the expectation of a function. -/
theorem lintegral_le {mx my : ProbComp α} {r : ℝ≥0∞} (h : RatioLe mx my r) (g : α → ℝ≥0∞) :
    letI : MeasurableSpace α := ⊤
    ∫⁻ a, g a ∂𝒟[mx] ≤ r * ∫⁻ a, g a ∂𝒟[my] := by
  let : MeasurableSpace α := ⊤
  refine (lintegral_mono' h.measure_le le_rfl).trans ?_
  rw [lintegral_smul_measure]
  rfl

/-- **Two bounds multiply along a bind.** If the first parts compare with the factor `r₁` and,
after every result of the first, the second parts compare with the factor `r₂`, the whole
compares with `r₁ * r₂`. -/
theorem bind {mx my : ProbComp α} {f g : α → ProbComp β} {r₁ r₂ : ℝ≥0∞}
    (h : RatioLe mx my r₁) (hf : ∀ a ∈ support mx, RatioLe (f a) (g a) r₂) :
    RatioLe (mx >>= f) (my >>= g) (r₁ * r₂) := fun p => by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  have h1 : ∫⁻ a, prEvent (p <$> f a) ∂𝒟[mx] ≤ ∫⁻ a, r₂ * prEvent (p <$> g a) ∂𝒟[mx] :=
    lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete
      fun a ha => hf a ha p)
  have h2 : ∫⁻ a, r₂ * prEvent (p <$> g a) ∂𝒟[mx] = r₂ * ∫⁻ a, prEvent (p <$> g a) ∂𝒟[mx] :=
    lintegral_const_mul _ Measurable.of_discrete
  have h3 := h.lintegral_le fun a => prEvent (p <$> g a)
  calc ∫⁻ a, prEvent (p <$> f a) ∂𝒟[mx]
      ≤ r₂ * ∫⁻ a, prEvent (p <$> g a) ∂𝒟[mx] := h1.trans_eq h2
    _ ≤ r₂ * (r₁ * ∫⁻ a, prEvent (p <$> g a) ∂𝒟[my]) := mul_le_mul' le_rfl h3
    _ = r₁ * r₂ * ∫⁻ a, prEvent (p <$> g a) ∂𝒟[my] := by ring

/-- The same after a common first part. -/
theorem bind_right (mx : ProbComp α) {f g : α → ProbComp β} {r : ℝ≥0∞}
    (hf : ∀ a ∈ support mx, RatioLe (f a) (g a) r) : RatioLe (mx >>= f) (mx >>= g) r := by
  have h := bind (refl mx) hf
  rwa [one_mul] at h

/-- The same before a common second part. -/
theorem bind_left {mx my : ProbComp α} {r : ℝ≥0∞} (h : RatioLe mx my r) (f : α → ProbComp β) :
    RatioLe (mx >>= f) (my >>= f) r := by
  have h' := bind h (fun a _ => refl (f a))
  rwa [mul_one] at h'

section run

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **The bound over a run, with a potential.** Two handlers answer every query from every
state in which `I` holds with the factor `r ^ cost t s`. `I` is kept by the first handler. A
potential `pot` on the state pays for the cost: after a step, the cost and the new potential
are at most the old potential, plus one if the query is counted. Then for a program with at
most `q` counted queries the two runs compare with `r ^ (pot s₀ + q)`. -/
theorem simulateQ_run (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (r : ℝ≥0∞)
    (hr : 1 ≤ r) (C : ι → Prop) [DecidablePred C] (I : σ → Prop) (cost : ι → σ → ℕ)
    (pot : σ → ℕ)
    (hstep : ∀ t s, I s → RatioLe ((impl₁ t).run s) ((impl₂ t).run s) (r ^ cost t s))
    (hI : ∀ t s, I s → ∀ z ∈ support ((impl₁ t).run s), I z.2)
    (hpot : ∀ t s, I s → ∀ z ∈ support ((impl₁ t).run s),
      cost t s + pot z.2 ≤ pot s + if C t then 1 else 0)
    (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP C q) (s₀ : σ) (hs₀ : I s₀) :
    RatioLe ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) (r ^ (pot s₀ + q)) := by
  induction oa using OracleComp.inductionOn generalizing q s₀ with
  | pure a => exact (of_eq rfl).mono (one_le_pow₀ hr)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hb : RatioLe ((impl₁ t).run s₀ >>= fun us => (simulateQ impl₁ (k us.1)).run us.2)
        ((impl₂ t).run s₀ >>= fun us => (simulateQ impl₂ (k us.1)).run us.2)
        (r ^ cost t s₀ * r ^ (pot s₀ + q - cost t s₀)) := by
      refine bind (hstep t s₀ hs₀) fun z hz => ?_
      refine (ih z.1 (hcont z.1) z.2 (hI t s₀ hs₀ z hz)).mono (pow_le_pow_right₀ hr ?_)
      have hp := hpot t s₀ hs₀ z hz
      by_cases hC : C t
      · have hpos : 0 < q := hcan.resolve_left (not_not.2 hC)
        simp only [hC, ↓reduceIte] at hp ⊢
        omega
      · simp only [hC, ↓reduceIte] at hp ⊢
        omega
    refine hb.mono ?_
    rw [← pow_add]
    refine pow_le_pow_right₀ hr ?_
    obtain ⟨z, hz⟩ := OracleComp.support_nonempty ((impl₁ t).run s₀)
    have hp := hpot t s₀ hs₀ z hz
    by_cases hC : C t
    · have hpos : 0 < q := hcan.resolve_left (not_not.2 hC)
      simp only [hC, ↓reduceIte] at hp
      omega
    · simp only [hC, ↓reduceIte] at hp
      omega

/-- **The bound over a run, when the counted queries are the ones that differ.** The handlers
agree on every query that is not counted and compare with the factor `r` on a counted one.
For a program with at most `q` counted queries the runs compare with `r ^ q`. -/
theorem simulateQ_run_counted (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (r : ℝ≥0∞)
    (hr : 1 ≤ r) (C : ι → Prop) [DecidablePred C]
    (hC : ∀ t, C t → ∀ s, RatioLe ((impl₁ t).run s) ((impl₂ t).run s) r)
    (hnC : ∀ t, ¬ C t → ∀ s, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp spec α) {q : ℕ} (hq : oa.IsQueryBoundP C q) (s₀ : σ) :
    RatioLe ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) (r ^ q) := by
  have h := simulateQ_run impl₁ impl₂ r hr C (fun _ => True) (fun t _ => if C t then 1 else 0)
    (fun _ => 0)
    (fun t s _ => by
      by_cases h : C t
      · simpa only [h, ↓reduceIte, pow_one] using hC t h s
      · simpa only [h, ↓reduceIte, pow_zero] using of_eq (hnC t h s))
    (fun _ _ _ _ _ => trivial) (fun t s _ z _ => by simp) oa hq s₀ trivial
  simpa only [zero_add] using h

end run

end RatioLe

end Group101Proof
