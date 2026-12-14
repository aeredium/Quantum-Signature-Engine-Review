import Group101Proof.Proof.Binding

/-!
# No two commitments collide

A game is run with private coins and a lazily sampled random oracle. Some answers carry a value
(`val t u = some v`: the answer `u` at the input `t` is the commitment `v`); the others carry
none. If a uniform answer carries any one given value with probability at most `δ`, a run with at
most `q` counted oracle queries from the empty table ends with two different inputs whose answers
carry the same value with probability at most `q * (q * δ)`. Only the inputs whose answers can
carry a value need to be counted.

This is hop G1 of `Proof/Plan.md`: with 32-byte commitments `δ` is `1 / 2^256`, and the bound is
the term `Q^2 / 2^256` of the loss. The answers of the other labels, and of the hash functions of
the scheme, carry no value and are not counted.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- Two different inputs have answers in the table `c` that carry the same value. -/
def HasValueCollision {V : Type} (val : (t : ι) → spec.Range t → Option V)
    (c : spec.QueryCache) : Prop :=
  ∃ (t₁ t₂ : ι) (u₁ : spec.Range t₁) (u₂ : spec.Range t₂) (v : V),
    t₁ ≠ t₂ ∧ c t₁ = some u₁ ∧ c t₂ = some u₂ ∧ val t₁ u₁ = some v ∧ val t₂ u₂ = some v

variable {V : Type}

omit [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- An answer that carries no value creates no collision. -/
theorem hasValueCollision_cacheQuery_of_none (val : (t : ι) → spec.Range t → Option V)
    (c : spec.QueryCache) (t : ι) (u : spec.Range t) (hu : val t u = none)
    (h : HasValueCollision val (c.cacheQuery t u)) : HasValueCollision val c := by
  obtain ⟨t₁, t₂, u₁, u₂, v, hne, h1, h2, hv1, hv2⟩ := h
  have e1 : t₁ ≠ t := fun e => by
    subst e
    rw [QueryCache.cacheQuery_self] at h1
    cases h1
    rw [hu] at hv1
    cases hv1
  have e2 : t₂ ≠ t := fun e => by
    subst e
    rw [QueryCache.cacheQuery_self] at h2
    cases h2
    rw [hu] at hv2
    cases hv2
  rw [QueryCache.cacheQuery_of_ne _ _ e1] at h1
  rw [QueryCache.cacheQuery_of_ne _ _ e2] at h2
  exact ⟨t₁, t₂, u₁, u₂, v, hne, h1, h2, hv1, hv2⟩

/-- A fresh uniform answer at `t` collides with an answer already in a table whose answered
counted inputs lie in the finite set `F` with probability at most `|F| * δ`. -/
theorem prEvent_fresh_collision_le (counted : ι → Bool)
    (val : (t : ι) → spec.Range t → Option V) (δ : ℝ≥0∞)
    (hval : ∀ t v, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[val t u = some v] ≤ δ)
    (hfree : ∀ t, counted t = false → ∀ u, val t u = none)
    (c : spec.QueryCache) (F : Finset ι) (hF : ∀ t, counted t = true → (c t).isSome → t ∈ F)
    (hc : ¬ HasValueCollision val c) (t : ι) :
    Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[
      HasValueCollision val (c.cacheQuery t u)] ≤ (F.card : ℝ≥0∞) * δ := by
  classical
  have hcounted : ∀ (t' : ι) (u' : spec.Range t') (v : V), val t' u' = some v →
      counted t' = true := by
    intro t' u' v hv
    by_contra hcn
    rw [hfree t' (by simpa using hcn) u'] at hv
    cases hv
  refine le_trans (prEvent_mono_of_support _ _
    (fun u => ∃ t' ∈ F, ∃ (u' : spec.Range t') (v : V),
      c t' = some u' ∧ val t' u' = some v ∧ val t u = some v) fun u _ hu => ?_)
    (prEvent_exists_finset_le_card_mul F _ _ fun t' _ => ?_)
  · obtain ⟨t₁, t₂, u₁, u₂, v, hne, h1, h2, hv1, hv2⟩ := hu
    by_cases e1 : t₁ = t
    · subst e1
      have e2 : t₂ ≠ t₁ := fun e => hne e.symm
      rw [QueryCache.cacheQuery_self] at h1
      rw [QueryCache.cacheQuery_of_ne _ _ e2] at h2
      cases h1
      exact ⟨t₂, hF t₂ (hcounted t₂ u₂ v hv2) (by simp [h2]), u₂, v, h2, hv2, hv1⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ e1] at h1
      by_cases e2 : t₂ = t
      · subst e2
        rw [QueryCache.cacheQuery_self] at h2
        cases h2
        exact ⟨t₁, hF t₁ (hcounted t₁ u₁ v hv1) (by simp [h1]), u₁, v, h1, hv1, hv2⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e2] at h2
        exact False.elim (hc ⟨t₁, t₂, u₁, u₂, v, hne, h1, h2, hv1, hv2⟩)
  · rcases hct : c t' with _ | u'
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨u'', v, hget, -, -⟩ := hu
      cases hget
    · rcases hv : val t' u' with _ | v
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
        obtain ⟨u'', v, hget, hv', -⟩ := hu
        cases hget
        rw [hv] at hv'
        cases hv'
      · refine le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => ?_) (hval t v)
        obtain ⟨u'', v', hget, hv', hvt⟩ := hu
        cases hget
        rw [hv] at hv'
        cases hv'
        exact hvt

/-- The collision bound from a table without collision whose answered counted inputs lie in a
finite set `F`. -/
theorem collision_bound_from (counted : ι → Bool)
    (val : (t : ι) → spec.Range t → Option V) (δ : ℝ≥0∞)
    (hval : ∀ t v, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[val t u = some v] ≤ δ)
    (hfree : ∀ t, counted t = false → ∀ u, val t u = none)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) (F : Finset ι)
    (hF : ∀ t, counted t = true → (c₀ t).isSome → t ∈ F) (hc : ¬ HasValueCollision val c₀) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c₀}[
      HasValueCollision val z.2] ≤ (q : ℝ≥0∞) * (((F.card + q : ℕ) : ℝ≥0∞) * δ) := by
  classical
  induction oa using OracleComp.inductionOn generalizing q c₀ F with
  | pure a =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, c₀) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hc
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hpos, hrest⟩ := h
    have hrestle : ∀ u, IsQueryBoundP (mx u)
        (fun t => Sum.elim (fun _ => false) counted t = true) q :=
      fun u => (hrest u).mono (by split_ifs <;> omega)
    rw [run_query_bind]
    rcases t with i | t
    · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
      rw [QueryImpl.add_apply_inl] at hp
      rw [unifFwdImpl.snd_eq_of_mem_support_run i c₀ hp]
      exact ih p.1 (hrestle p.1) c₀ F hF hc
    · rw [QueryImpl.add_apply_inr]
      rcases hct : c₀ t with _ | u
      · rw [QueryImpl.withCaching_run_none _ hct, bind_map_left]
        by_cases hcnt : counted t = true
        · -- a fresh counted answer: it collides with an earlier one, or a later one collides
          have hq : q ≠ 0 := by
            have : 0 < q := by simpa [hcnt] using hpos
            omega
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
          have hrest' : ∀ u, IsQueryBoundP (mx u)
              (fun t => Sum.elim (fun _ => false) counted t = true) k := by
            intro u; simpa [hcnt] using hrest u
          have hF' : ∀ u (t' : ι), counted t' = true → ((c₀.cacheQuery t u) t').isSome →
              t' ∈ insert t F := by
            intro u t' hc' ht'
            by_cases e : t' = t
            · exact Finset.mem_insert.mpr (Or.inl e)
            · rw [QueryCache.cacheQuery_of_ne _ _ e] at ht'
              exact Finset.mem_insert.mpr (Or.inr (hF t' hc' ht'))
          have hcardF : (insert t F).card + k ≤ F.card + (k + 1) := by
            have := Finset.card_insert_le t F
            omega
          have hcont : ∀ u ∈ support (uniformSampleImpl (spec := spec) t),
              ¬ HasValueCollision val (c₀.cacheQuery t u) →
              prEvent ((fun z => HasValueCollision val z.2) <$>
                (simulateQ (unifFwdImpl spec + spec.randomOracle) (mx u)).run
                  (c₀.cacheQuery t u)) ≤
                (k : ℝ≥0∞) * (((F.card + (k + 1) : ℕ) : ℝ≥0∞) * δ) := by
            intro u _ hu
            refine (ih u (hrest' u) (c₀.cacheQuery t u) (insert t F) (hF' u) hu).trans ?_
            gcongr
          refine (prEvent_bind_le_prEvent_add_of_support _ _
            (fun u => HasValueCollision val (c₀.cacheQuery t u)) _ hcont).trans ?_
          have hfirst := prEvent_fresh_collision_le counted val δ hval hfree c₀ F hF hc t
          calc _ ≤ (F.card : ℝ≥0∞) * δ +
                  (k : ℝ≥0∞) * (((F.card + (k + 1) : ℕ) : ℝ≥0∞) * δ) := by
                gcongr
                exact hfirst
            _ ≤ ((F.card + (k + 1) : ℕ) : ℝ≥0∞) * δ +
                  (k : ℝ≥0∞) * (((F.card + (k + 1) : ℕ) : ℝ≥0∞) * δ) := by
                gcongr
                exact Nat.le_add_right _ _
            _ = ((k + 1 : ℕ) : ℝ≥0∞) * (((F.card + (k + 1) : ℕ) : ℝ≥0∞) * δ) := by
                push_cast
                ring
        · -- a fresh answer at an input that is not counted carries no value
          have hcnt' : counted t = false := by simpa using hcnt
          refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ => ?_
          refine ih u (hrestle u) (c₀.cacheQuery t u) F (fun t' hc' ht' => ?_)
            (fun hcoll => hc (hasValueCollision_cacheQuery_of_none val c₀ t u
              (hfree t hcnt' u) hcoll))
          have hne : t' ≠ t := fun e => by rw [e, hcnt'] at hc'; cases hc'
          rw [QueryCache.cacheQuery_of_ne _ _ hne] at ht'
          exact hF t' hc' ht'
      · rw [QueryImpl.withCaching_run_some _ hct, pure_bind]
        exact ih u (hrestle u) c₀ F hF hc

/-- **No two commitments collide.** `val t u` is the value that the answer `u` at the input `t`
carries, if any, and `δ` bounds the probability that a uniform answer carries a given value.
`counted` marks the inputs whose queries are counted; an answer at an input that is not counted
carries no value. A computation that makes at most `q` counted oracle queries (its private coins
and its other queries are not counted) is run with the lazily sampled random oracle from the
empty table. The probability that the final table holds, at two different inputs, answers that
carry the same value is at most `q * (q * δ)`. -/
theorem collision_bound (counted : ι → Bool)
    (val : (t : ι) → spec.Range t → Option V) (δ : ℝ≥0∞)
    (hval : ∀ t v, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[val t u = some v] ≤ δ)
    (hfree : ∀ t, counted t = false → ∀ u, val t u = none)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) counted t = true) q) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅}[
      HasValueCollision val z.2] ≤ (q : ℝ≥0∞) * ((q : ℝ≥0∞) * δ) := by
  have key := collision_bound_from counted val δ hval hfree oa h ∅ ∅
    (fun t _ ht => by simp at ht)
    (by rintro ⟨t₁, t₂, u₁, u₂, v, -, h1, -⟩; simp at h1)
  simpa using key

end Group101Proof
