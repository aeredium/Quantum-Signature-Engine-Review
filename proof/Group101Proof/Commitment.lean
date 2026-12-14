import VCVio.OracleComp.QueryTracking.Unpredictability
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# Hiding of a random-oracle commitment

A commitment `H(x)` by a random oracle `H : X → C` to a uniformly random hidden value `x` hides
it, up to the chance that the adversary queries the oracle at `x`, and that chance is at most
`q / |X|` for an adversary making at most `q` queries. The label of the hash is part of `X`.

The random oracle is VCVio's lazily sampled `cachingOracle` with uniform answers
(`UniformAnswerMeasure`). A uniformly random `x` or `c` is written as a finite average with
weights `1 / |X|` and `1 / |C|`.

Main statements: `sum_prEvent_fresh_cached_le`, `guessing_bound` (the guessing bound) and
`commitment_hiding` (the two games are within `q / |X|`).
-/

open OracleSpec OracleComp ENNReal

open scoped OracleSpec.PrimitiveQuery

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

section Guessing

variable {ι : Type} [DecidableEq ι] [Fintype ι] {spec : OracleSpec.{0, 0} ι}
  [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)]

omit [Fintype ι] [UniformAnswerMeasure spec] [∀ t, Fintype (spec.Range t)] in
/-- **A fresh first query.** If the cache holds no answer at `t`, running "query `t`, then
continue with `mx`" with the lazily sampled random oracle is the same as drawing the answer `u`
from the underlying oracle, storing it at `t`, and running `mx u` from the extended cache. -/
theorem run_cachingOracle_query_bind_of_none {α : Type} (t : spec.Domain)
    (mx : spec.Range t → OracleComp spec α) (cache₀ : QueryCache spec)
    (ht_none : cache₀ t = none) :
    (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
      (liftM (query t) >>= fun u =>
        (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  have hstep : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
      (liftM (query t) >>= fun u =>
        pure (u, cache₀.cacheQuery t u) : OracleComp spec _) := by
    simp only [cachingOracle.apply_eq, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.run_bind, StateT.run_get, pure_bind, ht_none]
    change (StateT.lift (PFunctor.FreeM.lift (P := spec.toPFunctor) t) cache₀ >>= _) = _
    simp only [StateT.lift, monad_norm,
      modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, StateT.run]
    rfl
  rw [hstep]; simp [monad_norm]

/-- **Counting form of the guessing bound.** A computation `oa` that makes at most `n` oracle
queries in total is run with the lazily sampled random oracle from the cache `cache₀`. Summed over
every oracle input `x`, the probability that `x` is cached at the end of the run although it was
not cached in `cache₀` is at most `n`. In words: a run can newly cache at most `n` inputs, whatever
the answers are, so the events "input `x` was newly cached" have total probability at most `n`. -/
theorem sum_prEvent_fresh_cached_le {α : Type}
    (oa : OracleComp spec α) (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (cache₀ : QueryCache spec) :
    (∑ x : ι, Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[
        (z.2 x).isSome ∧ cache₀ x = none]) ≤ (n : ℝ≥0∞) := by
  classical
  induction oa using OracleComp.inductionOn generalizing n cache₀ with
  | pure a =>
    rw [simulateQ_pure]
    refine le_of_eq_of_le (Finset.sum_eq_zero fun x _ => ?_) bot_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_
    change z ∈ support (pure (a, cache₀) : OracleComp _ _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨hsome, hnone⟩ := h
    simp [hnone] at hsome
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hbound
    obtain ⟨hpos, hrest⟩ := hbound
    by_cases ht : ∃ v, cache₀ t = some v
    · obtain ⟨v, hv⟩ := ht
      have hrun : (simulateQ cachingOracle (liftM (query t) >>= mx)).run cache₀ =
          (simulateQ cachingOracle (mx v)).run cache₀ := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
        have hcache : (liftM (cachingOracle t) : StateT _ (OracleComp spec) _).run cache₀ =
            pure (v, cache₀) := by
          simp [liftM, MonadLiftT.monadLift, MonadLift.monadLift,
            StateT.run_bind, StateT.run_get, hv, pure_bind, StateT.run_pure]
        rw [hcache, pure_bind]
        simp [OracleQuery.cont_query]
      rw [hrun]
      exact (ih v (n - 1) (hrest v) cache₀).trans (by exact_mod_cast Nat.sub_le n 1)
    · push Not at ht
      have ht_none : cache₀ t = none := Option.eq_none_iff_forall_ne_some.mpr ht
      rw [run_cachingOracle_query_bind_of_none t mx cache₀ ht_none]
      -- weights of the answers
      set w : spec.Range t → ℝ≥0∞ := fun u =>
        prEvent ((fun x => x = u) <$> (liftM (query t) : OracleComp spec (spec.Range t))) with hw
      have hwsum : ∑ u, w u ≤ 1 := by
        have h := prEvent_bind_eq_sum_fintype
          (liftM (query t) : OracleComp spec (spec.Range t)) (fun u => pure u) (fun _ => True)
        have h1 : ∀ u : spec.Range t,
            prEvent ((fun _ => True) <$> (pure u : OracleComp spec (spec.Range t))) = 1 := by
          intro u; rw [prEvent_pure]; simp
        simp only [h1, mul_one] at h
        rw [hw, ← h]
        exact prEvent_le_one _
      -- per-answer bound
      have hper : ∀ u : spec.Range t,
          (∑ x : ι, Pr{let z ← (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)}[
            (z.2 x).isSome ∧ cache₀ x = none]) ≤ (n : ℝ≥0∞) := by
        intro u
        have hih := ih u (n - 1) (hrest u) (cache₀.cacheQuery t u)
        have hpt : ∀ x : ι,
            Pr{let z ← (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)}[
              (z.2 x).isSome ∧ cache₀ x = none] ≤
            (if x = t then (1 : ℝ≥0∞) else 0) +
            Pr{let z ← (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)}[
              (z.2 x).isSome ∧ (cache₀.cacheQuery t u) x = none] := by
          intro x
          by_cases hx : x = t
          · simp only [hx, ↓reduceIte]
            exact (prEvent_le_one _).trans le_self_add
          · simp only [hx, ↓reduceIte, zero_add]
            refine prEvent_mono_of_support _ _ _ fun z _ h => ⟨h.1, ?_⟩
            exact (QueryCache.cacheQuery_of_ne cache₀ u hx).trans h.2
        calc _ ≤ ∑ x : ι, ((if x = t then (1 : ℝ≥0∞) else 0) +
              Pr{let z ← (simulateQ cachingOracle (mx u)).run (cache₀.cacheQuery t u)}[
                (z.2 x).isSome ∧ (cache₀.cacheQuery t u) x = none]) :=
              Finset.sum_le_sum fun x _ => hpt x
          _ ≤ 1 + ((n - 1 : ℕ) : ℝ≥0∞) := by
              rw [Finset.sum_add_distrib]
              gcongr
              simp
          _ = (n : ℝ≥0∞) := by
              rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hpos]
      simp only [prEvent_bind_eq_sum_fintype]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ u, w u * (n : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [← Finset.mul_sum]
              gcongr
              exact hper u
        _ ≤ (n : ℝ≥0∞) := by
              rw [← Finset.sum_mul]
              exact mul_le_of_le_one_left' hwsum

end Guessing


section Coupling

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}

/-- **One oracle step, coupled until the hidden input is queried.** Take two caches that differ
only in that the second also holds the answer `c` at the input `x`, which the first does not hold.
One query `t` to the lazily sampled random oracle from each cache can be coupled so that either
the first cache now holds `x` (the query was `x` itself), or both steps return the same answer and
the two new caches still differ only by the entry `c` at `x`. -/
theorem relTriple_cachingOracle_until_queried [UniformAnswerMeasure spec]
    [∀ t, Fintype (spec.Range t)] (x : ι) (c : spec.Range x)
    (t : spec.Domain) (s₁ s₂ : QueryCache spec)
    (hR : s₂ = s₁.cacheQuery x c) (hbad : ¬ (s₁ x).isSome) :
    RelTriple ((cachingOracle t).run s₁) ((cachingOracle t).run s₂)
      (fun p₁ p₂ => (p₁.2 x).isSome ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.cacheQuery x c)) := by
  have hx : s₁ x = none := by simpa using hbad
  by_cases htx : t = x
  · subst htx
    refine relTriple_post_mono (relTriple_prod (P := fun p => (p.2 t).isSome) (Q := fun _ => True)
      (fun a ha => ?_) fun _ _ => trivial) fun _ _ h => Or.inl h.1
    rw [cachingOracle.run_none hx, support_map] at ha
    obtain ⟨u, _, rfl⟩ := ha
    simp
  · have hst : s₂ t = s₁ t := by rw [hR, QueryCache.cacheQuery_of_ne _ _ htx]
    cases ht : s₁ t with
    | some v =>
      rw [cachingOracle.run_some ht, cachingOracle.run_some (hst.trans ht)]
      exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
    | none =>
      rw [cachingOracle.run_none ht, cachingOracle.run_none (hst.trans ht)]
      refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun a b hab => Or.inr ?_)
      cases hab
      refine ⟨rfl, ?_⟩
      subst hR
      exact QueryCache.cacheQuery_comm s₁ (Ne.symm htx) c a

/-- **A cached input stays cached.** If the cache holds an answer at `x` before one query to the
lazily sampled random oracle, it holds an answer at `x` after that query, in every outcome. -/
theorem isSome_cachingOracle_run_of_isSome (x : ι) (t : spec.Domain) (s : QueryCache spec)
    (hs : (s x).isSome) (z : spec.Range t × QueryCache spec)
    (hz : z ∈ support ((cachingOracle t).run s)) : (z.2 x).isSome := by
  cases ht : s t with
  | some v =>
    rw [cachingOracle.run_some ht, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact hs
  | none =>
    rw [cachingOracle.run_none ht, support_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    have hne : x ≠ t := fun h => by subst h; simp [ht] at hs
    rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hs

/-- **Identical until the hidden input is queried, first direction.** Run `oa` with the lazily
sampled random oracle from `cache` with the extra entry `x ↦ c`, and from `cache` alone. An event
of the output is at most as likely in the first run as in the second run, plus the probability
that the second run ends with `x` cached. -/
theorem prEvent_run_programmed_le [UniformAnswerMeasure spec]
    [∀ t, Fintype (spec.Range t)] {α : Type} (oa : OracleComp spec α) (x : ι) (c : spec.Range x)
    (cache : QueryCache spec) (E : α → Prop) :
    Pr{let z ← (simulateQ cachingOracle oa).run (cache.cacheQuery x c)}[E z.1] ≤
      Pr{let z ← (simulateQ cachingOracle oa).run cache}[E z.1] +
        Pr{let z ← (simulateQ cachingOracle oa).run cache}[(z.2 x).isSome] :=
  prEvent_simulateQ_run_right_le_add_prEvent_bad cachingOracle cachingOracle
    (fun s₁ s₂ => s₂ = s₁.cacheQuery x c) (fun s₁ => (s₁ x).isSome) oa
    (fun t s₁ s₂ hR hb => relTriple_cachingOracle_until_queried x c t s₁ s₂ hR hb)
    (fun t s hb z hz => isSome_cachingOracle_run_of_isSome x t s hb z hz)
    cache (cache.cacheQuery x c) (Or.inr rfl) E

/-- **Identical until the hidden input is queried, second direction.** Run `oa` with the lazily
sampled random oracle from `cache` alone, and from `cache` with the extra entry `x ↦ c`. An event
of the output is at most as likely in the first run as in the second run, plus the probability
that the first run ends with `x` cached. -/
theorem prEvent_run_le_programmed [UniformAnswerMeasure spec]
    [∀ t, Fintype (spec.Range t)] {α : Type} (oa : OracleComp spec α) (x : ι) (c : spec.Range x)
    (cache : QueryCache spec) (E : α → Prop) :
    Pr{let z ← (simulateQ cachingOracle oa).run cache}[E z.1] ≤
      Pr{let z ← (simulateQ cachingOracle oa).run (cache.cacheQuery x c)}[E z.1] +
        Pr{let z ← (simulateQ cachingOracle oa).run cache}[(z.2 x).isSome] :=
  prEvent_simulateQ_run_le_add_prEvent_bad cachingOracle cachingOracle
    (fun s₁ s₂ => s₂ = s₁.cacheQuery x c) (fun s₁ => (s₁ x).isSome) oa
    (fun t s₁ s₂ hR hb => relTriple_cachingOracle_until_queried x c t s₁ s₂ hR hb)
    (fun t s hb z hz => isSome_cachingOracle_run_of_isSome x t s hb z hz)
    cache (cache.cacheQuery x c) (Or.inr rfl) E

end Coupling


section Commitment

variable {X C : Type} [DecidableEq X] [Fintype X] [Nonempty X] [Fintype C]
  [UniformAnswerMeasure (X →ₒ C)]

omit [Nonempty X] in
/-- **Guessing bound.** The oracle is a lazily sampled random oracle from `X` to `C`. A
computation `oa` that does not depend on the hidden value `x` and makes at most `n` oracle
queries in total is run from the cache `cache₀`. Averaged over a uniformly random `x` in `X`
(each `x` has weight `1 / |X|`), the probability that `x` is cached at the end of the run although
it was not cached in `cache₀` is at most `n / |X|`. -/
theorem guessing_bound {α : Type} (oa : OracleComp (X →ₒ C) α) (n : ℕ)
    (hbound : IsTotalQueryBound oa n) (cache₀ : QueryCache (X →ₒ C)) :
    (∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
        Pr{let z ← (simulateQ cachingOracle oa).run cache₀}[
          (z.2 x).isSome ∧ cache₀ x = none]) ≤
      (n : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  exact sum_prEvent_fresh_cached_le oa n hbound cache₀

/-- **Real hiding game.** The hidden value `x` is uniform in `X` and the commitment `c` is uniform
in `C`. The adversary `A` receives `c` and runs with the lazily sampled random oracle whose cache
holds exactly the entry `x ↦ c`, so that `c` is the oracle's answer at `x`. The value is the
probability that `A` outputs `true`, averaged over `x` and `c` with weights `1 / |X|` and
`1 / |C|`. -/
noncomputable def hidingReal (A : C → OracleComp (X →ₒ C) Bool) : ℝ≥0∞ :=
  ∑ x : X, ∑ c : C, (Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
    Pr{let z ← (simulateQ cachingOracle (A c)).run ((∅ : QueryCache (X →ₒ C)).cacheQuery x c)}[
      z.1 = true]

/-- **Ideal hiding game.** The value `c` given to the adversary is uniform in `C` and independent
of the oracle: `A` receives `c` and runs with the lazily sampled random oracle from the empty
cache. The value is the probability that `A` outputs `true`, averaged over `c` with weight
`1 / |C|`. No hidden value appears in this game. -/
noncomputable def hidingIdeal (A : C → OracleComp (X →ₒ C) Bool) : ℝ≥0∞ :=
  ∑ c : C, (Fintype.card C : ℝ≥0∞)⁻¹ *
    Pr{let z ← (simulateQ cachingOracle (A c)).run (∅ : QueryCache (X →ₒ C))}[z.1 = true]

omit [DecidableEq X] [UniformAnswerMeasure (X →ₒ C)] in
/-- Averaging over a uniform `x` in `X` a quantity that does not depend on `x` leaves it
unchanged. -/
theorem sum_weight_const (f : C → ℝ≥0∞) :
    (∑ _x : X, ∑ c : C, (Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * f c) =
      ∑ c : C, (Fintype.card C : ℝ≥0∞)⁻¹ * f c := by
  have hne : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mul_assoc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
    ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_mul]

omit [Nonempty X] in
/-- **The real game is the commitment game.** The real game is the same as this one: `x` is
uniform in `X`, the oracle starts with the empty cache, the commitment `c` is obtained by querying
the oracle at `x`, and the adversary `A` then receives `c` and continues with the same oracle. So
in `hidingReal` the value `c` given to the adversary is the commitment `H(x)`. -/
theorem hidingReal_eq_query (A : C → OracleComp (X →ₒ C) Bool) :
    hidingReal A = ∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
      Pr{let z ← (simulateQ cachingOracle
        ((liftM ((query x : OracleQuery (X →ₒ C) C)) : OracleComp (X →ₒ C) C) >>= A)).run (∅ : QueryCache (X →ₒ C))}[
        z.1 = true] := by
  classical
  unfold hidingReal
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrun := run_cachingOracle_query_bind_of_none (spec := X →ₒ C) x A
    (∅ : QueryCache (X →ₒ C)) rfl
  rw [hrun, prEvent_bind_eq_sum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw : prEvent ((fun u => u = c) <$> (liftM ((query x : OracleQuery (X →ₒ C) C)) : OracleComp (X →ₒ C) C)) =
      (Fintype.card C : ℝ≥0∞)⁻¹ := by
    have h := prEvent_liftM_query_eq_card_div (spec := X →ₒ C) x (fun u : C => u = c)
    rw [Finset.filter_eq' Finset.univ c] at h
    simpa using h
  rw [hw, mul_assoc]

omit [Nonempty X] in
/-- **Probability that the adversary queries the hidden value.** In the ideal game, averaged over
a uniform `x` in `X` and a uniform `c` in `C`, the probability that an adversary making at most
`q` queries ends with `x` cached is at most `q / |X|`. -/
theorem sum_weight_queried_le (A : C → OracleComp (X →ₒ C) Bool) (q : ℕ)
    (hq : ∀ c, IsTotalQueryBound (A c) q) :
    (∑ x : X, ∑ c : C, (Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
      Pr{let z ← (simulateQ cachingOracle (A c)).run (∅ : QueryCache (X →ₒ C))}[
        (z.2 x).isSome]) ≤ (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [Finset.sum_comm]
  have hc : ∀ c : C,
      (∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
        Pr{let z ← (simulateQ cachingOracle (A c)).run (∅ : QueryCache (X →ₒ C))}[
          (z.2 x).isSome]) ≤
        (Fintype.card C : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) := by
    intro c
    have h := guessing_bound (A c) q (hq c) (∅ : QueryCache (X →ₒ C))
    calc _ = (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
            Pr{let z ← (simulateQ cachingOracle (A c)).run (∅ : QueryCache (X →ₒ C))}[
              (z.2 x).isSome] := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
            Pr{let z ← (simulateQ cachingOracle (A c)).run (∅ : QueryCache (X →ₒ C))}[
              (z.2 x).isSome ∧ (∅ : QueryCache (X →ₒ C)) x = none] := by
          gcongr with x _
          exact prEvent_mono_of_support _ _ _ fun z _ h => ⟨h, rfl⟩
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ _c : C,
        (Fintype.card C : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) :=
        Finset.sum_le_sum fun c _ => hc c
    _ = ((Fintype.card C : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) *
          ((q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)

/-- **Hiding, first inequality.** For an adversary making at most `q` oracle queries, the
probability of output `true` in the real game is at most that in the ideal game plus `q / |X|`. -/
theorem hidingReal_le_hidingIdeal_add (A : C → OracleComp (X →ₒ C) Bool) (q : ℕ)
    (hq : ∀ c, IsTotalQueryBound (A c) q) :
    hidingReal A ≤ hidingIdeal A + (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  unfold hidingReal hidingIdeal
  rw [← sum_weight_const (X := X)]
  refine le_trans ?_ (add_le_add le_rfl (sum_weight_queried_le A q hq))
  simp only [← Finset.sum_add_distrib, ← mul_add]
  gcongr with x _ c _
  exact prEvent_run_programmed_le (A c) x c ∅ (· = true)

/-- **Hiding, second inequality.** For an adversary making at most `q` oracle queries, the
probability of output `true` in the ideal game is at most that in the real game plus `q / |X|`. -/
theorem hidingIdeal_le_hidingReal_add (A : C → OracleComp (X →ₒ C) Bool) (q : ℕ)
    (hq : ∀ c, IsTotalQueryBound (A c) q) :
    hidingIdeal A ≤ hidingReal A + (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  unfold hidingReal hidingIdeal
  rw [← sum_weight_const (X := X)]
  refine le_trans ?_ (add_le_add le_rfl (sum_weight_queried_le A q hq))
  simp only [← Finset.sum_add_distrib, ← mul_add]
  gcongr with x _ c _
  exact prEvent_run_le_programmed (A c) x c ∅ (· = true)

/-- **Hiding of a random-oracle commitment.** A commitment `c = H(x)` by a random oracle `H` to a
uniformly random hidden value `x` in `X` hides it: for every adversary making at most `q` oracle
queries, the probabilities of output `true` in the real game (where `c` is the oracle's answer at
`x`) and in the ideal game (where `c` is independent of the oracle) differ by at most `q / |X|`,
in both directions. -/
theorem commitment_hiding (A : C → OracleComp (X →ₒ C) Bool) (q : ℕ)
    (hq : ∀ c, IsTotalQueryBound (A c) q) :
    hidingReal A ≤ hidingIdeal A + (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ ∧
      hidingIdeal A ≤ hidingReal A + (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ :=
  ⟨hidingReal_le_hidingIdeal_add A q hq, hidingIdeal_le_hidingReal_add A q hq⟩

end Commitment

end Group101Proof
