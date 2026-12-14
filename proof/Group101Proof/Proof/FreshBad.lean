import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import VCVio.EvalDist.ProbabilityBounds

/-!
# A bad fresh answer, from any starting table

A game is run with private coins and a lazily sampled random oracle, from an answer table `c₀`
that an earlier stage left. An answer is *bad* by a predicate fixed before the run. If a uniform
answer is bad with probability at most `ε` at every input, a run with at most `q` oracle queries
ends with a bad answer at an input that had none in `c₀` with probability at most `q * ε`.

The ceremony needs the bound from the table at the moment a commitment is handed over
(`Proof/Plan.md`, hop G2), which is why the starting table is a parameter here.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- Some input with no answer in `c₀` has a bad answer in `c`. -/
def HasNewBad (c₀ c : spec.QueryCache) (bad : (t : ι) → spec.Range t → Prop) : Prop :=
  ∃ t u, c₀ t = none ∧ c t = some u ∧ bad t u

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
theorem not_hasNewBad_self (c₀ : spec.QueryCache) (bad : (t : ι) → spec.Range t → Prop) :
    ¬ HasNewBad c₀ c₀ bad := by
  rintro ⟨t, u, h0, h1, -⟩
  rw [h0] at h1
  cases h1

/-- One step of the oracle, unfolded: a run of "query `t`, then `mx`" is the step at `t` followed
by the run of `mx` from the table the step left. -/
theorem run_query_bind {α : Type} (t : (unifSpec + spec).Domain)
    (mx : (unifSpec + spec).Range t → OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    (simulateQ (unifFwdImpl spec + spec.randomOracle)
        ((liftM ((unifSpec + spec).query t) : OracleComp (unifSpec + spec) _) >>= mx)).run c =
      (((unifFwdImpl spec + spec.randomOracle) t).run c >>= fun p =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (mx p.1)).run p.2) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  rfl

/-- A step of the oracle only adds answers to the table. -/
theorem le_snd_of_mem_support_step (t : (unifSpec + spec).Domain) (c : spec.QueryCache)
    {w : (unifSpec + spec).Range t × spec.QueryCache}
    (hw : w ∈ support (((unifFwdImpl spec + spec.randomOracle) t).run c)) : c ≤ w.2 := by
  rcases t with i | t
  · rw [QueryImpl.add_apply_inl] at hw
    rw [unifFwdImpl.snd_eq_of_mem_support_run i c hw]
  · rw [QueryImpl.add_apply_inr] at hw
    rcases hc : c t with _ | u
    · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact QueryCache.le_cacheQuery _ hc
    · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]

/-- A run of the oracle only adds answers to the table. -/
theorem le_snd_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (c : spec.QueryCache) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c)) :
    c ≤ z.2 :=
  simulateQ_run_preservesInv _ (c ≤ ·)
    (fun t s hs _ hw => hs.trans (le_snd_of_mem_support_step t s hw)) oa c le_rfl z hz

/-- A bad answer that is new after a run from the table extended at `t` by an answer that is
not bad is new and bad with respect to the extended table too. -/
theorem hasNewBad_cacheQuery_of_not_bad (bad : (t : ι) → spec.Range t → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) (c₀ : spec.QueryCache) (t : ι) (u : spec.Range t)
    (hu : ¬ bad t u) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run
      (c₀.cacheQuery t u)))
    (hz' : HasNewBad c₀ z.2 bad) : HasNewBad (c₀.cacheQuery t u) z.2 bad := by
  obtain ⟨t', u', h0, hget, hb⟩ := hz'
  have hle := le_snd_of_mem_support_run oa (c₀.cacheQuery t u) hz
  by_cases ht : t' = t
  · subst ht
    have := hle (QueryCache.cacheQuery_self c₀ t' u)
    rw [hget] at this
    cases this
    exact False.elim (hu hb)
  · exact ⟨t', u', by rw [QueryCache.cacheQuery_of_ne _ _ ht]; exact h0, hget, hb⟩

/-- **A bad fresh answer, from any starting table.** `bad` is a predicate on answers and `ε`
bounds the probability that a uniform answer is bad, at every input. `counted` marks the inputs
whose queries are counted; an answer at an input that is not counted is never bad. A computation
that makes at most `q` counted queries to the oracle (its private coins and its other queries are
not counted) is run with the lazily sampled random oracle from the table `c₀`. The probability
that the final table holds a bad answer at an input that had no answer in `c₀` is at most
`q * ε`. -/
theorem fresh_bad_answer_bound (counted : ι → Bool) (bad : (t : ι) → spec.Range t → Prop)
    (ε : ℝ≥0∞)
    (hbad : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[bad t u] ≤ ε)
    (hfree : ∀ t, counted t = false → ∀ u, ¬ bad t u)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c₀}[
      HasNewBad c₀ z.2 bad] ≤ (q : ℝ≥0∞) * ε := by
  induction oa using OracleComp.inductionOn generalizing q c₀ with
  | pure a =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, c₀) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact not_hasNewBad_self c₀ bad
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hpos, hrest⟩ := h
    -- whatever the query, the rest stays within the whole budget
    have hrestle : ∀ u, IsQueryBoundP (mx u)
        (fun t => Sum.elim (fun _ => false) counted t = true) q :=
      fun u => (hrest u).mono (by split_ifs <;> omega)
    rw [run_query_bind]
    rcases t with i | t
    · -- a private coin: the table is unchanged
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
      rw [QueryImpl.add_apply_inl] at hp
      rw [unifFwdImpl.snd_eq_of_mem_support_run i c₀ hp]
      exact ih p.1 (hrestle p.1) c₀
    · rw [QueryImpl.add_apply_inr]
      rcases hct : c₀ t with _ | u
      · rw [QueryImpl.withCaching_run_none _ hct, bind_map_left]
        by_cases hcnt : counted t = true
        · -- a fresh counted answer: it is bad itself, or a later one is
          have hq : 0 < q := by simpa [hcnt] using hpos
          have hrest' : ∀ u, IsQueryBoundP (mx u)
              (fun t => Sum.elim (fun _ => false) counted t = true) (q - 1) := by
            intro u; simpa [hcnt] using hrest u
          have hcont : ∀ u ∈ support (uniformSampleImpl (spec := spec) t), ¬ bad t u →
              prEvent ((fun z => HasNewBad c₀ z.2 bad) <$>
                (simulateQ (unifFwdImpl spec + spec.randomOracle) (mx u)).run
                  (c₀.cacheQuery t u)) ≤ ((q - 1 : ℕ) : ℝ≥0∞) * ε := by
            intro u _ hu
            exact le_trans (prEvent_mono_of_support _ _ _ fun z hz hz' =>
              hasNewBad_cacheQuery_of_not_bad bad (mx u) c₀ t u hu hz hz')
              (ih u (hrest' u) (c₀.cacheQuery t u))
          refine (prEvent_bind_le_prEvent_add_of_support _ _ (bad t) _ hcont).trans ?_
          calc _ ≤ ε + ((q - 1 : ℕ) : ℝ≥0∞) * ε := by
                gcongr
                exact hbad t
            _ = (q : ℝ≥0∞) * ε := by
                conv_rhs => rw [← Nat.succ_pred_eq_of_pos hq]
                rw [Nat.pred_eq_sub_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
                ring
        · -- a fresh answer at an input that is not counted: it is never bad
          have hcnt' : counted t = false := by simpa using hcnt
          refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ => ?_
          exact le_trans (prEvent_mono_of_support _ _ _ fun z hz hz' =>
            hasNewBad_cacheQuery_of_not_bad bad (mx u) c₀ t u (hfree t hcnt' u) hz hz')
            (ih u (hrestle u) (c₀.cacheQuery t u))
      · -- a cached answer: nothing new
        rw [QueryImpl.withCaching_run_some _ hct, pure_bind]
        exact ih u (hrestle u) c₀

end Group101Proof
