import Group101Proof.Proof.FreshBad

/-!
# Binding with extraction for a random-oracle commitment

An adversary hands over a commitment and later an opening. The opening is checked by one query to
the lazily sampled random oracle. If the opening had no answer in the table at the moment the
commitment was handed over, the check passes with probability at most `(q + 1) * ε`, where `q`
bounds the oracle queries the adversary makes after the commitment and `ε` bounds the chance
that a uniform answer opens a given commitment.

So, up to that probability, every opening that will ever be accepted can be read from the table
at the moment of the commitment. This is hop G2 of `Proof/Plan.md` (the paper's Appendix D
argues it in words for its commit and reveal of the random strings).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- A run of two programs in sequence is the run of the first followed by the run of the second
from the table the first left. -/
theorem run_bind_eq {α β : Type} (oa : OracleComp (unifSpec + spec) α)
    (f : α → OracleComp (unifSpec + spec) β) (c : spec.QueryCache) :
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (oa >>= f)).run c =
      ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c >>= fun z =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (f z.1)).run z.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- After one query at `t`, the table holds the returned answer at `t`. -/
theorem snd_apply_of_mem_support_randomOracle (t : ι) (c : spec.QueryCache)
    {w : spec.Range t × spec.QueryCache} (hw : w ∈ support ((spec.randomOracle t).run c)) :
    w.2 t = some w.1 := by
  rcases hc : c t with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    simp
  · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact hc

/-- The check of an opening: one query at the opened input, returned with its answer. -/
def openCheck (t : ι) : OracleComp (unifSpec + spec) ((t : ι) × spec.Range t) :=
  (liftM ((unifSpec + spec).query (Sum.inr t)) : OracleComp (unifSpec + spec) _) >>= fun u =>
    pure ⟨t, u⟩

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- The check makes one oracle query. -/
theorem openCheck_bound (t : ι) (p : (unifSpec + spec).Domain → Prop) [DecidablePred p] :
    IsQueryBoundP (openCheck (spec := spec) t) p 1 := by
  unfold openCheck
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.one_pos, fun u => trivial⟩

/-- After the check, the table holds the returned answer at the opened input. -/
theorem openCheck_cached (t : ι) (c : spec.QueryCache)
    {w : ((t : ι) × spec.Range t) × spec.QueryCache}
    (hw : w ∈ support ((simulateQ (unifFwdImpl spec + spec.randomOracle)
      (openCheck (spec := spec) t)).run c)) :
    w.2 w.1.1 = some w.1.2 := by
  unfold openCheck at hw
  rw [run_query_bind, mem_support_bind_iff] at hw
  obtain ⟨p, hp, hw⟩ := hw
  rw [simulateQ_pure] at hw
  change w ∈ support (pure (⟨t, p.1⟩, p.2) : ProbComp _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  rw [QueryImpl.add_apply_inr] at hp
  exact snd_apply_of_mem_support_randomOracle t c hp

/-- A bound on a continuation event that may mention the first draw. -/
theorem prEvent_bind_dep_le {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : α → β → Prop) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, prEvent (p a <$> f a) ≤ ε) :
    prEvent (mx >>= fun a => p a <$> f a) ≤ ε := by
  have key := prEvent_bind_le_of_forall_le_of_support mx (fun a => p a <$> f a) (fun b => b)
    (ε := ε) (fun a ha => by simpa using h a ha)
  simpa using key

/-- **Binding with extraction.** The oracle is a lazily sampled random oracle, run with private
coins from the table `c₀`. `opens c t u` says that the answer `u` at the input `t` opens the
commitment `c`, and `ε` bounds the probability that a uniform answer opens a given commitment at
a given input.

A first stage `A₁` hands over a commitment `c` and a state. A second stage `A₂` gives an
opening `t`, an input of the oracle. The check queries the oracle at `t`. `counted` marks the
inputs whose queries are counted: no answer at an input that is not counted opens a commitment,
and `A₂` makes at most `q` counted queries. The probability that `t` had no answer in the table
when the first stage ended and that the answer at `t` opens `c` is at most `(q + 1) * ε`. -/
theorem binding_extraction {C σ : Type} (counted : ι → Bool)
    (opens : C → (t : ι) → spec.Range t → Prop) (ε : ℝ≥0∞)
    (hopens : ∀ c t,
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[opens c t u] ≤ ε)
    (hfree : ∀ c t, counted t = false → ∀ u, ¬ opens c t u)
    (A₁ : OracleComp (unifSpec + spec) (C × σ))
    (A₂ : C × σ → OracleComp (unifSpec + spec) ι) (q : ℕ)
    (hq : ∀ x, IsQueryBoundP (A₂ x) (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let z₁ ← (simulateQ (unifFwdImpl spec + spec.randomOracle) A₁).run c₀
       let z₂ ← (simulateQ (unifFwdImpl spec + spec.randomOracle)
         (A₂ z₁.1 >>= openCheck)).run z₁.2}[
      z₁.2 z₂.1.1 = none ∧ opens z₁.1.1 z₂.1.1 z₂.1.2] ≤ ((q + 1 : ℕ) : ℝ≥0∞) * ε := by
  refine prEvent_bind_dep_le _ _ _ fun z₁ _ => ?_
  have hb : IsQueryBoundP (A₂ z₁.1 >>= openCheck)
      (fun t => Sum.elim (fun _ => false) counted t = true) (q + 1) :=
    isQueryBoundP_bind (hq z₁.1) fun t _ => openCheck_bound t _
  refine le_trans (prEvent_mono_of_support _ _ _ fun z₂ hz₂ hE => ?_)
    (fresh_bad_answer_bound counted (opens z₁.1.1) ε (hopens z₁.1.1) (hfree z₁.1.1) _ hb z₁.2)
  rw [run_bind_eq, mem_support_bind_iff] at hz₂
  obtain ⟨y, -, hy⟩ := hz₂
  exact ⟨z₂.1.1, z₂.1.2, hE.1, openCheck_cached y.1 y.2 hy, hE.2⟩

end Group101Proof
