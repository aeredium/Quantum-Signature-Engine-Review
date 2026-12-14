import Group101Proof.Proof.Cut

/-!
# A meter: a ceiling on the marked queries of any program

`Proof/Plan.md`, section 6.4. The resources of an adversary of the ideal game are bounds on
every path and from every state of its second stage, reachable or not, and that state holds a
continuation of the real adversary. So the bound cannot come from the real adversary's budget:
the reduction must count its own marked queries and stop asking past a ceiling.

* `meter p B alt` passes every query on. It counts the queries marked by `p`; past the ceiling
  `B` a marked query is not asked, and `alt` gives an answer in its place.
* `meter_bound`: a program run under the meter asks at most `B` marked queries less the count
  it starts from, whatever the program is, when `alt` asks no marked query.
* `meter_preserves`: a bound on queries of another kind that the program satisfies survives the
  meter, when `alt` asks no query of that kind.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- **The meter.** Marked queries are counted; past the ceiling they are answered by `alt` and
not asked. Every other query is passed on. -/
def meter (p : ι → Bool) (B : ℕ) (alt : (t : ι) → OracleComp spec (spec.Range t)) :
    QueryImpl spec (StateT ℕ (OracleComp spec)) where
  toFun t := fun n =>
    if p t = true then
      if n < B then (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n + 1)
      else alt t >>= fun u => pure (u, n)
    else (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n)

/-- One step of a run under the meter. -/
theorem meter_run_query_bind (p : ι → Bool) (B : ℕ)
    (alt : (t : ι) → OracleComp spec (spec.Range t)) {α : Type} (t : ι)
    (k : spec.Range t → OracleComp spec α) (n : ℕ) :
    (simulateQ (meter p B alt) ((liftM (spec.query t) : OracleComp spec _) >>= k)).run n =
      (meter p B alt t).run n >>= fun w => (simulateQ (meter p B alt) (k w.1)).run w.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  rfl

/-- **A program under the meter asks at most the ceiling.** From the count `n`, the run asks at
most `B - n` marked queries, for every program. -/
theorem meter_bound (p : ι → Bool) (B : ℕ) (alt : (t : ι) → OracleComp spec (spec.Range t))
    (halt : ∀ t, p t = true → IsQueryBoundP (alt t) (fun t => p t = true) 0)
    {α : Type} (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP ((simulateQ (meter p B alt) oa).run n) (fun t => p t = true) (B - n) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [meter_run_query_bind]
    change IsQueryBoundP ((if p t = true then
        if n < B then (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n + 1)
        else alt t >>= fun u => pure (u, n)
      else (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n)) >>= _) _ _
    by_cases hp : p t = true
    · rw [ite_eq_left hp]
      by_cases hn : n < B
      · rw [ite_eq_left hn, bind_assoc, isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        rw [pure_bind, ite_eq_left hp]
        exact (ih u (n + 1)).mono (by omega)
      · rw [ite_eq_right hn, bind_assoc]
        refine isQueryBoundP_bind_le (halt t hp) (fun u _ => ?_) (m := B - n) (by omega)
        rw [pure_bind]
        exact ih u n
    · rw [ite_eq_right hp, bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hp, fun u => ?_⟩
      rw [pure_bind, ite_eq_right hp]
      exact ih u n

/-- **The meter keeps a bound of another kind.** If the program asks at most `m` queries marked
by `q`, so does its run under the meter, from every count, when the answers given past the
ceiling ask no query marked by `q`. -/
theorem meter_preserves (p : ι → Bool) (B : ℕ) (alt : (t : ι) → OracleComp spec (spec.Range t))
    (q : ι → Prop) [DecidablePred q]
    (halt : ∀ t, p t = true → IsQueryBoundP (alt t) q 0)
    {α : Type} (oa : OracleComp spec α) {m : ℕ} (h : IsQueryBoundP oa q m) (n : ℕ) :
    IsQueryBoundP ((simulateQ (meter p B alt) oa).run n) q m := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure a =>
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hpos, hrest⟩ := h
    have hrestle : ∀ u, IsQueryBoundP (k u) q m :=
      fun u => (hrest u).mono (by split_ifs <;> omega)
    rw [meter_run_query_bind]
    change IsQueryBoundP ((if p t = true then
        if n < B then (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n + 1)
        else alt t >>= fun u => pure (u, n)
      else (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n)) >>= _) _ _
    by_cases hp : p t = true
    · rw [ite_eq_left hp]
      by_cases hn : n < B
      · rw [ite_eq_left hn, bind_assoc, isQueryBoundP_query_bind_iff]
        refine ⟨hpos, fun u => ?_⟩
        rw [pure_bind]
        exact ih u (hrest u) (n + 1)
      · rw [ite_eq_right hn, bind_assoc]
        refine isQueryBoundP_bind_le (halt t hp) (fun u _ => ?_) (m := m) (by omega)
        rw [pure_bind]
        exact ih u (hrestle u) n
    · rw [ite_eq_right hp, bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨hpos, fun u => ?_⟩
      rw [pure_bind]
      exact ih u (hrest u) n

end Group101Proof
