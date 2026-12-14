import Group101Proof.Proof.EagerAnswer

/-!
# An answer may be drawn before it is asked, for events that read the final table

`Proof/Plan.md`, section 7.4, part a. `eager_fresh_answer` speaks of what a program returns.
The hop of the matrix seed must also keep the events read on the final table of the hash (two
commitments with one answer, an opening not asked before its commitment). The two runs do not
end with the same table: the run that writes the answer early always holds it, and the run that
leaves it to the oracle holds it only if the input was asked. So the statement is for the
events that do not read the entry at that input, which is the case of the two events: they read
the entries under the two labels of the commitments, and the input of the matrix seed is under
a third.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- **An answer may be drawn before it is asked, for an event of the outcome and the final
table that does not read the entry at that input.** `t` is an input with no answer in the
table `c`. `G` is what is made of the outcome and the final table, and gives the same
probability whether or not the table holds an answer at `t`. Then running a program from `c`,
or first drawing a uniform answer, writing it at `t` and running the program from the table so
extended, gives `G` the same probability. -/
theorem eager_fresh_answer_table {α : Type} (oa : OracleComp (unifSpec + spec) α) (t : ι)
    (G : α × spec.QueryCache → ProbComp Prop)
    (hG : ∀ (a : α) (c' : spec.QueryCache) (y : spec.Range t), c' t = none →
      prEvent (G (a, c'.cacheQuery t y)) = prEvent (G (a, c')))
    (c : spec.QueryCache) (hc : c t = none) :
    prEvent ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c >>= G) =
      prEvent (($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run (c.cacheQuery t y) >>= G) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [OracleComp.prEvent_bind_congr_of_support _ _ (fun _ => G (a, c))
      fun y _ => hG a c y hc]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | query_bind t' k ih =>
    simp only [run_query_bind, bind_assoc]
    rcases t' with i | t'
    · have hstep : ∀ c' : spec.QueryCache,
          ((unifFwdImpl spec + spec.randomOracle) (Sum.inl i)).run c' =
            (fun a => (a, c')) <$> (liftM (unifSpec.query i) : ProbComp _) := by
        intro c'
        rw [QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM,
          bind_pure_comp]
        rfl
      simp only [hstep, bind_map_left]
      rw [prEvent_bind_bind_swap]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ih u c hc
    · simp only [QueryImpl.add_apply_inr]
      by_cases htt : t' = t
      · subst htt
        have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t' y) =
            pure (y, c.cacheQuery t' y) :=
          fun y => QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self c t' y)
        rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
        simp only [hR, pure_bind]
        rfl
      · rcases hct : c t' with _ | v
        · have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t y) =
              (fun u => (u, (c.cacheQuery t y).cacheQuery t' u)) <$>
                uniformSampleImpl (spec := spec) t' :=
            fun y => QueryImpl.withCaching_run_none _
              (by rw [QueryCache.cacheQuery_of_ne _ _ htt]; exact hct)
          rw [QueryImpl.withCaching_run_none _ hct, bind_map_left]
          simp only [hR, bind_map_left]
          rw [prEvent_bind_bind_swap]
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ?_
          have key := ih u (c.cacheQuery t' u)
            (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)]; exact hc)
          rw [key]
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
          rw [QueryCache.cacheQuery_comm c (Ne.symm htt) y u]
        · have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t y) =
              pure (v, c.cacheQuery t y) :=
            fun y => QueryImpl.withCaching_run_some _
              (by rw [QueryCache.cacheQuery_of_ne _ _ htt]; exact hct)
          rw [QueryImpl.withCaching_run_some _ hct, pure_bind]
          simp only [hR, pure_bind]
          exact ih v c hc

/-- **Filling an input at the end.** If the table holds no answer at `t`, a uniform answer is
drawn and written there; a table that holds one stays as it is. -/
def fillAt {α : Type} (t : ι) (z : α × spec.QueryCache) : ProbComp (α × spec.QueryCache) :=
  match z.2 t with
  | some _ => pure z
  | none => ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
      pure (z.1, z.2.cacheQuery t y)

/-- A table that holds an answer at `t` is not changed by the filling. -/
theorem fillAt_of_some {α : Type} (t : ι) (z : α × spec.QueryCache) (h : (z.2 t).isSome) :
    fillAt t z = pure z := by
  unfold fillAt
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  rw [hu]

/-- A table that holds no answer at `t` is given a uniform one. -/
theorem fillAt_of_none {α : Type} (t : ι) (z : α × spec.QueryCache) (h : z.2 t = none) :
    fillAt t z = ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
      pure (z.1, z.2.cacheQuery t y) := by
  unfold fillAt
  rw [h]

/-- **Leaving an answer to the oracle and filling it at the end is drawing it at the start.**
`t` is an input with no answer in the table `c`. Running a program from `c` and then writing a
uniform answer at `t` if none was given, or drawing the answer first, writing it and running
the program, give every event of the outcome and the final table the same probability. Unlike
`eager_fresh_answer_table` the event may read the entry at `t`; this is the form that can be
used for one part of a game after another, when a table is written between the parts. -/
theorem eager_fill {α : Type} (oa : OracleComp (unifSpec + spec) α) (t : ι)
    (G : α × spec.QueryCache → ProbComp Prop) (c : spec.QueryCache) (hc : c t = none) :
    prEvent ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c >>= fun z =>
        fillAt t z >>= G) =
      prEvent (($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run (c.cacheQuery t y) >>= G) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [fillAt_of_none t (a, c) hc, bind_assoc]
    simp only [pure_bind]
  | query_bind t' k ih =>
    simp only [run_query_bind, bind_assoc]
    rcases t' with i | t'
    · have hstep : ∀ c' : spec.QueryCache,
          ((unifFwdImpl spec + spec.randomOracle) (Sum.inl i)).run c' =
            (fun a => (a, c')) <$> (liftM (unifSpec.query i) : ProbComp _) := by
        intro c'
        rw [QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM,
          bind_pure_comp]
        rfl
      simp only [hstep, bind_map_left]
      rw [prEvent_bind_bind_swap]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ih u c hc
    · simp only [QueryImpl.add_apply_inr]
      by_cases htt : t' = t
      · subst htt
        have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t' y) =
            pure (y, c.cacheQuery t' y) :=
          fun y => QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self c t' y)
        rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
        simp only [hR, pure_bind]
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
        have hle := le_snd_of_mem_support_run (k y) (c.cacheQuery t' y) hz
        rw [fillAt_of_some t' z (by rw [hle (QueryCache.cacheQuery_self c t' y)]; rfl),
          pure_bind]
      · rcases hct : c t' with _ | v
        · have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t y) =
              (fun u => (u, (c.cacheQuery t y).cacheQuery t' u)) <$>
                uniformSampleImpl (spec := spec) t' :=
            fun y => QueryImpl.withCaching_run_none _
              (by rw [QueryCache.cacheQuery_of_ne _ _ htt]; exact hct)
          rw [QueryImpl.withCaching_run_none _ hct, bind_map_left]
          simp only [hR, bind_map_left]
          rw [prEvent_bind_bind_swap]
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ?_
          have key := ih u (c.cacheQuery t' u)
            (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)]; exact hc)
          rw [key]
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
          rw [QueryCache.cacheQuery_comm c (Ne.symm htt) y u]
        · have hR : ∀ y, (spec.randomOracle t').run (c.cacheQuery t y) =
              pure (v, c.cacheQuery t y) :=
            fun y => QueryImpl.withCaching_run_some _
              (by rw [QueryCache.cacheQuery_of_ne _ _ htt]; exact hct)
          rw [QueryImpl.withCaching_run_some _ hct, pure_bind]
          simp only [hR, pure_bind]
          exact ih v c hc

end Group101Proof
