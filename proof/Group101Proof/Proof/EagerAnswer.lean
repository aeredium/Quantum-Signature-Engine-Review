import Group101Proof.Proof.Hiding

/-!
# An answer may be drawn before it is asked

`Proof/Plan.md`, hops G5 and G6. The matrix seed is the answer of `H` at an input that the
honest party asks in round 3, and that the adversary may ask before, once the honest random
string is revealed in round 2. The reduction is given the matrix seed at its start and writes
it into its table when the string is revealed. So the hop needs: at an input with no answer in
the table, drawing the answer now and writing it is the same, for everything a program returns,
as leaving the oracle to draw it when the input is first asked, by whoever asks it.

`eager_fresh_answer` is that statement, for any program and any table, with no loss. The cost
of the hop is then only the chance that the input already has an answer when the string is
drawn, which `honest_string_fresh` and `private_value_fresh` bound.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- **An answer may be drawn before it is asked.** `t` is an input with no answer in the table
`c`. Running a program from `c`, or first drawing a uniform answer, writing it at `t` and
running the program from the table so extended, gives the same probability to every event of
what the program returns and of what is made of it afterwards. -/
theorem eager_fresh_answer {α : Type} (oa : OracleComp (unifSpec + spec) α) (t : ι)
    (G : α → ProbComp Prop) (c : spec.QueryCache) (hc : c t = none) :
    prEvent ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c >>= fun z => G z.1) =
      prEvent (($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run (c.cacheQuery t y) >>=
          fun z => G z.1) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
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

/-- The same for the outcome of a program that ends with a truth value. -/
theorem eager_fresh_answer_true (oa : OracleComp (unifSpec + spec) Bool) (t : ι)
    (c : spec.QueryCache) (hc : c t = none) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c}[z.1 = true] =
      Pr{let z ← ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run (c.cacheQuery t y)}[
          z.1 = true] := by
  have key := eager_fresh_answer oa t (fun b => pure (b = true)) c hc
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc] using key

end Group101Proof
