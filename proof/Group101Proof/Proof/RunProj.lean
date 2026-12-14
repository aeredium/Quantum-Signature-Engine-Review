import Group101Proof.Proof.RedLists

/-!
# A run seen through a map on its state, up to its stop

`Proof/Plan.md`, section 11. The stages of the last game and the stages of the reduction are
compared through a common handler on a smaller state: each side maps its own state onto that
state, and a step of the side, mapped, is the step of the common handler. `runUntil_proj` is
the statement for a run that stops: it is `simulateQ_run_map_state` for `runUntil`, and the
step equation is asked only on the states of an invariant and away from the stop, as the
frames ask it.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'}
  {σ κ α : Type}

/-- **A run that stops, seen through a map on its state.** `p` maps the states of `impl` onto
the states of `core`. On the states of an invariant `I` that every step away from the stop
keeps: the two rules for stopping agree, and a step of `impl` away from the stop, with `p`
applied to the state it ends in, is the step of `core` from the mapped state. Then the run of
`impl` that stops, mapped, is the run of `core` that stops. -/
theorem runUntil_proj (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (core : QueryImpl spec (StateT κ (OracleComp spec'))) (p : σ → κ)
    (stop : ι → σ → Bool) (stopc : ι → κ → Bool) (I : σ → Prop)
    (hstop : ∀ t s, I s → stop t s = stopc t (p s))
    (hstep : ∀ t s, I s → ¬ stop t s = true →
      (fun w : spec.Range t × σ => (w.1, p w.2)) <$> (impl t).run s = (core t).run (p s))
    (hI : ∀ t s, I s → ¬ stop t s = true → ∀ w ∈ support ((impl t).run s), I w.2)
    (oa : OracleComp spec α) (s : σ) (hs : I s) :
    (fun z : Stopped spec α × σ => (z.1, p z.2)) <$> runUntil impl stop oa s =
      runUntil core stopc oa (p s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, runUntil_pure, map_pure]
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, ← hstop t s hs]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst, map_pure]
    · rw [ite_eq_right hst, ite_eq_right hst, map_bind, ← hstep t s hs hst, bind_map_left]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw =>
        ih w.1 w.2 (hI t s hs hst w hw)

end Group101Proof
