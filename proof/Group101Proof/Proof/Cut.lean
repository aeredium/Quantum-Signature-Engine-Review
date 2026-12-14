import Group101Proof.Proof.Record

/-!
# A run that stops at a stated query, and goes on

The lemmas of this folder about hiding and binding speak of a first stage, a second stage and
what follows. A game is one run of a program against a handler, and the moment at which a stage
ends is chosen by the program: it is the moment it asks a certain query. To apply the lemmas the
run must be cut there (`Proof/Plan.md`, section 6.3, "The cut").

* `runUntil impl stop oa s` runs `oa` against the handler `impl` from the state `s` until `oa`
  asks a query at which `stop` says so, in the state of that moment. It returns the result of
  `oa`, if `oa` ended first, or the query with what `oa` would do with each answer; and the
  state.
* `resume impl` takes that up again: it answers the query and runs on.
* `runUntil_resume`: stopping and resuming is the run. So every run is a first stage that
  stops followed by the rest, whatever the handler, the program and the rule for stopping.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type} {m : Type → Type} [Monad m]
  [LawfulMonad m]

/-- Where a run stands when it stops: ended with a result, or about to ask a query, with what
the program does with each answer. -/
abbrev Stopped (spec : OracleSpec.{0, 0} ι) (α : Type) : Type :=
  α ⊕ ((t : ι) × (spec.Range t → OracleComp spec α))

/-- **A run that stops at a stated query.** The program is run against the handler until it
asks a query `t` in a state `s` with `stop t s = true`; that query is not answered. -/
def runUntil (impl : QueryImpl spec (StateT σ m)) (stop : ι → σ → Bool)
    (oa : OracleComp spec α) : σ → m (Stopped spec α × σ) :=
  OracleComp.construct (C := fun _ => σ → m (Stopped spec α × σ))
    (fun a s => pure (Sum.inl a, s))
    (fun t k rec s =>
      if stop t s then pure (Sum.inr ⟨t, k⟩, s)
      else (impl t).run s >>= fun w => rec w.1 w.2)
    oa

omit [LawfulMonad m] in
/-- A program that has ended stops with its result. -/
theorem runUntil_pure (impl : QueryImpl spec (StateT σ m)) (stop : ι → σ → Bool) (a : α)
    (s : σ) : runUntil impl stop (pure a : OracleComp spec α) s = pure (Sum.inl a, s) := rfl

omit [LawfulMonad m] in
/-- A program that asks a query stops there, or the query is answered and the run goes on. -/
theorem runUntil_query_bind (impl : QueryImpl spec (StateT σ m)) (stop : ι → σ → Bool)
    (t : ι) (k : spec.Range t → OracleComp spec α) (s : σ) :
    runUntil impl stop ((liftM (spec.query t) : OracleComp spec _) >>= k) s =
      if stop t s then pure (Sum.inr ⟨t, k⟩, s)
      else (impl t).run s >>= fun w => runUntil impl stop (k w.1) w.2 := rfl

/-- **Going on from where a run stopped.** A run that ended keeps its result; a run that stopped
at a query answers it and runs the program to its end. -/
def resume (impl : QueryImpl spec (StateT σ m)) : Stopped spec α × σ → m (α × σ)
  | (Sum.inl a, s) => pure (a, s)
  | (Sum.inr ⟨t, k⟩, s) =>
    (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s

/-- **Stopping and going on is the run.** For every handler, every rule for stopping, every
program and every state: the run that stops, followed by `resume`, is the run of the program
against the handler. -/
theorem runUntil_resume (impl : QueryImpl spec (StateT σ m)) (stop : ι → σ → Bool)
    (oa : OracleComp spec α) (s : σ) :
    runUntil impl stop oa s >>= resume impl = (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, pure_bind]
    rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind]
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs, pure_bind]
      rfl
    · rw [ite_eq_right hs, bind_assoc]
      have hrun : (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
          (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
        rfl
      rw [hrun]
      exact bind_congr fun w => ih w.1 w.2

/-- A run that never stops ends with its result: with the rule that never says stop, the run
that stops is the run, with the result marked as ended. -/
theorem runUntil_never (impl : QueryImpl spec (StateT σ m)) (oa : OracleComp spec α)
    (s : σ) :
    runUntil impl (fun _ _ => false) oa s =
      (fun z : α × σ => ((Sum.inl z.1 : Stopped spec α), z.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, simulateQ_pure]
    change (pure (Sum.inl a, s) : m (Stopped spec α × σ)) =
      (fun z : α × σ => ((Sum.inl z.1 : Stopped spec α), z.2)) <$> (pure (a, s) : m (α × σ))
    rw [map_pure]
  | query_bind t k ih =>
    have hrun : (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
        (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [runUntil_query_bind, hrun, map_bind]
    exact bind_congr fun w => ih w.1 w.2

end Group101Proof
