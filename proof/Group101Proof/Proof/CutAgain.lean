import Group101Proof.Proof.Frame

/-!
# A run cut more than once, and a draw moved past a run that does not read it

`Proof/Plan.md`, section 7.4, part c, and section 8. The game of the guessed ceremony is cut
at its start query, at its round 2 query, at its round 3 query and at its round 4 query. Two
things are needed beside the frames of `Proof/Frame.lean`.

* `runUntil_then`: a run that stops by one rule is the run that stops by an earlier rule,
  taken up again and run on until the first rule says stop. So a run can be cut at several
  moments, one after the other.
* `prEvent_defer_draw`: where a run that stops commutes with a map `f x` on states for every
  value `x` (a frame), drawing `x` before the run and putting it into the state, or running
  from the state as it is and drawing `x` afterwards, give every event the same probability.
  This moves the draw of a hidden value to the query that reveals it.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type} {m : Type → Type} [Monad m]
  [LawfulMonad m]

/-- Taking a stopped run up again and running on until another rule says stop. A run that
ended stays ended. -/
def runOn (impl : QueryImpl spec (StateT σ m)) (stop : ι → σ → Bool) :
    Stopped spec α × σ → m (Stopped spec α × σ)
  | (Sum.inl a, s) => pure (Sum.inl a, s)
  | (Sum.inr ⟨t, k⟩, s) =>
    runUntil impl stop ((liftM (spec.query t) : OracleComp spec _) >>= k) s

/-- **A run cut at an earlier moment and taken up again.** If the rule `stop'` says stop
wherever the rule `stop` does, the run that stops by `stop` is the run that stops by `stop'`,
taken up again and run until `stop` says stop. -/
theorem runUntil_then (impl : QueryImpl spec (StateT σ m)) (stop stop' : ι → σ → Bool)
    (hle : ∀ t s, stop t s = true → stop' t s = true)
    (oa : OracleComp spec α) (s : σ) :
    runUntil impl stop oa s = runUntil impl stop' oa s >>= runOn impl stop := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, runUntil_pure, pure_bind]
    rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind impl stop', runUntil_query_bind impl stop]
    by_cases hs' : stop' t s = true
    · rw [ite_eq_left hs', pure_bind]
      change _ = runUntil impl stop ((liftM (spec.query t) : OracleComp spec _) >>= k) s
      rw [runUntil_query_bind]
    · have hs : ¬ stop t s = true := fun h => hs' (hle t s h)
      rw [ite_eq_right hs', ite_eq_right hs, bind_assoc]
      exact bind_congr fun w => ih w.1 w.2

end Generic

open Statement

variable (S : Scheme)

/-- The run of a program that ends by applying a function is the run, with the function
applied to the outcome. -/
theorem worldRun_map {α β : Type} (g : α → β) (oa : OracleComp (World S) α)
    (c : (S.roSpec + cerSpec S).QueryCache) :
    worldRun S (g <$> oa) c =
      (fun z : α × (S.roSpec + cerSpec S).QueryCache => (g z.1, z.2)) <$> worldRun S oa c := by
  rw [map_eq_bind_pure_comp, worldRun_bind, map_eq_bind_pure_comp]
  rfl

/-- **A draw moved past a run that does not read it.** `f x` puts the value `x` into a state.
If the run of `oa` that stops commutes with `f x` from the state `s` for every `x`, then for
every event: drawing `x`, running from `f x s` with the table and going on with `G`, is
running from `s`, drawing `x` afterwards, putting it into the state the run ended in, and
going on with `G`. -/
theorem prEvent_defer_draw {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α X : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp (World S)))) (stop : ι → σ → Bool)
    (f : X → σ → σ) (oa : OracleComp spec α) (s : σ)
    (hframe : ∀ x, runUntil impl stop oa (f x s) =
      (fun z : Stopped spec α × σ => (z.1, f x z.2)) <$> runUntil impl stop oa s)
    (samp : ProbComp X) (c : (S.roSpec + cerSpec S).QueryCache)
    (G : X → (Stopped spec α × σ) × (S.roSpec + cerSpec S).QueryCache → ProbComp Prop) :
    prEvent (samp >>= fun x => worldRun S (runUntil impl stop oa (f x s)) c >>= G x) =
      prEvent (worldRun S (runUntil impl stop oa s) c >>= fun z =>
        samp >>= fun x => G x ((z.1.1, f x z.1.2), z.2)) := by
  simp only [hframe, worldRun_map, bind_map_left]
  exact prEvent_bind_bind_swap _ _ _

end Group101Proof
