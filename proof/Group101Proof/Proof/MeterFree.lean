import Group101Proof.Proof.Meter

/-!
# A meter that is never reached changes nothing

`Proof/Plan.md`, section 7.4, part f. The reduction passes its queries to the hash functions of
the scheme through a meter (`Proof/Meter.lean`). The game it plays is compared with a game
without a meter, so the comparison needs: a program whose marked queries stay below the ceiling
on every path is the same program under the meter.

* `meter_run_of_bound`: the run under the meter of a program that asks at most `m` marked
  queries, from a count `n` with `n + m` within the ceiling, is the program itself, with a
  count beside its result.
* `meter_run'_of_bound`: the result alone is the program.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- **Below the ceiling the meter only counts.** A program that asks at most `m` marked queries
on every path, run under the meter from a count `n` with `n + m ≤ B`, returns what the program
returns: forgetting the count gives the program. -/
theorem meter_run_of_bound (p : ι → Bool) (B : ℕ)
    (alt : (t : ι) → OracleComp spec (spec.Range t)) {α : Type} (oa : OracleComp spec α)
    {m : ℕ} (h : IsQueryBoundP oa (fun t => p t = true) m) (n : ℕ) (hn : n + m ≤ B) :
    Prod.fst <$> (simulateQ (meter p B alt) oa).run n = oa := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure a =>
    rw [simulateQ_pure]
    rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hpos, hrest⟩ := h
    rw [meter_run_query_bind, map_bind]
    change (if p t = true then
        if n < B then (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n + 1)
        else alt t >>= fun u => pure (u, n)
      else (liftM (spec.query t) : OracleComp spec _) >>= fun u => pure (u, n)) >>= _ = _
    by_cases hp : p t = true
    · have hm : 0 < m := hpos.resolve_left fun hn' => hn' hp
      have hlt : n < B := by omega
      rw [ite_eq_left hp, ite_eq_left hlt, bind_assoc]
      refine bind_congr fun u => ?_
      rw [pure_bind]
      have hu := hrest u
      rw [ite_eq_left hp] at hu
      exact ih u hu (n + 1) (by omega)
    · rw [ite_eq_right hp, bind_assoc]
      refine bind_congr fun u => ?_
      rw [pure_bind]
      have hu := hrest u
      rw [ite_eq_right hp] at hu
      exact ih u hu n hn

/-- **A meter that is never reached changes nothing.** A program that asks at most `B` marked
queries on every path, run under the meter with the ceiling `B` from the count 0, is the
program. -/
theorem meter_run'_of_bound (p : ι → Bool) (B : ℕ)
    (alt : (t : ι) → OracleComp spec (spec.Range t)) {α : Type} (oa : OracleComp spec α)
    (h : IsQueryBoundP oa (fun t => p t = true) B) :
    (simulateQ (meter p B alt) oa).run' 0 = oa := by
  rw [StateT.run'_eq]
  exact meter_run_of_bound p B alt oa h 0 (by omega)

end Group101Proof
