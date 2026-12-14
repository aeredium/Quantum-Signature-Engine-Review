import Group101Proof.Sim.ShapeWitness

/-!
# What the simulator does with an answer it wrote

These are facts of the two functions `writeAt` and `simHash` of `Sim/Simulator.lean`, for
every scheme and every shape. They settle what happens when an answer the simulator wrote is
read again, and whether the flag is raised then:

* `writeAt_muSeen`, `writeAt_cmtSeen`: writing an answer changes neither list of values seen;
* `writeAt_failed_of_none`: writing at an input the table did not hold leaves the flag as it
  was;
* `simHash_writeAt_run`: a later query at the input is answered with the written answer, and
  the state, the flag included, stays as it was;
* `drawAt`, `simHash_of_none`: a query at an input the table does not hold draws the answer;
* `simHash_fresh_failed`, `fresh_after_write_failed`: the flag after a fresh draw is computed
  from the two lists, so a value drawn after a write is not compared with what was written;
* `hashShape_written_read`: in `hashScheme` the commitment answer written for party 0 on the
  vectors `w` is what the message hash of the message `w` reads, with the flag down.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- Writing an answer does not change the list of the values of the message hash seen. -/
theorem writeAt_muSeen (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) :
    (writeAt H t u st).muSeen = st.muSeen :=
  rfl

/-- Writing an answer does not change the list of the commitment hashes seen. -/
theorem writeAt_cmtSeen (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) :
    (writeAt H t u st).cmtSeen = st.cmtSeen :=
  rfl

/-- After a write the table holds the written answer at the input. -/
theorem writeAt_tab_self (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) :
    (writeAt H t u st).tab t = some u :=
  QueryCache.cacheQuery_self _ _ _

/-- Writing at an input the table did not hold leaves the flag as it was. -/
theorem writeAt_failed_of_none (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H)
    (h : st.tab t = none) : (writeAt H t u st).failed = st.failed := by
  change (st.failed || (st.tab t).isSome) = st.failed
  rw [h]
  exact Bool.or_false _

/-- **A query at an input where an answer was written reads the written answer**, and the state
after the query is the state after the write: no list grows and the flag does not move. -/
theorem simHash_writeAt_run (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) :
    (simHash H t).run (writeAt H t u st) = pure (u, writeAt H t u st) :=
  simHash_of_some H t _ u (writeAt_tab_self H t u st)

/-- The state after a fresh draw of the answer `u` at the input `t`: the table and the list of
inputs gain the entry, the two lists gain what the answer reads as, and the flag is raised when
either reading is on its list. It is the record that `simHash` builds. -/
def drawAt (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) : SimState H :=
  { st with
    tab := st.tab.cacheQuery t u
    asked := t :: st.asked
    cmtSeen := match H.cmtVal t u with
      | some v => v :: st.cmtSeen
      | none => st.cmtSeen
    muSeen := match H.muVal t u with
      | some m => m :: st.muSeen
      | none => st.muSeen
    failed := st.failed ||
      (match H.cmtVal t u with
        | some v => decide (v ∈ st.cmtSeen)
        | none => false) ||
      (match H.muVal t u with
        | some m => decide (m ∈ st.muSeen)
        | none => false) }

/-- **A hash query at an input the table does not hold draws the answer**, and the state after
is `drawAt`. -/
theorem simHash_of_none (t : S.ιRO) (st : SimState H) (h : st.tab t = none) :
    (simHash H t).run st =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        pure (u, drawAt H t u st) := by
  change (match st.tab t with
    | some u => pure (u, st)
    | none => _) = _
  rw [h]
  rfl

/-- **The flag after a fresh draw.** When the table does not hold the input, the flag after the
query is the flag before, or a commitment hash read off the drawn answer that is on the list
of those seen, or a value of the message hash read off it that is on the list of those
seen. -/
theorem simHash_fresh_failed (t : S.ιRO) (st : SimState H) (h : st.tab t = none)
    (x : S.roSpec.Range t × SimState H) (hx : x ∈ support ((simHash H t).run st)) :
    x.2.failed = (st.failed ||
      (match H.cmtVal t x.1 with
        | some v => decide (v ∈ st.cmtSeen)
        | none => false) ||
      (match H.muVal t x.1 with
        | some m => decide (m ∈ st.muSeen)
        | none => false)) := by
  rw [simHash_of_none H t st h] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨u, _, rfl⟩ := hx
  rfl

/-- **A value drawn after a write is not compared with what was written.** After an answer was
written at a fresh input `t₀`, the flag after a fresh draw at another input is computed from
the flag and the two lists as they were before the write. Whatever value of the message hash
the written answer reads as, a later draw that reads as the same value does not raise the
flag. -/
theorem fresh_after_write_failed (t₀ t : S.ιRO) (u₀ : S.roSpec.Range t₀) (st : SimState H)
    (h₀ : st.tab t₀ = none) (h : st.tab t = none) (hne : t ≠ t₀)
    (x : S.roSpec.Range t × SimState H)
    (hx : x ∈ support ((simHash H t).run (writeAt H t₀ u₀ st))) :
    x.2.failed = (st.failed ||
      (match H.cmtVal t x.1 with
        | some v => decide (v ∈ st.cmtSeen)
        | none => false) ||
      (match H.muVal t x.1 with
        | some m => decide (m ∈ st.muSeen)
        | none => false)) := by
  have ht : (writeAt H t₀ u₀ st).tab t = none := by
    change (st.tab.cacheQuery t₀ u₀) t = none
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h
  rw [simHash_fresh_failed H t _ ht x hx, writeAt_failed_of_none H t₀ u₀ st h₀]
  rfl

/-- **In `hashScheme` a written commitment answer is read as a message hash, with the flag
down.** The simulator writes the answer made of the 32 bytes `v` and the rest `r` at the input
of the commitment hash of party 0 on the vectors `w`. A query of the message hash of the
message `w` then reads `(v, r)`; the state is the state after the write, whose flag is the flag
before the write when the input was fresh, and whose list of values of the message hash is the
list before the write. -/
theorem hashShape_written_read (tr : B64) (w : Fin 1 → WideRk) (v r : B32)
    (st : SimState hashShape) (h : st.tab (hashShape.cmtIn tr 0 w) = none) :
    (simHash hashShape (hashShape.muIn tr w ())).run
        (writeAt hashShape (hashShape.cmtIn tr 0 w) (hashShape.cmtAns tr 0 w v r) st) =
      pure ((v, r),
        writeAt hashShape (hashShape.cmtIn tr 0 w) (hashShape.cmtAns tr 0 w v r) st) ∧
    (writeAt hashShape (hashShape.cmtIn tr 0 w) (hashShape.cmtAns tr 0 w v r) st).failed =
      st.failed ∧
    (writeAt hashShape (hashShape.cmtIn tr 0 w) (hashShape.cmtAns tr 0 w v r) st).muSeen =
      st.muSeen :=
  ⟨simHash_writeAt_run hashShape (hashShape.cmtIn tr 0 w) (hashShape.cmtAns tr 0 w v r) st,
    writeAt_failed_of_none hashShape _ _ st h, rfl⟩

end Group101Proof
