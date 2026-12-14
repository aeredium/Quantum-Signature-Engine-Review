import Group101Proof.Sim.G4RelOps

/-!
# A `start` keeps the relation of the game G4a and the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the third kind of step: a `start`. In both games
it is the `start` of G3: 32 uniform bytes are drawn as the first message, noted on the list
`seen`, and the session waits. The game G4 raises `hit` when the bytes are on its list,
which is the list of G4a with the values of the answers kept; so either G4a raises `hit`
too, or an answer kept carries a value that is now seen.

* `G3St.see_sub`: a value noted loses nothing of the list `seen`;
* `Rel4.setSess_kb`: the relation after a session is set alike in both states;
* `Rel4.opened`: the relation after the same first message in both games;
* `start_rel`: the step;
* `sign3_open_badA`: a `start` or a `next` keeps a bad state bad;
* `implM_start_rel`: the query of the adversary.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- A value noted loses nothing of the list `seen`. -/
theorem G3St.see_sub (y : G3St H) (o : Option B32) (g' : G2St H) (v : B32) (hv : v ∈ y.seen) :
    v ∈ (y.see o g').seen := by
  rcases o with _ | c
  · exact hv
  · exact List.mem_cons_of_mem _ hv

/-- **The relation after a session is set alike in both states**, with nothing noted. -/
theorem Rel4.setSess_kb {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (sid : B32)
    (v : Option (SimSess S)) :
    Rel4 H h (ya.see none (ya.g.kb (ya.g.setSess sid v)))
      (yb.see none (yb.g.kb (yb.g.setSess sid v))) :=
  { inv := ⟨R.inv.listed, R.inv.keyh, R.inv.vals, R.inv.inj, R.inv.disj⟩
    tab_some := R.tab_some
    tab_none := R.tab_none
    key := R.key
    sess := by
      change Function.update yb.g.st.sess sid v = Function.update ya.g.st.sess sid v
      rw [R.sess]
    kept := R.kept
    found := R.found
    asked := R.asked
    seen := R.seen
    bad := by
      change (yb.g.bad || yb.g.bad) = false
      rw [R.bad]
      rfl
    hit := R.hit
    late := R.late
    seedBad := R.seedBad }

/-- **The relation after the same first message in both games**, unless the state of G4a is
then bad. -/
theorem Rel4.opened {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (c : B32) (sid : B32)
    (v : Option (SimSess S))
    (hnb : ¬BadA (ya.see (some c) (ya.g.kb (ya.g.setSess sid v)))) :
    Rel4 H h (ya.see (some c) (ya.g.kb (ya.g.setSess sid v)))
      (yb.see (some c) (yb.g.kb (yb.g.setSess sid v))) := by
  obtain ⟨-, hhit, -, hnc⟩ := not_badA hnb
  have hca : c ∉ ya.seen := fun hm => by
    change (ya.hit || decide (c ∈ ya.seen)) = false at hhit
    rw [decide_eq_true hm, Bool.or_true] at hhit
    cases hhit
  refine
    { inv := ⟨R.inv.listed, R.inv.keyh,
        fun t u w ht hf hv => List.mem_cons_of_mem _ (R.inv.vals t u w ht hf hv), R.inv.inj,
        R.inv.disj⟩
      tab_some := R.tab_some
      tab_none := R.tab_none
      key := R.key
      sess := ?_
      kept := R.kept
      found := R.found
      asked := R.asked
      seen := fun w => ?_
      bad := ?_
      hit := ?_
      late := R.late
      seedBad := R.seedBad }
  · change Function.update yb.g.st.sess sid v = Function.update ya.g.st.sess sid v
    rw [R.sess]
  · change w ∈ c :: yb.seen ↔ (w ∈ c :: ya.seen ∨
      ∃ (t : S.ιRO) (u : S.roSpec.Range t), ya.g.pend t = some u ∧ H.cmtVal t u = some w)
    rw [List.mem_cons, List.mem_cons, R.seen w]
    constructor
    · rintro (e | hm | hp)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hp
    · rintro ((e | hm) | hp)
      · exact Or.inl e
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hp)
  · change (yb.g.bad || yb.g.bad) = false
    rw [R.bad]
    rfl
  · change (yb.hit || decide (c ∈ yb.seen)) = false
    rw [R.hit, Bool.false_or]
    refine decide_eq_false fun hm => ?_
    rcases (R.seen c).mp hm with hm' | ⟨t0, u0, hp, hv⟩
    · exact hca hm'
    · exact hnc ⟨t0, u0, c, hp, hv, Or.inl List.mem_cons_self⟩

variable (H)

/-- **A `start` keeps the relation** (`Sim/Plan.md`, G4, goal E2, a `start`). -/
theorem start_rel (h : Party) (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA (sign4a H true p (.start sid msg ctx) ya)
      (sign4 H p (.start sid msg ctx) yb) := by
  change RelLe _ _
    ((fun r : Option B32 × G2St H => (r.1, ya.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) ya.g)
    ((fun r : Option B32 × G2St H => (r.1, yb.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) yb.g)
  by_cases hc : ∃ k, ya.g.st.key = some k ∧ ya.g.st.sess sid = none
  · obtain ⟨k, hk, hs⟩ := hc
    rw [signG_start_some H p sid msg ctx ya.g k hk hs,
      signG_start_some H p sid msg ctx yb.g k (R.key.trans hk) (by rw [R.sess]; exact hs),
      map_bind, map_bind]
    refine RelLe.bind_same _ fun c _ => ?_
    rw [map_pure, map_pure]
    exact RelLe.pure _ _ _ fun hnb => R.opened c sid _ hnb
  · have hc' : ¬∃ k, yb.g.st.key = some k ∧ yb.g.st.sess sid = none := by
      rw [R.key, R.sess]
      exact hc
    rw [signG_start_none H p sid msg ctx ya.g hc, signG_start_none H p sid msg ctx yb.g hc',
      map_pure, map_pure]
    exact RelLe.pure _ _ _ fun _ => R.kb

/-- **A `start` or a `next` of G4a keeps a bad state bad.** -/
theorem sign3_open_badA (p : S.Piece) (q : SignQuery S) (hq : q.startsAttempt = true)
    (y : G3St H) (hy : BadA y) (z : (signSpec S).Range q × G3St H)
    (hz : z ∈ support (sign3 H true p q y)) : BadA z.2 := by
  rcases hy with hf | hc
  · exact Or.inl ((sign3_flagLe H true p q y z hz).bad hf)
  · refine Or.inr (hc.mono (sign3_open_kept H true p q hq y z hz).1 ?_)
    cases q with
    | start sid msg ctx =>
      obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
        (fun r => y.see r.1 r.2) z hz
      exact fun v hv => y.see_sub _ _ v hv
    | next sid =>
      obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
        (fun r => y.see r.1 r.2) z hz
      exact fun v hv => y.see_sub _ _ v hv
    | round2 sid cmt => cases hq
    | round3 sid w => cases hq
    | finish sid zz => cases hq

/-- **A `start` of the adversary keeps the relation of the game with marks and the game
G4.** -/
theorem implM_start_rel (h : Party) (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr (.start sid msg ctx))).run s)
      ((simRunImpl (sim4 H p) (Sum.inr (.start sid msg ctx))).run s') :=
  implM_inr_rel H h p _ (fun _ _ e => by cases e)
    (fun ya yb R => start_rel H h p sid msg ctx ya yb R) s s' hR

end Group101Proof
