import Group101Proof.Sim.G4RelNext

/-!
# A `round3` and a `finish` keep the relation of the game G4a and the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the kind of step `round3`, with `finish`. Both
are public operations of the scheme followed by a change of the session: the check of the
three commitment hashes and the slots at `round3`, the combination through the gate at
`finish`. In G4a they run on the oracles with the answers kept beside the table, in G4 on
the oracles of G3, and the two runs keep the relation (`base4_run_rel`). The vectors found
are the same in related states, so the two games take the same branch at `round3`; where
the hashes open with vectors that are not the vectors found both raise `late`, and the
state of G4a is then bad.

* `Rel4.mark_true`, `Rel4.keep_setSess`, `Rel4.keep_self`: the relation after the flag
  `late` is left, a session is set with the flag of G2 of the first state kept, or nothing
  is done;
* `r3Rest_badA`, `round3B_badA`, `finishB_badA`: a `round3` and a `finish` of G4a keep a bad
  state bad;
* `round3_rel`, `finish_rel`: the steps;
* `implM_round3_rel`, `implM_finish_rel`: the queries of the adversary.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- The relation where the flag `late` is left as it is in both states. -/
theorem Rel4.mark_true {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) :
    Rel4 H h (ya.mark true) (yb.mark true) :=
  { inv := ⟨R.inv.listed, R.inv.keyh, R.inv.vals, R.inv.inj, R.inv.disj⟩
    tab_some := R.tab_some
    tab_none := R.tab_none
    key := R.key
    sess := R.sess
    kept := R.kept
    found := R.found
    asked := R.asked
    seen := R.seen
    bad := R.bad
    hit := R.hit
    late := by
      change (yb.late || !true) = false
      rw [R.late]
      rfl
    seedBad := R.seedBad }

/-- **The relation after a session is set alike in two related states, with the flags of G2
of two related states kept.** -/
theorem Rel4.keep_setSess {h : Party} {ya yb za zb : G3St H} (R0 : Rel4 H h ya yb)
    (R1 : Rel4 H h za zb) (sid : B32) (v : Option (SimSess S)) :
    Rel4 H h (ya.keep (za.setSess sid v)) (yb.keep (zb.setSess sid v)) :=
  { inv := ⟨R1.inv.listed, R1.inv.keyh, R1.inv.vals, R1.inv.inj, R1.inv.disj⟩
    tab_some := R1.tab_some
    tab_none := R1.tab_none
    key := R1.key
    sess := by
      change Function.update zb.g.st.sess sid v = Function.update za.g.st.sess sid v
      rw [R1.sess]
    kept := R1.kept
    found := R1.found
    asked := R1.asked
    seen := R1.seen
    bad := by
      change (yb.g.bad || zb.g.bad) = false
      rw [R0.bad, R1.bad]
      rfl
    hit := R1.hit
    late := R1.late
    seedBad := R1.seedBad }

/-- The relation after a query that is refused. -/
theorem Rel4.keep_self {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) :
    Rel4 H h (ya.keep ya) (yb.keep yb) :=
  { inv := ⟨R.inv.listed, R.inv.keyh, R.inv.vals, R.inv.inj, R.inv.disj⟩
    tab_some := R.tab_some
    tab_none := R.tab_none
    key := R.key
    sess := R.sess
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

variable (H)

/-! ## A bad state stays bad -/

/-- What follows the check of the hashes at a `round3` of G4a keeps a bad state bad. -/
theorem r3Rest_badA (y0 : G3St H) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (r1 : Round1State S) (b : Bool)
    (y : G3St H) (hy : BadA y) (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (r3Rest H y0 p sid w k msg ctx n r1 b y)) : BadA z.2 := by
  unfold r3Rest at hz
  split at hz
  · split at hz
    · rw [mem_pure_eq hz]
      exact (((hy.mark false).setSess sid _).keep y0)
    · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact ((base4a_run_badA H _ _ (hy.mark _) z1 hz1).setSess sid _).keep y0
  · rw [mem_pure_eq hz]
    exact (hy.setSess sid _).keep y0

/-- **A `round3` of G4a keeps a bad state bad.** -/
theorem round3B_badA (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (hy : BadA y) (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) : BadA z.2 := by
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hc
    rw [round3B_some H p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkept] at hz
    unfold r3Form at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact r3Rest_badA H y p sid w k msg ctx n r1 r.1 r.2 (base4a_run_badA H _ y hy r hr) z hz
  · rw [round3B_else H p sid w y hc] at hz
    rw [mem_pure_eq hz]
    exact hy.keep y

/-- **A `finish` of G4a keeps a bad state bad.** -/
theorem finishB_badA (sid : B32) (zz : Party → Slot S → Option S.Resp) (y : G3St H)
    (hy : BadA y) (z : Option S.Sig × G3St H)
    (hz : z ∈ support (finishB (base4a H) sid zz y)) : BadA z.2 := by
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid zz y k msg ctx n w zOwn hk hs] at hz
    unfold finForm at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact ((base4a_run_badA H _ y hy r hr).setSess sid _).keep y
  · rw [finishB_else H sid zz y hc] at hz
    rw [mem_pure_eq hz]
    exact hy.keep y

/-! ## The steps -/

/-- **A `round3` keeps the relation** (`Sim/Plan.md`, G4, goal E2, a `round3`). -/
theorem round3_rel (h : Party) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA (sign4a H true p (.round3 sid w) ya)
      (sign4 H p (.round3 sid w) yb) := by
  change RelLe _ _ (round3B (base4a H) true p sid w ya) (sign3 H true p (.round3 sid w) yb)
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, ya.g.st.key = some k ∧
      ya.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ ya.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
    have hfd : yb.found sid = ya.found sid := by rw [R.found]
    rw [round3B_some H p sid w ya k msg ctx n cmts fd own z0 r1 hk hs hkp,
      sign3_round3_some H true p sid w yb k msg ctx n cmts fd own z0 r1 (R.key.trans hk)
        (by rw [R.sess]; exact hs) (by rw [R.kept]; exact hkp), hfd]
    unfold r3Form
    refine RelLe.bind (base4_run_rel H h _ ya yb R) (fun b ra rb _ _ hR1 => ?_)
      (fun z hz w' hw' => r3Rest_badA H ya p sid w k msg ctx n r1 z.1 z.2 hz w' hw')
    unfold r3Rest
    dsimp only
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact RelLe.pure _ _ _ fun _ => R.keep_setSess hR1 sid _
    · simp only [↓reduceIte]
      by_cases hag : (true && !agrees (ya.found sid) (Function.update w k.h r1.w)) = true
      · rw [if_pos hag, if_pos hag]
        refine RelLe.pure _ _ _ fun hnb => absurd (Or.inl ?_) hnb
        change (_ || _ || (ra.late || !false)) = true
        simp only [Bool.not_false, Bool.or_true]
      · rw [if_neg hag, if_neg hag]
        have hagt : agrees (ya.found sid) (Function.update w k.h r1.w) = true := by
          rcases e : agrees (ya.found sid) (Function.update w k.h r1.w) with _ | _
          · rw [e] at hag
            exact absurd rfl hag
          · rfl
        rw [hagt]
        refine RelLe.bind (base4_run_rel H h _ _ _ hR1.mark_true)
          (fun zs za zb _ _ hR2 => RelLe.pure _ _ _ fun _ => R.keep_setSess hR2 sid _)
          (fun z hz w' hw' => ?_)
        rw [mem_pure_eq hw']
        exact (hz.setSess sid _).keep ya
  · have hc' : ¬∃ k msg ctx n cmts fd own z r1, yb.g.st.key = some k ∧
        yb.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
        yb.g.kept sid = some r1 := by
      rw [R.key, R.sess, R.kept]
      exact hc
    rw [round3B_else H p sid w ya hc, sign3_round3_none H true p sid w yb hc']
    exact RelLe.pure _ _ _ fun _ => R.keep_self

/-- **A `finish` keeps the relation.** -/
theorem finish_rel (h : Party) (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA (sign4a H true p (.finish sid zz) ya)
      (sign4 H p (.finish sid zz) yb) := by
  change RelLe _ _ (finishB (base4a H) sid zz ya) (sign3 H true p (.finish sid zz) yb)
  by_cases hc : ∃ k msg ctx n w zOwn, ya.g.st.key = some k ∧
      ya.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid zz ya k msg ctx n w zOwn hk hs,
      sign3_finish_some H true p sid zz yb k msg ctx n w zOwn (R.key.trans hk)
        (by rw [R.sess]; exact hs)]
    unfold finForm
    refine RelLe.bind (base4_run_rel H h _ ya yb R)
      (fun b ra rb _ _ hR1 => RelLe.pure _ _ _ fun _ => R.keep_setSess hR1 sid _)
      (fun z hz w' hw' => ?_)
    rw [mem_pure_eq hw']
    exact (hz.setSess sid _).keep ya
  · have hc' : ¬∃ k msg ctx n w zOwn, yb.g.st.key = some k ∧
        yb.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩ := by
      rw [R.key, R.sess]
      exact hc
    rw [finishB_else H sid zz ya hc, sign3_finish_none H true p sid zz yb hc']
    exact RelLe.pure _ _ _ fun _ => R.keep_self

/-- **A `round3` of the adversary keeps the relation of the game with marks and the game
G4.** -/
theorem implM_round3_rel (h : Party) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr (.round3 sid w))).run s)
      ((simRunImpl (sim4 H p) (Sum.inr (.round3 sid w))).run s') :=
  implM_inr_rel H h p _ (fun _ _ e => by cases e)
    (fun ya yb R => round3_rel H h p sid w ya yb R) s s' hR

/-- **A `finish` of the adversary keeps the relation of the game with marks and the game
G4.** -/
theorem implM_finish_rel (h : Party) (p : S.Piece) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (s : (SimTrack S × G3St H) × G4Aux S)
    (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr (.finish sid zz))).run s)
      ((simRunImpl (sim4 H p) (Sum.inr (.finish sid zz))).run s') :=
  implM_inr_rel H h p _ (fun _ _ e => by cases e)
    (fun ya yb R => finish_rel H h p sid zz ya yb R) s s' hR

end Group101Proof
