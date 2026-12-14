import Group101Proof.Sim.G4RelR2

/-!
# A `round2` where the vectors were found, in the game G4a and in the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the kind of step `round2` with the vectors of
the two other parties found. After the step of G3 the game G4 asks the message hash of the
session of its oracle and writes the seed of every slot into its table; the game G4a asks
the message hash beside its table and keeps the seed of every slot.

The message hash: where the table of G4a holds the input, or an answer is kept there, both
games read the same answer. Elsewhere both draw it; the game G4 notes the 32-byte value it
carries, and raises its flag if that value was seen, while the game G4a keeps the answer:
if the value is seen or kept, `ValClash` holds in G4a.

The seeds: the mark of a slot is set when the input of its seed is held in G4a, which is
when the table of G4 holds it. With no mark set, each seed is kept in G4a and written in G4
at an input that neither held, and the flag of the seeds stays down. An answer of the
challenge hash carries no 32-byte value, so nothing is noted.

* `cmtVal_chalIn`: an answer at an input of the challenge hash carries no 32-byte value;
* `Rel4.kb_right`, `Rel4.putP_fresh`, `Rel4.putP_write`: the relation after the game G4 has
  read its table, after the same fresh answer is kept in G4a and noted in G4, and after an
  answer is kept in G4a and written in G4;
* `seeds_rel_list`, `seeds_rel`: the seeds of the slots;
* `r2_final`, `r2_tail_found`: what the two games add where the vectors were found keeps the
  relation;
* `round2_rel`: **a `round2` keeps the relation**;
* `implM_round2_rel`: a `round2` of the adversary.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

variable (H)

/-- **An answer at an input of the challenge hash carries no 32-byte value.** -/
theorem cmtVal_chalIn (mu : H.Mu) (hi : H.High) (u : S.roSpec.Range (H.chalIn mu hi)) :
    H.cmtVal (H.chalIn mu hi) u = none := by
  rcases hv : H.cmtVal (H.chalIn mu hi) u with _ | v
  · rfl
  · exfalso
    have h1 := H.cmtVal_isSome _ u (by rw [hv]; rfl)
    rcases hx : H.cmtOf (H.chalIn mu hi) with _ | x
    · rw [hx] at h1
      cases h1
    · exact H.cmt_ne_chal _ _ _ mu hi (H.cmtIn_of_cmtOf _ x hx)

variable {H}

/-! ## The relation after the three steps of the game G4 -/

/-- The relation after the game G4 has answered from its table. -/
theorem Rel4.kb_right {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) :
    Rel4 H h ya (yb.see none (yb.g.kb yb.g)) :=
  { inv := R.inv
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

/-- **The relation after the same fresh answer is kept in G4a and noted in G4**, unless an
answer kept then carries a value that is seen or kept twice. -/
theorem Rel4.putP_fresh {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (t : S.ιRO)
    (u : S.roSpec.Range t) (ht : ya.g.st.tab t = none) (hp : ya.g.pend t = none)
    (hnc : ¬ValClash (ya.putP t u)) : Rel4 H h (ya.putP t u) (fresh3 H yb t u) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := fresh3_frame H yb t u
  obtain ⟨r1, r2⟩ := fresh3_seen H yb t u
  have hpn : ∀ t' (u' : S.roSpec.Range t'), ya.g.pend t' = some u' → t' ≠ t :=
    fun t' u' hp' e => by
      subst e
      rw [hp] at hp'
      cases hp'
  have htn : ∀ t' (u' : S.roSpec.Range t'), ya.g.st.tab t' = some u' → t' ≠ t :=
    fun t' u' ht' e => by
      subst e
      rw [ht] at ht'
      cases ht'
  refine
    { inv := ⟨R.inv.listed, R.inv.keyh, R.inv.vals, R.inv.inj, fun t' ht' => ?_⟩
      tab_some := fun t' u' ht' => ?_
      tab_none := fun t' ht' => ?_
      key := g1.trans R.key
      sess := g2.trans R.sess
      kept := g3.trans R.kept
      found := g4.trans R.found
      asked := fun t' => ?_
      seen := fun v => ?_
      bad := by
        rw [g7, R.bad]
        rfl
      hit := ?_
      late := g5.trans R.late
      seedBad := g6.trans R.seedBad }
  · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ht'
    exact (ya.putP_pend_ne (htn t' u' hu') u).trans (R.inv.disj t' ht')
  · rw [fresh3_tab_ne H yb (htn t' u' ht') u]
    exact R.tab_some t' u' ht'
  · rcases eq_or_ne t' t with rfl | hne
    · exact (fresh3_tab_self H yb t' u).trans (ya.putP_pend_self t' u).symm
    · rw [fresh3_tab_ne H yb hne u]
      exact (R.tab_none t' ht').trans (ya.putP_pend_ne hne u).symm
  · rw [g8, List.mem_cons, R.asked t']
    constructor
    · rintro (e | hm | hp')
      · refine Or.inr ?_
        rw [e, ya.putP_pend_self t u]
        rfl
      · exact Or.inl hm
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hp'
        refine Or.inr ?_
        rw [ya.putP_pend_ne (hpn t' u' hu') u]
        exact hp'
    · rintro (hm | hp')
      · exact Or.inr (Or.inl hm)
      · rcases eq_or_ne t' t with e | hne
        · exact Or.inl e
        · rw [ya.putP_pend_ne hne u] at hp'
          exact Or.inr (Or.inr hp')
  · rw [r1 v, R.seen v]
    constructor
    · rintro ((hm | ⟨t', u', hp', hv⟩) | hv)
      · exact Or.inl hm
      · exact Or.inr ⟨t', u', (ya.putP_pend_ne (hpn t' u' hp') u).trans hp', hv⟩
      · exact Or.inr ⟨t, u, ya.putP_pend_self t u, hv⟩
    · rintro (hm | ⟨t', u', hp', hv⟩)
      · exact Or.inl (Or.inl hm)
      · rcases eq_or_ne t' t with rfl | hne
        · rw [ya.putP_pend_self t' u] at hp'
          cases hp'
          exact Or.inr hv
        · exact Or.inl (Or.inr ⟨t', u', (ya.putP_pend_ne hne u).symm.trans hp', hv⟩)
  · rcases hb : (fresh3 H yb t u).hit with _ | _
    · rfl
    · exfalso
      rcases r2.mp hb with e | ⟨v, hv, hm⟩
      · rw [R.hit] at e
        cases e
      · rcases (R.seen v).mp hm with hm' | ⟨t0, u0, hp0, hv0⟩
        · exact hnc ⟨t, u, v, ya.putP_pend_self t u, hv, Or.inl hm'⟩
        · exact hnc ⟨t, u, v, ya.putP_pend_self t u, hv, Or.inr ⟨t0, u0, hpn t0 u0 hp0,
            (ya.putP_pend_ne (hpn t0 u0 hp0) u).trans hp0, hv0⟩⟩

/-- **The relation after an answer that carries no 32-byte value is kept in G4a and written
in G4**, at an input that the state of G4a does not hold. -/
theorem Rel4.putP_write {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (t : S.ιRO)
    (u : S.roSpec.Range t) (hh : ya.heldAt t = false) (hcv : H.cmtVal t u = none) :
    Rel4 H h (ya.putP t u) (yb.writeSeed t u) := by
  obtain ⟨ht, hp⟩ := G3St.not_held hh
  have hpn : ∀ t' (u' : S.roSpec.Range t'), ya.g.pend t' = some u' → t' ≠ t :=
    fun t' u' hp' e => by
      subst e
      rw [hp] at hp'
      cases hp'
  have htn : ∀ t' (u' : S.roSpec.Range t'), ya.g.st.tab t' = some u' → t' ≠ t :=
    fun t' u' ht' e => by
      subst e
      rw [ht] at ht'
      cases ht'
  have tb_self : (yb.writeSeed t u).g.st.tab t = some u := QueryCache.cacheQuery_self _ _ _
  have tb_ne : ∀ t', t' ≠ t → (yb.writeSeed t u).g.st.tab t' = yb.g.st.tab t' :=
    fun t' hne => QueryCache.cacheQuery_of_ne _ _ hne
  refine
    { inv := ⟨R.inv.listed, R.inv.keyh, R.inv.vals, R.inv.inj, fun t' ht' => ?_⟩
      tab_some := fun t' u' ht' => ?_
      tab_none := fun t' ht' => ?_
      key := R.key
      sess := R.sess
      kept := R.kept
      found := R.found
      asked := fun t' => ?_
      seen := fun v => ?_
      bad := R.bad
      hit := R.hit
      late := R.late
      seedBad := ?_ }
  · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ht'
    exact (ya.putP_pend_ne (htn t' u' hu') u).trans (R.inv.disj t' ht')
  · rw [tb_ne t' (htn t' u' ht')]
    exact R.tab_some t' u' ht'
  · rcases eq_or_ne t' t with rfl | hne
    · exact tb_self.trans (ya.putP_pend_self t' u).symm
    · rw [tb_ne t' hne]
      exact (R.tab_none t' ht').trans (ya.putP_pend_ne hne u).symm
  · change t' ∈ t :: yb.g.st.asked ↔ _
    rw [List.mem_cons, R.asked t']
    constructor
    · rintro (e | hm | hp')
      · refine Or.inr ?_
        rw [e, ya.putP_pend_self t u]
        rfl
      · exact Or.inl hm
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hp'
        refine Or.inr ?_
        rw [ya.putP_pend_ne (hpn t' u' hu') u]
        exact hp'
    · rintro (hm | hp')
      · exact Or.inr (Or.inl hm)
      · rcases eq_or_ne t' t with e | hne
        · exact Or.inl e
        · rw [ya.putP_pend_ne hne u] at hp'
          exact Or.inr (Or.inr hp')
  · change v ∈ yb.seen ↔ _
    rw [R.seen v]
    constructor
    · rintro (hm | ⟨t', u', hp', hv⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨t', u', (ya.putP_pend_ne (hpn t' u' hp') u).trans hp', hv⟩
    · rintro (hm | ⟨t', u', hp', hv⟩)
      · exact Or.inl hm
      · rcases eq_or_ne t' t with rfl | hne
        · rw [ya.putP_pend_self t' u] at hp'
          cases hp'
          rw [hcv] at hv
          cases hv
        · exact Or.inr ⟨t', u', (ya.putP_pend_ne hne u).symm.trans hp', hv⟩
  · change (yb.seedBad || (yb.g.st.tab t).isSome) = false
    rw [R.seedBad, R.tab_isSome, hh]
    rfl

variable (H)

/-! ## The seeds of the slots -/

/-- **The seeds of the slots of a list, kept in G4a and written in G4**, where no input of
a seed was held when the seed was to be kept. -/
theorem seeds_rel_list (h : Party) (mu : H.Mu) (ws : Party → Slot S → S.Rk)
    (seed : Slot S → H.Seed) (l : List (Slot S)) (hnd : l.Nodup) (ya yb : G3St H)
    (R : Rel4 H h ya yb) (hh : ∀ s ∈ l, heldSlot H mu ws seed l ya s = false) :
    Rel4 H h
      (l.foldl (fun acc s =>
        acc.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) ya)
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) yb) := by
  induction l generalizing ya yb with
  | nil => exact R
  | cons s0 l ih =>
    obtain ⟨hs0, hnd'⟩ := List.nodup_cons.mp hnd
    have h0 : ya.heldAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0))) = false := by
      have h1 := hh s0 List.mem_cons_self
      change (if s0 = s0 then _ else _) = false at h1
      rw [ite_eq_left rfl] at h1
      exact h1
    have e : ya.keepAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
        (H.seedAns mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) (seed s0)) =
        ya.putP (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
          (H.seedAns mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) (seed s0)) := by
      unfold G3St.keepAt
      rw [ite_eq_right (by rw [h0]; exact Bool.false_ne_true)]
    rw [List.foldl_cons, List.foldl_cons]
    refine ih hnd' _ _ ?_ fun s hs => ?_
    · rw [e]
      exact R.putP_write _ _ h0 (cmtVal_chalIn H _ _ _)
    · have hne : s ≠ s0 := fun e' => hs0 (e' ▸ hs)
      have h1 := hh s (List.mem_cons_of_mem _ hs)
      change (if s = s0 then _ else _) = false at h1
      rw [ite_eq_right hne] at h1
      exact h1

/-- **The seeds of the slots of an attempt, kept in G4a and written in G4**, where no mark
of a slot is set. -/
theorem seeds_rel (h : Party) (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ya yb : G3St H) (R : Rel4 H h ya yb)
    (hh : ∀ s, heldSlot H mu ws seed (List.finRange S.slots) ya s = false) :
    Rel4 H h (keepSeedsV H mu ws seed ya) (writeSeeds H mu ws seed yb) :=
  seeds_rel_list H h mu ws seed (List.finRange S.slots) (List.nodup_finRange _) ya yb R
    fun s _ => hh s

/-! ## What the two games add where the vectors were found -/

/-- The seeds kept and written, with the marks of the slots, from states that are related
unless the state of G4a is bad. -/
theorem r2_final (h : Party) (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (a2 b2 : G3St H) (aux : G4Aux S)
    (hR : ¬BadA a2 → Rel4 H h a2 b2) :
    RelLe (Rel4S H h) Bad4S
      (pure (some ownW, (keepSeedsV H mu ws seed a2,
        aux.reveal (some ownW) (heldSlot H mu ws seed (List.finRange S.slots) a2) false)))
      (pure (some ownW, writeSeeds H mu ws seed b2)) := by
  refine RelLe.pure _ _ _ fun hnb => ?_
  refine seeds_rel H h mu ws seed a2 b2
    (hR fun hb => hnb (Bad4m.of_badA (keepSeedsV_badA H mu ws seed a2 hb) _)) fun s => ?_
  rcases e : heldSlot H mu ws seed (List.finRange S.slots) a2 s with _ | _
  · rfl
  · exfalso
    refine hnb (Or.inr (Or.inr (Or.inl ⟨aux.n, Nat.lt_succ_self _, s, ?_⟩)))
    change Function.update aux.seedMark aux.n _ aux.n s = true
    rw [Function.update_self]
    exact e

/-- **What the two games add at a `round2` where the vectors were found keeps the
relation** (`Sim/Plan.md`, G4, goal E2, a `round2` with the vectors found). -/
theorem r2_tail_found (h : Party) (seed : Slot S → H.Seed) (sid : B32)
    (o : Option (Slot S → S.Rk)) (a1 b1 : G3St H) (aux : G4Aux S) (R : Rel4 H h a1 b1)
    (hfd : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ a1.g.st.key = some k ∧
      a1.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
      a1.found sid = some ws) :
    RelLe (Rel4S H h) Bad4S
      (sideStepM H seed sid o a1 >>= fun m => pure (o, (m.2, aux.reveal o m.1 false)))
      (seedStep H seed sid o b1 >>= fun y' => pure (o, y')) := by
  obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hfd
  rw [sideStepM_found H seed sid ownW a1 k msg ctx n cmts fd own z0 ws hk hs hf,
    seedStep_found H seed sid ownW b1 k msg ctx n cmts fd own z0 ws (R.key.trans hk)
      (by rw [R.sess]; exact hs) (by rw [R.found]; exact hf)]
  rcases h1 : a1.g.st.tab (H.muIn k.tr msg ctx) with _ | u
  · rcases h2 : a1.g.pend (H.muIn k.tr msg ctx) with _ | u
    · rw [sideAsk_fresh H _ a1 h1 h2, hash3_run_none H _ b1 ((R.tab_none _ h1).trans h2)]
      simp only [bind_assoc, pure_bind]
      refine RelLe.bind_same _ fun u _ => ?_
      exact r2_final H h _ ws seed ownW _ _ aux fun hnb =>
        R.putP_fresh _ u h1 h2 fun hc => hnb (Or.inr hc)
    · rw [sideAsk_pend H _ a1 u h1 h2, hash3_run_some H _ b1 u ((R.tab_none _ h1).trans h2)]
      simp only [pure_bind]
      exact r2_final H h _ ws seed ownW _ _ aux fun _ => R.kb_right
  · rw [sideAsk_tab H _ a1 u h1, hash3_run_some H _ b1 u (R.tab_some _ u h1)]
    simp only [pure_bind]
    exact r2_final H h _ ws seed ownW _ _ aux fun _ => R.kb_right

/-- **A `round2` keeps the relation** (`Sim/Plan.md`, G4, goal E2, a `round2`): the query of
G4a with marks and the query of G4, from related states, make the same draws and lead to
related states, unless the state of G4a is then bad or a mark is set. -/
theorem round2_rel (h : Party) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (ya yb : G3St H) (aux : G4Aux S) (R : Rel4 H h ya yb) :
    RelLe (Rel4S H h) Bad4S (round2M H p sid cmt ya aux)
      (sign4 H p (.round2 sid cmt) yb : ProbComp (Option (Slot S → S.Rk) × G3St H)) :=
  round2_rel_of_tail H h p sid cmt ya yb aux R fun seed o a1 b1 hR1 hfd =>
    r2_tail_found H h seed sid o a1 b1 aux hR1 hfd

/-- **A `round2` of the adversary keeps the relation of the game with marks and the game
G4.** -/
theorem implM_round2_rel (h : Party) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr (.round2 sid cmt))).run s)
      ((simRunImpl (sim4 H p) (Sum.inr (.round2 sid cmt))).run s') := by
  rw [implM_run_inr, sim4_run_inr]
  exact RelLe.map (round2_rel H h p sid cmt s.1.2 s'.2 s.2 hR.2) _ _ (fun z hz => hz)
    fun a y1 y2 _ _ hR' =>
      ⟨rfl, fun _ => ⟨congrArg (fun tr : SimTrack S => tr.after (.round2 sid cmt)) hR.1, hR'⟩⟩

end Group101Proof
