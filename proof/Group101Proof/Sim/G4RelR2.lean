import Group101Proof.Sim.G4RelR3
import Group101Proof.Sim.G4Inv

/-!
# A `round2` of the game G4a and of the game G4, up to what the two games add

`Sim/Plan.md`, section 5, game G4, goal E2, the kind of step `round2`, where the vectors of
the two other parties are not found. A `round2` draws the seeds, makes the step of G3, and
then the game G4a keeps answers beside its table where the game G4 writes them.

The step of G3 writes an answer at the input of the commitments of the masks drawn. The
table of G4 holds that input when the table of G4a holds it, and then both raise the flag of
G2, or when an answer is kept there in G4a, and then the mark of the attempt is set. It
looks the vectors of the two other parties up in the table. The table of G4 holds more than
the table of G4a, the answers kept; if one of them, at an input of another party, carries
the hash given, that hash is now on the list `seen`, and `ValClash` holds. Otherwise the
two games find the same vectors.

* `revSt`, `sign3_r2_some`, `sign3_r2_none`: the `round2` step of G3 written out;
* `round2M_some`, `round2M_none`, `sign4_r2_some`, `sign4_r2_none`: the `round2` queries of
  the game G4a with marks and of the game G4 written out;
* `findVec_rel`, `lookup_rel`: the vectors looked up in related states;
* `Rel4.write`, `Rel4.revealed`: the relation after the step of G3;
* `BadA.putP`, `BadA.keepAt`, `keepSeedsV_badA`, `sideAsk_badA`, `sideStepM_badA`: what G4a
  adds keeps a bad state bad;
* `Rel4S`, `Bad4S`: the relation and the bad state for a signing query with marks;
* `r2_tail_else`: where the vectors were not found, the two games add nothing;
* `r2_step`, `round2_rel_of_tail`: a `round2` keeps the relation, if what the two games add
  where the vectors were found keeps it. That premise is the next kind of step.

No hypothesis on the scheme or the adversary is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## The step of G3 written out -/

variable (H)

/-- **The state of G3 after a `round2` that is answered**, for the masks and the rest
drawn. -/
def revSt (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (hd : (Slot S → S.Mask) × H.Rest) : G3St H :=
  { y with
    g := y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd)
    seen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) :: y.seen
    found := Function.update y.found sid
      (lookup H y.g.st k (Function.update cmt k.h c) fun s => S.commit k.rho (hd.1 s)) }

/-- The `round2` step of G3 that is answered. -/
theorem sign3_r2_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (sign3 H true p (.round2 sid cmt) y : ProbComp (Option (Slot S → S.Rk) × G3St H)) =
      hidDraw H >>= fun hd =>
        pure (some (fun s => S.commit k.rho (hd.1 s)), revSt H y k sid cmt msg ctx n c hd) := by
  change (fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
    signG H p (.round2 sid cmt) y.g = _
  rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs, map_bind]
  refine bind_congr fun hd => ?_
  rw [map_pure]
  dsimp only
  rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
  rfl

/-- The `round2` step of G3 that is refused. -/
theorem sign3_r2_none (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (hne : ¬∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (sign3 H true p (.round2 sid cmt) y : ProbComp (Option (Slot S → S.Rk) × G3St H)) =
      pure (none, y.see none (y.g.kb y.g)) := by
  change (fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
    signG H p (.round2 sid cmt) y.g = _
  rw [signG_round2_none H p sid cmt y.g hne, map_pure]
  rfl

/-- The `round2` query of G4a with marks that is refused. -/
theorem round2M_none (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (a : G4Aux S)
    (hne : ¬∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    round2M H p sid cmt y a =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun _ =>
        pure (none, (y.see none (y.g.kb y.g), a)) := by
  unfold round2M
  refine bind_congr fun seed => ?_
  refine (congrArg (fun m : ProbComp (Option (Slot S → S.Rk) × G3St H) => m >>= fun r =>
    sideStepM H seed sid r.1 (dropWritten H r.1 r.2) >>= fun m =>
      pure (r.1, (m.2, a.reveal r.1 m.1 (cmtKept H r.1 y))))
    (sign3_r2_none H p sid cmt y hne)).trans ?_
  rw [pure_bind]
  change sideStepM H seed sid none (y.see none (y.g.kb y.g)) >>= _ = _
  rw [sideStepM_else H seed sid none _ (by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, e, -⟩
    cases e), pure_bind]
  rfl

/-- The `round2` query of G4 that is refused. -/
theorem sign4_r2_none (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (hne : ¬∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (sign4 H p (.round2 sid cmt) y : ProbComp (Option (Slot S → S.Rk) × G3St H)) =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun _ =>
        pure (none, y.see none (y.g.kb y.g)) := by
  rw [sign4_round2]
  refine bind_congr fun seed => ?_
  refine (congrArg (fun m : ProbComp (Option (Slot S → S.Rk) × G3St H) => m >>= fun r =>
    seedStep H seed sid r.1 r.2 >>= fun y' => pure (r.1, y'))
    (sign3_r2_none H p sid cmt y hne)).trans ?_
  rw [pure_bind]
  change seedStep H seed sid none _ >>= _ = _
  rw [seedStep_none, pure_bind]

/-- The `round2` query of G4a with marks that is answered. -/
theorem round2M_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (a : G4Aux S)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    round2M H p sid cmt y a =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        hidDraw H >>= fun hd =>
          sideStepM H seed sid (some fun s => S.commit k.rho (hd.1 s))
            ((revSt H y k sid cmt msg ctx n c hd).dropP
              (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))) >>= fun m =>
            pure (some fun s => S.commit k.rho (hd.1 s),
              (m.2, a.reveal (some fun s => S.commit k.rho (hd.1 s)) m.1
                (y.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)) := by
  unfold round2M
  refine bind_congr fun seed => ?_
  refine (congrArg (fun m : ProbComp (Option (Slot S → S.Rk) × G3St H) => m >>= fun r =>
    sideStepM H seed sid r.1 (dropWritten H r.1 r.2) >>= fun m =>
      pure (r.1, (m.2, a.reveal r.1 m.1 (cmtKept H r.1 y))))
    (sign3_r2_some H p sid cmt y k msg ctx n c hk hs)).trans ?_
  rw [bind_assoc]
  refine bind_congr fun hd => ?_
  rw [pure_bind]
  dsimp only
  rw [dropWritten_some H _ (revSt H y k sid cmt msg ctx n c hd) k hk]
  unfold cmtKept
  rw [hk]

/-- The `round2` query of G4 that is answered. -/
theorem sign4_r2_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (sign4 H p (.round2 sid cmt) y : ProbComp (Option (Slot S → S.Rk) × G3St H)) =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        hidDraw H >>= fun hd =>
          seedStep H seed sid (some fun s => S.commit k.rho (hd.1 s))
            (revSt H y k sid cmt msg ctx n c hd) >>= fun y' =>
            pure (some fun s => S.commit k.rho (hd.1 s), y') := by
  rw [sign4_round2]
  refine bind_congr fun seed => ?_
  refine (congrArg (fun m : ProbComp (Option (Slot S → S.Rk) × G3St H) => m >>= fun r =>
    seedStep H seed sid r.1 r.2 >>= fun y' => pure (r.1, y'))
    (sign3_r2_some H p sid cmt y k msg ctx n c hk hs)).trans ?_
  rw [bind_assoc]
  refine bind_congr fun hd => ?_
  rw [pure_bind]

/-! ## The vectors looked up -/

/-- **The vectors of another party found under a hash are the same in related states**,
unless an answer kept at an input of that party carries the hash. -/
theorem findVec_rel (h : Party) {ya yb : G3St H} (R : Rel4 H h ya yb) (tr : B64) (j : Party)
    (c : B32) (hj : j ≠ h)
    (hno : ∀ w u, ya.g.pend (H.cmtIn tr j w) = some u → H.cmtVal (H.cmtIn tr j w) u ≠ some c) :
    findVec H yb.g.st tr j c = findVec H ya.g.st tr j c := by
  have key : ∀ w u, yb.g.st.tab (H.cmtIn tr j w) = some u →
      H.cmtVal (H.cmtIn tr j w) u = some c → ya.g.st.tab (H.cmtIn tr j w) = some u := by
    intro w u hb hv
    rcases ha : ya.g.st.tab (H.cmtIn tr j w) with _ | u'
    · exact absurd hv (hno w u ((R.tab_none _ ha).symm.trans hb))
    · rw [R.tab_some _ u' ha] at hb
      exact hb
  rcases ha : findVec H ya.g.st tr j c with _ | w
  · rcases hb : findVec H yb.g.st tr j c with _ | w'
    · rfl
    · obtain ⟨u, hu, hv⟩ := findVec_some H yb.g.st tr j c w' hb
      exact absurd hv (findVec_none H ya.g.st tr j c R.inv.listed ha w' u (key w' u hu hv))
  · obtain ⟨u, hu, hv⟩ := findVec_some H ya.g.st tr j c w ha
    rcases hb : findVec H yb.g.st tr j c with _ | w'
    · exact absurd hv (findVec_none H yb.g.st tr j c R.listedB hb w u (R.tab_some _ u hu))
    · obtain ⟨u', hu', hv'⟩ := findVec_some H yb.g.st tr j c w' hb
      have e := R.inv.inj _ _ u' u c (key w' u' hu' hv') hu (foreign_cmtIn H h tr j w' hj)
        (foreign_cmtIn H h tr j w hj) hv' hv
      rw [cmtIn_inj_vec H tr j w' w e]

/-- **The vectors looked up at a `round2` are the same in related states**, unless an
answer kept at an input of another party carries the hash given. -/
theorem lookup_rel (h : Party) {ya yb : G3St H} (R : Rel4 H h ya yb) (k : SimKey S)
    (hkh : k.h = h) (cmts : Party → B32) (ownW : Slot S → S.Rk)
    (hn1 : ∀ w u, ya.g.pend (H.cmtIn k.tr (k.h + 1) w) = some u →
      H.cmtVal (H.cmtIn k.tr (k.h + 1) w) u ≠ some (cmts (k.h + 1)))
    (hn2 : ∀ w u, ya.g.pend (H.cmtIn k.tr (k.h + 2) w) = some u →
      H.cmtVal (H.cmtIn k.tr (k.h + 2) w) u ≠ some (cmts (k.h + 2))) :
    lookup H yb.g.st k cmts ownW = lookup H ya.g.st k cmts ownW := by
  unfold lookup
  rw [findVec_rel H h R k.tr (k.h + 1) _ (hkh ▸ party_ne1 k.h) hn1,
    findVec_rel H h R k.tr (k.h + 2) _ (hkh ▸ party_ne2 k.h) hn2]

/-! ## The relation after the step of G3 -/

variable {H}

/-- **The relation after the same answer is written in both tables**, at an input of the
honest party that the state of G4a does not hold, with two values noted, and the sessions,
what is kept and the vectors found set alike. -/
theorem Rel4.write {h : Party} {ya yb za zb : G3St H} (R : Rel4 H h ya yb) (t : S.ιRO)
    (u : S.roSpec.Range t) (c1 c2 : B32) (hnf : ¬foreign H h t) (ht : ya.g.st.tab t = none)
    (hp : ya.g.pend t = none)
    (ha_tab : za.g.st.tab = ya.g.st.tab.cacheQuery t u)
    (ha_asked : za.g.st.asked = t :: ya.g.st.asked) (ha_pend : za.g.pend = ya.g.pend)
    (ha_key : za.g.st.key = ya.g.st.key) (ha_seen : za.seen = c1 :: c2 :: ya.seen)
    (hb_tab : zb.g.st.tab = yb.g.st.tab.cacheQuery t u)
    (hb_asked : zb.g.st.asked = t :: yb.g.st.asked) (hb_seen : zb.seen = c1 :: c2 :: yb.seen)
    (hkey : zb.g.st.key = za.g.st.key) (hsess : zb.g.st.sess = za.g.st.sess)
    (hkept : zb.g.kept = za.g.kept) (hfound : zb.found = za.found) (hbad : zb.g.bad = false)
    (hhit : zb.hit = false) (hlate : zb.late = false) (hsb : zb.seedBad = false) :
    Rel4 H h za zb := by
  have ta_self : za.g.st.tab t = some u := by
    rw [ha_tab]
    exact QueryCache.cacheQuery_self _ _ _
  have ta_ne : ∀ t', t' ≠ t → za.g.st.tab t' = ya.g.st.tab t' := fun t' hne => by
    rw [ha_tab]
    exact QueryCache.cacheQuery_of_ne _ _ hne
  have tb_self : zb.g.st.tab t = some u := by
    rw [hb_tab]
    exact QueryCache.cacheQuery_self _ _ _
  have tb_ne : ∀ t', t' ≠ t → zb.g.st.tab t' = yb.g.st.tab t' := fun t' hne => by
    rw [hb_tab]
    exact QueryCache.cacheQuery_of_ne _ _ hne
  refine
    { inv := ⟨fun t' ht' => ?_, fun k hk => R.inv.keyh k (by rw [← ha_key]; exact hk),
        fun t' u' v ht' hf hv => ?_, fun t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2 => ?_,
        fun t' ht' => ?_⟩
      tab_some := fun t' u' ht' => ?_
      tab_none := fun t' ht' => ?_
      key := hkey
      sess := hsess
      kept := hkept
      found := hfound
      asked := fun t' => ?_
      seen := fun v => ?_
      bad := hbad
      hit := hhit
      late := hlate
      seedBad := hsb }
  · rw [ha_asked]
    rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact List.mem_cons_self
    · rw [ta_ne t' hne] at ht'
      exact List.mem_cons_of_mem _ (R.inv.listed t' ht')
  · have hne : t' ≠ t := fun e => hnf (e ▸ hf)
    rw [ta_ne t' hne] at ht'
    rw [ha_seen]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (R.inv.vals t' u' v ht' hf hv))
  · have hne1 : t1 ≠ t := fun e => hnf (e ▸ hf1)
    have hne2 : t2 ≠ t := fun e => hnf (e ▸ hf2)
    rw [ta_ne t1 hne1] at ht1
    rw [ta_ne t2 hne2] at ht2
    exact R.inv.inj t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2
  · rw [ha_pend]
    rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact hp
    · rw [ta_ne t' hne] at ht'
      exact R.inv.disj t' ht'
  · rcases eq_or_ne t' t with rfl | hne
    · rw [ta_self] at ht'
      rw [tb_self]
      exact ht'
    · rw [ta_ne t' hne] at ht'
      rw [tb_ne t' hne]
      exact R.tab_some t' u' ht'
  · have hne : t' ≠ t := fun e => by
      rw [e, ta_self] at ht'
      cases ht'
    rw [ta_ne t' hne] at ht'
    rw [tb_ne t' hne, ha_pend]
    exact R.tab_none t' ht'
  · rw [hb_asked, ha_asked, ha_pend, List.mem_cons, List.mem_cons, R.asked t']
    constructor
    · rintro (e | hm | hp)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hp
    · rintro ((e | hm) | hp)
      · exact Or.inl e
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hp)
  · rw [hb_seen, ha_seen, ha_pend]
    simp only [List.mem_cons]
    rw [R.seen v]
    constructor
    · rintro (e | e | hm | hp)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr (Or.inl e))
      · exact Or.inl (Or.inr (Or.inr hm))
      · exact Or.inr hp
    · rintro ((e | e | hm) | hp)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hp))

/-- **The relation after a `round2` step of G3 that is answered**, where the state of G4a
does not hold the input written and no answer kept at an input of another party carries
the hash given. -/
theorem Rel4.revealed {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (k : SimKey S)
    (hk : ya.g.st.key = some k) (sid : B32) (cmt : Party → B32) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (c : B32) (hd : (Slot S → S.Mask) × H.Rest)
    (hheld : ya.heldAt (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) = false)
    (hn1 : ∀ w u, ya.g.pend (H.cmtIn k.tr (k.h + 1) w) = some u →
      H.cmtVal (H.cmtIn k.tr (k.h + 1) w) u ≠ some (Function.update cmt k.h c (k.h + 1)))
    (hn2 : ∀ w u, ya.g.pend (H.cmtIn k.tr (k.h + 2) w) = some u →
      H.cmtVal (H.cmtIn k.tr (k.h + 2) w) u ≠ some (Function.update cmt k.h c (k.h + 2))) :
    Rel4 H h (revSt H ya k sid cmt msg ctx n c hd) (revSt H yb k sid cmt msg ctx n c hd) := by
  have hkh := R.inv.keyh k hk
  obtain ⟨ht, hp⟩ := G3St.not_held hheld
  refine R.write (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))
    (H.cmtAns k.tr k.h (fun s => S.commit k.rho (hd.1 s)) c hd.2)
    (Function.update cmt k.h c (k.h + 1)) (Function.update cmt k.h c (k.h + 2))
    (hkh ▸ not_foreign_cmtIn H k.h k.tr _) ht hp rfl rfl rfl rfl rfl rfl rfl rfl R.key ?_ ?_ ?_ ?_
    R.hit R.late R.seedBad
  · change Function.update yb.g.st.sess sid _ = Function.update ya.g.st.sess sid _
    rw [R.sess]
  · change Function.update yb.g.kept sid _ = Function.update ya.g.kept sid _
    rw [R.kept]
  · change Function.update yb.found sid (lookup H yb.g.st k _ _) =
      Function.update ya.found sid (lookup H ya.g.st k _ _)
    rw [R.found, lookup_rel H h R k hkh _ _ hn1 hn2]
  · change (yb.g.bad || (yb.g.bad ||
      (yb.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)) = false
    rw [R.bad, R.tab_isSome, hheld]
    rfl

/-! ## What G4a adds keeps a bad state bad -/

theorem G3St.putP_pend_ne (y : G3St H) {t t' : S.ιRO} (h : t' ≠ t) (u : S.roSpec.Range t) :
    (y.putP t u).g.pend t' = y.g.pend t' := QueryCache.cacheQuery_of_ne _ _ h

theorem G3St.putP_pend_self (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (y.putP t u).g.pend t = some u := QueryCache.cacheQuery_self _ _ _

/-- A bad state stays bad when an answer is kept at an input where none was. -/
theorem BadA.putP {y : G3St H} (hy : BadA y) (t : S.ιRO) (u : S.roSpec.Range t)
    (hp : y.g.pend t = none) : BadA (y.putP t u) := by
  rcases hy with hf | ⟨t0, u0, v, h1, h2, h3⟩
  · exact Or.inl hf
  · have hne0 : t0 ≠ t := fun e => by
      subst e
      rw [hp] at h1
      cases h1
    refine Or.inr ⟨t0, u0, v, (y.putP_pend_ne hne0 u).trans h1, h2, ?_⟩
    rcases h3 with hm | ⟨t1, u1, hne, h4, h5⟩
    · exact Or.inl hm
    · have hne1 : t1 ≠ t := fun e => by
        subst e
        rw [hp] at h4
        cases h4
      exact Or.inr ⟨t1, u1, hne, (y.putP_pend_ne hne1 u).trans h4, h5⟩

/-- A bad state stays bad when an answer is kept unless the input is held. -/
theorem BadA.keepAt {y : G3St H} (hy : BadA y) (t : S.ιRO) (u : S.roSpec.Range t) :
    BadA (y.keepAt t u) := by
  unfold G3St.keepAt
  by_cases hh : y.heldAt t = true
  · rw [ite_eq_left hh]
    exact hy
  · rw [ite_eq_right hh]
    exact hy.putP t u (G3St.not_held (Bool.eq_false_iff.mpr hh)).2

variable (H)

/-- The seeds kept keep a bad state bad. -/
theorem keepSeedsV_badA (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) (hy : BadA y) : BadA (keepSeedsV H mu ws seed y) := by
  unfold keepSeedsV
  generalize List.finRange S.slots = l
  induction l generalizing y with
  | nil => exact hy
  | cons s l ih => exact ih _ (hy.keepAt _ _)

/-- An answer asked beside the table keeps a bad state bad. -/
theorem sideAsk_badA (t : S.ιRO) (y : G3St H) (hy : BadA y) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support (sideAsk H t y)) : BadA z.2 := by
  rcases sideAsk_mem H t y z hz with e | ⟨hh, e⟩
  · rw [e]
    exact hy
  · rw [e]
    exact hy.putP t z.1 (G3St.not_held hh).2

/-- **What G4a adds at a `round2` keeps a bad state bad.** -/
theorem sideStepM_badA (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (hy : BadA y) (m : (Slot S → Bool) × G3St H)
    (hm : m ∈ support (sideStepM H seed sid o y)) : BadA m.2 := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStepM_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hm
    obtain ⟨a, ha, hm⟩ := (mem_support_bind_iff _ _ _).mp hm
    rw [mem_pure_eq hm]
    exact keepSeedsV_badA H _ ws seed a.2 (sideAsk_badA H _ y hy a ha)
  · rw [sideStepM_else H seed sid o y hc] at hm
    rw [mem_pure_eq hm]
    exact hy

/-! ## The relation and the bad state for a signing query with marks -/

/-- The relation of a state of G4a with what is beside it and a state of G4. -/
def Rel4S (h : Party) (s : G3St H × G4Aux S) (t : G3St H) : Prop := Rel4 H h s.1 t

variable {H}

/-- The bad state of a state of G4a with what is beside it. -/
def Bad4S (s : G3St H × G4Aux S) : Prop := Bad4m s.1 s.2

theorem Bad4m.of_badA {y : G3St H} (hy : BadA y) (a : G4Aux S) : Bad4m y a := by
  rcases hy with hf | hc
  · exact Or.inl hf
  · exact Or.inr (Or.inl hc)

variable (H)

/-- **Where the vectors were not found, the two games add nothing at a `round2`.** -/
theorem r2_tail_else (h : Party) (seed : Slot S → H.Seed) (sid : B32)
    (o : Option (Slot S → S.Rk)) (a1 b1 : G3St H) (aux : G4Aux S) (b : Bool)
    (R : Rel4 H h a1 b1)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ a1.g.st.key = some k ∧
      a1.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
      a1.found sid = some ws) :
    RelLe (Rel4S H h) Bad4S
      (sideStepM H seed sid o a1 >>= fun m => pure (o, (m.2, aux.reveal o m.1 b)))
      (seedStep H seed sid o b1 >>= fun y' => pure (o, y')) := by
  have hne' : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ b1.g.st.key = some k ∧
      b1.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
      b1.found sid = some ws := by
    rw [R.key, R.sess, R.found]
    exact hne
  rw [sideStepM_else H seed sid o a1 hne, seedStep_else H seed sid o b1 hne', pure_bind,
    pure_bind]
  exact RelLe.pure _ _ _ fun _ => R

/-- **What follows the draws of a `round2` that is answered keeps the relation**, if what
the two games add where the vectors were found keeps it. -/
theorem r2_step (h : Party) (sid : B32) (cmt : Party → B32) (ya yb : G3St H) (aux : G4Aux S)
    (R : Rel4 H h ya yb) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hk : ya.g.st.key = some k) (seed : Slot S → H.Seed) (hd : (Slot S → S.Mask) × H.Rest)
    (htail : ∀ (a1 b1 : G3St H), Rel4 H h a1 b1 →
      (∃ ownW k' msg' ctx' n' cmts fd own z ws,
        (some fun s => S.commit k.rho (hd.1 s)) = some ownW ∧ a1.g.st.key = some k' ∧
        a1.g.st.sess sid = some ⟨msg', ctx', n', .revealed cmts fd own z⟩ ∧
        a1.found sid = some ws) →
      RelLe (Rel4S H h) Bad4S
        (sideStepM H seed sid (some fun s => S.commit k.rho (hd.1 s)) a1 >>= fun m =>
          pure (some fun s => S.commit k.rho (hd.1 s),
            (m.2, aux.reveal (some fun s => S.commit k.rho (hd.1 s)) m.1 false)))
        (seedStep H seed sid (some fun s => S.commit k.rho (hd.1 s)) b1 >>= fun y' =>
          pure (some fun s => S.commit k.rho (hd.1 s), y'))) :
    RelLe (Rel4S H h) Bad4S
      (sideStepM H seed sid (some fun s => S.commit k.rho (hd.1 s))
          ((revSt H ya k sid cmt msg ctx n c hd).dropP
            (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))) >>= fun m =>
        pure (some fun s => S.commit k.rho (hd.1 s),
          (m.2, aux.reveal (some fun s => S.commit k.rho (hd.1 s)) m.1
            (ya.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)))
      (seedStep H seed sid (some fun s => S.commit k.rho (hd.1 s))
          (revSt H yb k sid cmt msg ctx n c hd) >>= fun y' =>
        pure (some fun s => S.commit k.rho (hd.1 s), y')) := by
  have hbadOut : BadA ((revSt H ya k sid cmt msg ctx n c hd).dropP
      (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))) →
      RelLe (Rel4S H h) Bad4S
        (sideStepM H seed sid (some fun s => S.commit k.rho (hd.1 s))
            ((revSt H ya k sid cmt msg ctx n c hd).dropP
              (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))) >>= fun m =>
          pure (some fun s => S.commit k.rho (hd.1 s),
            (m.2, aux.reveal (some fun s => S.commit k.rho (hd.1 s)) m.1
              (ya.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)))
        (seedStep H seed sid (some fun s => S.commit k.rho (hd.1 s))
            (revSt H yb k sid cmt msg ctx n c hd) >>= fun y' =>
          pure (some fun s => S.commit k.rho (hd.1 s), y')) := fun hb =>
    RelLe.of_bad _ fun z hz => by
      obtain ⟨m, hm, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact Bad4m.of_badA (sideStepM_badA H seed sid _ _ hb m hm) _
  by_cases hheld : ya.heldAt (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) = true
  · rcases ht : ya.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) with _ | u0
    · have hpd : (ya.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome = true := by
        unfold G3St.heldAt at hheld
        rw [ht] at hheld
        exact hheld
      refine RelLe.of_bad _ fun z hz => ?_
      obtain ⟨m, hm, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      refine Or.inr (Or.inr (Or.inr ⟨aux.n, Nat.lt_succ_self _, ?_⟩))
      change Function.update aux.cmtMark aux.n _ aux.n = true
      rw [Function.update_self]
      exact hpd
    · refine hbadOut (Or.inl ?_)
      change ((ya.g.bad || (ya.g.bad ||
        (ya.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)) || ya.hit ||
          ya.late) = true
      rw [ht]
      simp only [Option.isSome_some, Bool.or_true, Bool.true_or]
  · have hheld' := Bool.eq_false_iff.mpr hheld
    obtain ⟨-, hp⟩ := G3St.not_held hheld'
    by_cases hclash : ∃ j, (j = k.h + 1 ∨ j = k.h + 2) ∧ ∃ w u,
        ya.g.pend (H.cmtIn k.tr j w) = some u ∧
          H.cmtVal (H.cmtIn k.tr j w) u = some (Function.update cmt k.h c j)
    · obtain ⟨j, hj, w, u, hpd, hv⟩ := hclash
      have hjh : j ≠ k.h := by
        rcases hj with e | e
        · rw [e]
          exact party_ne1 k.h
        · rw [e]
          exact party_ne2 k.h
      have hne : H.cmtIn k.tr j w ≠ H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s) :=
        fun e => not_foreign_cmtIn H k.h k.tr _ (e ▸ foreign_cmtIn H k.h k.tr j w hjh)
      refine hbadOut (Or.inr ⟨H.cmtIn k.tr j w, u, Function.update cmt k.h c j,
        (cache_drop_apply_ne ya.g.pend hne).trans hpd, hv, Or.inl ?_⟩)
      change _ ∈ Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) ::
        ya.seen
      rcases hj with e | e
      · rw [e]
        exact List.mem_cons_self
      · rw [e]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hR1 : Rel4 H h (revSt H ya k sid cmt msg ctx n c hd)
          (revSt H yb k sid cmt msg ctx n c hd) :=
        R.revealed k hk sid cmt msg ctx n c hd hheld'
          (fun w u hpd hv => hclash ⟨k.h + 1, Or.inl rfl, w, u, hpd, hv⟩)
          (fun w u hpd hv => hclash ⟨k.h + 2, Or.inr rfl, w, u, hpd, hv⟩)
      rw [G3St.dropP_of_none (revSt H ya k sid cmt msg ctx n c hd) _ hp, hp]
      by_cases hfd : ∃ ownW k' msg' ctx' n' cmts fd own z ws,
          (some fun s => S.commit k.rho (hd.1 s)) = some ownW ∧
          (revSt H ya k sid cmt msg ctx n c hd).g.st.key = some k' ∧
          (revSt H ya k sid cmt msg ctx n c hd).g.st.sess sid =
            some ⟨msg', ctx', n', .revealed cmts fd own z⟩ ∧
          (revSt H ya k sid cmt msg ctx n c hd).found sid = some ws
      · exact htail _ _ hR1 hfd
      · exact r2_tail_else H h seed sid _ _ _ aux _ hR1 hfd

/-- **A `round2` keeps the relation, if what the two games add where the vectors were found
keeps it** (`Sim/Plan.md`, G4, goal E2, a `round2`). -/
theorem round2_rel_of_tail (h : Party) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (ya yb : G3St H) (aux : G4Aux S) (R : Rel4 H h ya yb)
    (htail : ∀ (seed : Slot S → H.Seed) (o : Option (Slot S → S.Rk)) (a1 b1 : G3St H),
      Rel4 H h a1 b1 →
      (∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ a1.g.st.key = some k ∧
        a1.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
        a1.found sid = some ws) →
      RelLe (Rel4S H h) Bad4S
        (sideStepM H seed sid o a1 >>= fun m => pure (o, (m.2, aux.reveal o m.1 false)))
        (seedStep H seed sid o b1 >>= fun y' => pure (o, y'))) :
    RelLe (Rel4S H h) Bad4S (round2M H p sid cmt ya aux)
      (sign4 H p (.round2 sid cmt) yb : ProbComp (Option (Slot S → S.Rk) × G3St H)) := by
  by_cases hc : ∃ k msg ctx n c, ya.g.st.key = some k ∧
      ya.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    rw [round2M_some H p sid cmt ya aux k msg ctx n c hk hs,
      sign4_r2_some H p sid cmt yb k msg ctx n c (R.key.trans hk) (by rw [R.sess]; exact hs)]
    exact RelLe.bind_same _ fun seed _ => RelLe.bind_same _ fun hd _ =>
      r2_step H h sid cmt ya yb aux R k msg ctx n c hk seed hd
        (fun a1 b1 hR1 hfd => htail seed _ a1 b1 hR1 hfd)
  · have hc' : ¬∃ k msg ctx n c, yb.g.st.key = some k ∧
        yb.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ := by
      rw [R.key, R.sess]
      exact hc
    rw [round2M_none H p sid cmt ya aux hc, sign4_r2_none H p sid cmt yb hc']
    exact RelLe.bind_same _ fun seed _ => RelLe.pure _ _ _ fun _ => (R.kb : Rel4 H h _ _)

end Group101Proof
