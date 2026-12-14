import Group101Proof.Sim.G4Rel

/-!
# A hash query keeps the relation of the game G4a and the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the first kind of step: a hash query. A hash
query of G4a (`hash4a`) from a state `ya` and the hash query of G4 (`hash3`) from a related
state `yb` make the same draw, and the states after them are related unless the state of
G4a is then bad: its flag is raised, or an answer kept carries a value that is seen or kept
twice (`BadA`).

Three cases, by what G4a holds at the input. The table holds it: both answer from the
table. An answer is kept at it: G4a gives that answer and moves it into its table, and G4
answers from its table, which holds it already; the 32-byte value of the answer goes on the
list `seen` of G4a now and has been on that of G4 since the `round2`. Neither holds it:
both draw the same fresh answer; the game G4 raises `hit` when the value is on its list,
which is the list of G4a with the values of the answers kept, so either G4a raises `hit`
too or an answer kept carries a value that is now seen.

* `fresh3_frame`, `fresh3_seen`: the state after a fresh answer, written out;
* `BadA`, `not_badA`: the bad state of G4a without the marks;
* `Rel4.kb`: the relation after a query answered from both tables;
* `hash_rel_pend`, `hash_rel_fresh`, `hash_rel`: the three cases and the step;
* `hash4a_badA`, `base4a_badA`: a hash query of G4a keeps a bad state bad;
* `base4_rel`: one query on the oracles of the two games;
* `Rel4M`, `Bad4M`, `implM_inl_rel`: a sampling or hash query of the adversary against the
  handler with marks and against the signer of G4.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The state after a fresh answer -/

/-- **What a fresh answer leaves and changes.** -/
theorem fresh3_frame (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (fresh3 H y t u).g.st.key = y.g.st.key ∧ (fresh3 H y t u).g.st.sess = y.g.st.sess ∧
      (fresh3 H y t u).g.kept = y.g.kept ∧ (fresh3 H y t u).found = y.found ∧
      (fresh3 H y t u).late = y.late ∧ (fresh3 H y t u).seedBad = y.seedBad ∧
      (fresh3 H y t u).g.bad = (y.g.bad || y.g.bad) ∧
      (fresh3 H y t u).g.st.asked = t :: y.g.st.asked := by
  unfold fresh3
  rcases H.cmtVal t u with _ | v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The list `seen` and the flag `hit` after a fresh answer.** -/
theorem fresh3_seen (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (∀ w, w ∈ (fresh3 H y t u).seen ↔ (w ∈ y.seen ∨ H.cmtVal t u = some w)) ∧
      ((fresh3 H y t u).hit = true ↔
        (y.hit = true ∨ ∃ v, H.cmtVal t u = some v ∧ v ∈ y.seen)) := by
  rcases hv : H.cmtVal t u with _ | v
  · rw [fresh3_none H y t u hv]
    refine ⟨fun w => ⟨fun h => Or.inl h, fun h => ?_⟩, ⟨fun h => Or.inl h, fun h => ?_⟩⟩
    · rcases h with h | h
      · exact h
      · cases h
    · rcases h with h | ⟨v, h, -⟩
      · exact h
      · cases h
  · rw [fresh3_some H y t u v hv]
    refine ⟨fun w => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl h
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ h
      · rw [Option.some.inj h]
        exact List.mem_cons_self
    · change (y.hit || decide (v ∈ y.seen)) = true at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, rfl, of_decide_eq_true h⟩
    · change (y.hit || decide (v ∈ y.seen)) = true
      rcases h with h | ⟨v', h1, h2⟩
      · rw [h]
        rfl
      · rw [Option.some.inj h1, decide_eq_true h2]
        exact Bool.or_true _

variable {H}

/-! ## The bad state without the marks -/

/-- **The bad state of G4a without the marks**: its flag is raised, or an answer kept
carries a value that is seen or kept twice. -/
def BadA (y : G3St H) : Prop := y.flag = true ∨ ValClash y

/-- A state that is not bad has its three flags down and no value kept that is seen or kept
twice. -/
theorem not_badA {y : G3St H} (h : ¬BadA y) :
    y.g.bad = false ∧ y.hit = false ∧ y.late = false ∧ ¬ValClash y := by
  have hf : y.flag = false := Bool.eq_false_iff.mpr fun e => h (Or.inl e)
  unfold G3St.flag at hf
  obtain ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hf
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
  exact ⟨h1, h2, h3, fun e => h (Or.inr e)⟩

/-- **The relation after a query that both games answer from their tables.** -/
theorem Rel4.kb {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) :
    Rel4 H h (ya.see none (ya.g.kb ya.g)) (yb.see none (yb.g.kb yb.g)) :=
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

/-! ## The three cases -/

/-- **The relation after G4a has moved an answer kept into its table.** -/
theorem hash_rel_pend (h : Party) (t : S.ιRO) (ya yb : G3St H) (R : Rel4 H h ya yb)
    (u : S.roSpec.Range t) (h1 : ya.g.st.tab t = none) (h2 : ya.g.pend t = some u)
    (hnb : ¬BadA (fresh3 H (ya.dropP t) t u)) :
    Rel4 H h (fresh3 H (ya.dropP t) t u) (yb.see none (yb.g.kb yb.g)) := by
  obtain ⟨-, hhit, -, -⟩ := not_badA hnb
  obtain ⟨f1, f2, f3, f4, -, -, -, f8⟩ := fresh3_frame H (ya.dropP t) t u
  obtain ⟨s1, s2⟩ := fresh3_seen H (ya.dropP t) t u
  have hs1 : ∀ w, w ∈ (fresh3 H (ya.dropP t) t u).seen ↔ (w ∈ ya.seen ∨ H.cmtVal t u = some w) :=
    s1
  have hnh : ∀ v, H.cmtVal t u = some v → v ∉ ya.seen := fun v hv hm => by
    have : (fresh3 H (ya.dropP t) t u).hit = true := s2.mpr (Or.inr ⟨v, hv, hm⟩)
    rw [hhit] at this
    cases this
  have htab_ne : ∀ t', t' ≠ t → (fresh3 H (ya.dropP t) t u).g.st.tab t' = ya.g.st.tab t' :=
    fun t' hne => fresh3_tab_ne H (ya.dropP t) hne u
  have htab_self : (fresh3 H (ya.dropP t) t u).g.st.tab t = some u :=
    fresh3_tab_self H (ya.dropP t) t u
  have hpend_self : (fresh3 H (ya.dropP t) t u).g.pend t = none := by
    rw [fresh3_pend]
    exact Function.update_self (β := fun t => Option (S.roSpec.Range t)) t none ya.g.pend
  have hpend_ne : ∀ t', t' ≠ t → (fresh3 H (ya.dropP t) t u).g.pend t' = ya.g.pend t' :=
    fun t' hne => by
      rw [fresh3_pend]
      exact cache_drop_apply_ne ya.g.pend hne
  have hyb : yb.g.st.tab t = some u := (R.tab_none t h1).trans h2
  refine
    { inv := ⟨fun t' ht' => ?_, fun k hk => R.inv.keyh k (f1 ▸ hk), fun t' u' v ht' hf hv => ?_,
        fun t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2 => ?_, fun t' ht' => ?_⟩
      tab_some := fun t' u' ht' => ?_
      tab_none := fun t' ht' => ?_
      key := R.key.trans f1.symm
      sess := R.sess.trans f2.symm
      kept := R.kept.trans f3.symm
      found := R.found.trans f4.symm
      asked := fun t' => ?_
      seen := fun w => ?_
      bad := by
        change (yb.g.bad || yb.g.bad) = false
        rw [R.bad]
        rfl
      hit := R.hit
      late := R.late
      seedBad := R.seedBad }
  · rw [f8]
    rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact List.mem_cons_self
    · rw [htab_ne t' hne] at ht'
      exact List.mem_cons_of_mem _ (R.inv.listed t' ht')
  · rcases eq_or_ne t' t with rfl | hne
    · rw [htab_self] at ht'
      cases ht'
      exact (hs1 v).mpr (Or.inr hv)
    · rw [htab_ne t' hne] at ht'
      exact (hs1 v).mpr (Or.inl (R.inv.vals t' u' v ht' hf hv))
  · rcases eq_or_ne t1 t with rfl | hne1
    · rcases eq_or_ne t2 t1 with e | hne2
      · exact e.symm
      · rw [htab_self] at ht1
        cases ht1
        rw [htab_ne t2 hne2] at ht2
        exact absurd (R.inv.vals t2 u2 v ht2 hf2 hv2) (hnh v hv1)
    · rw [htab_ne t1 hne1] at ht1
      rcases eq_or_ne t2 t with rfl | hne2
      · rw [htab_self] at ht2
        cases ht2
        exact absurd (R.inv.vals t1 u1 v ht1 hf1 hv1) (hnh v hv2)
      · rw [htab_ne t2 hne2] at ht2
        exact R.inv.inj t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2
  · rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact hpend_self
    · rw [htab_ne t' hne] at ht'
      rw [hpend_ne t' hne]
      exact R.inv.disj t' ht'
  · rcases eq_or_ne t' t with rfl | hne
    · rw [htab_self] at ht'
      cases ht'
      exact hyb
    · rw [htab_ne t' hne] at ht'
      exact R.tab_some t' u' ht'
  · have hne : t' ≠ t := fun e => by
      rw [e, htab_self] at ht'
      cases ht'
    rw [htab_ne t' hne] at ht'
    rw [hpend_ne t' hne]
    exact R.tab_none t' ht'
  · change t' ∈ yb.g.st.asked ↔ _
    rw [f8, R.asked t']
    constructor
    · rintro (hm | hp)
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · rcases eq_or_ne t' t with e | hne
        · exact Or.inl (by rw [e]; exact List.mem_cons_self)
        · exact Or.inr (by rw [hpend_ne t' hne]; exact hp)
    · rintro (hm | hp)
      · rcases List.mem_cons.mp hm with e | hm'
        · exact Or.inr (by rw [e, h2]; rfl)
        · exact Or.inl hm'
      · have hne : t' ≠ t := fun e => by
          rw [e, hpend_self] at hp
          cases hp
        exact Or.inr (by rw [← hpend_ne t' hne]; exact hp)
  · change w ∈ yb.seen ↔ _
    rw [R.seen w, hs1 w]
    constructor
    · rintro (hm | ⟨t', u', hp, hv⟩)
      · exact Or.inl (Or.inl hm)
      · rcases eq_or_ne t' t with rfl | hne
        · rw [h2] at hp
          cases hp
          exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨t', u', by rw [hpend_ne t' hne]; exact hp, hv⟩
    · rintro ((hm | hv) | ⟨t', u', hp, hv⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨t, u, h2, hv⟩
      · have hne : t' ≠ t := fun e => by
          subst e
          rw [hpend_self] at hp
          cases hp
        exact Or.inr ⟨t', u', by rw [← hpend_ne t' hne]; exact hp, hv⟩

/-- **The relation after the same fresh answer in both games.** -/
theorem hash_rel_fresh (h : Party) (t : S.ιRO) (ya yb : G3St H) (R : Rel4 H h ya yb)
    (u : S.roSpec.Range t) (h1 : ya.g.st.tab t = none) (h2 : ya.g.pend t = none)
    (hnb : ¬BadA (fresh3 H ya t u)) : Rel4 H h (fresh3 H ya t u) (fresh3 H yb t u) := by
  obtain ⟨-, hhit, -, hnc⟩ := not_badA hnb
  obtain ⟨f1, f2, f3, f4, -, -, -, f8⟩ := fresh3_frame H ya t u
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := fresh3_frame H yb t u
  obtain ⟨s1, s2⟩ := fresh3_seen H ya t u
  obtain ⟨r1, r2⟩ := fresh3_seen H yb t u
  have hnh : ∀ v, H.cmtVal t u = some v → v ∉ ya.seen := fun v hv hm => by
    have : (fresh3 H ya t u).hit = true := s2.mpr (Or.inr ⟨v, hv, hm⟩)
    rw [hhit] at this
    cases this
  have htab_ne : ∀ (y : G3St H) t', t' ≠ t → (fresh3 H y t u).g.st.tab t' = y.g.st.tab t' :=
    fun y t' hne => fresh3_tab_ne H y hne u
  have hpa : (fresh3 H ya t u).g.pend = ya.g.pend := fresh3_pend H ya t u
  refine
    { inv := ⟨fun t' ht' => ?_, fun k hk => R.inv.keyh k (f1 ▸ hk), fun t' u' v ht' hf hv => ?_,
        fun t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2 => ?_, fun t' ht' => ?_⟩
      tab_some := fun t' u' ht' => ?_
      tab_none := fun t' ht' => ?_
      key := (g1.trans R.key).trans f1.symm
      sess := (g2.trans R.sess).trans f2.symm
      kept := (g3.trans R.kept).trans f3.symm
      found := (g4.trans R.found).trans f4.symm
      asked := fun t' => ?_
      seen := fun w => ?_
      bad := by
        rw [g7, R.bad]
        rfl
      hit := ?_
      late := g5.trans R.late
      seedBad := g6.trans R.seedBad }
  · rw [f8]
    rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact List.mem_cons_self
    · rw [htab_ne ya t' hne] at ht'
      exact List.mem_cons_of_mem _ (R.inv.listed t' ht')
  · rcases eq_or_ne t' t with rfl | hne
    · rw [fresh3_tab_self] at ht'
      cases ht'
      exact (s1 v).mpr (Or.inr hv)
    · rw [htab_ne ya t' hne] at ht'
      exact (s1 v).mpr (Or.inl (R.inv.vals t' u' v ht' hf hv))
  · rcases eq_or_ne t1 t with rfl | hne1
    · rcases eq_or_ne t2 t1 with e | hne2
      · exact e.symm
      · rw [fresh3_tab_self] at ht1
        cases ht1
        rw [htab_ne ya t2 hne2] at ht2
        exact absurd (R.inv.vals t2 u2 v ht2 hf2 hv2) (hnh v hv1)
    · rw [htab_ne ya t1 hne1] at ht1
      rcases eq_or_ne t2 t with rfl | hne2
      · rw [fresh3_tab_self] at ht2
        cases ht2
        exact absurd (R.inv.vals t1 u1 v ht1 hf1 hv1) (hnh v hv2)
      · rw [htab_ne ya t2 hne2] at ht2
        exact R.inv.inj t1 t2 u1 u2 v ht1 ht2 hf1 hf2 hv1 hv2
  · rw [hpa]
    rcases eq_or_ne t' t with e | hne
    · rw [e]
      exact h2
    · rw [htab_ne ya t' hne] at ht'
      exact R.inv.disj t' ht'
  · rcases eq_or_ne t' t with rfl | hne
    · rw [fresh3_tab_self] at ht' ⊢
      exact ht'
    · rw [htab_ne ya t' hne] at ht'
      rw [htab_ne yb t' hne]
      exact R.tab_some t' u' ht'
  · have hne : t' ≠ t := fun e => by
      rw [e, fresh3_tab_self] at ht'
      cases ht'
    rw [htab_ne ya t' hne] at ht'
    rw [htab_ne yb t' hne, hpa]
    exact R.tab_none t' ht'
  · rw [g8, f8, hpa, List.mem_cons, List.mem_cons, R.asked t']
    constructor
    · rintro (e | hm | hp)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hp
    · rintro ((e | hm) | hp)
      · exact Or.inl e
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hp)
  · rw [r1 w, s1 w, hpa, R.seen w]
    constructor
    · rintro ((hm | hp) | hv)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hp
      · exact Or.inl (Or.inr hv)
    · rintro ((hm | hv) | hp)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hv
      · exact Or.inl (Or.inr hp)
  · rcases hb : (fresh3 H yb t u).hit with _ | _
    · rfl
    · exfalso
      rcases r2.mp hb with e | ⟨v, hv, hm⟩
      · rw [R.hit] at e
        cases e
      · rcases (R.seen v).mp hm with hm' | ⟨t0, u0, hp, hv0⟩
        · exact hnh v hv hm'
        · exact hnc ⟨t0, u0, v, by rw [hpa]; exact hp, hv0, Or.inl ((s1 v).mpr (Or.inr hv))⟩

/-- **A hash query keeps the relation** (`Sim/Plan.md`, G4, goal E2, a hash query): the hash
query of G4a and the hash query of G4, from related states, make the same draw and lead to
related states, unless the state of G4a is then bad. -/
theorem hash_rel (h : Party) (t : S.ιRO) (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA ((hash4a H t).run ya) ((hash3 H t).run yb) := by
  rcases h1 : ya.g.st.tab t with _ | u
  · rcases h2 : ya.g.pend t with _ | u
    · rw [hash4a_none H t ya h2, hash3_run_none H t ya h1,
        hash3_run_none H t yb ((R.tab_none t h1).trans h2)]
      exact RelLe.bind_same _ fun u _ => RelLe.pure _ _ _ fun hnb =>
        hash_rel_fresh H h t ya yb R u h1 h2 hnb
    · rw [hash4a_pend H t ya u h1 h2, hash3_run_some H t yb u ((R.tab_none t h1).trans h2)]
      exact RelLe.pure _ _ _ fun hnb => hash_rel_pend H h t ya yb R u h1 h2 hnb
  · rw [hash4a_tab H t ya u h1, hash3_run_some H t ya u h1,
      hash3_run_some H t yb u (R.tab_some t u h1)]
    exact RelLe.pure _ _ _ fun _ => R.kb

/-! ## A bad state stays bad -/

/-- **A hash query of G4a keeps a bad state bad.** -/
theorem hash4a_badA (t : S.ιRO) (y : G3St H) (hy : BadA y) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : BadA z.2 := by
  rcases hash4a_cases H t y z hz with hh | ⟨h1, h2, e⟩
  · have b := hash3_base3 H t y z hh
    rcases hy with hf | ⟨t0, u0, v, hp, hv, hor⟩
    · exact Or.inl (b.flagLe.bad hf)
    · refine Or.inr ⟨t0, u0, v, by rw [b.pend]; exact hp, hv, ?_⟩
      rcases hor with hm | ⟨t1, u1, hne, hp1, hv1⟩
      · exact Or.inl (b.seen.subset hm)
      · exact Or.inr ⟨t1, u1, hne, by rw [b.pend]; exact hp1, hv1⟩
  · rw [e]
    obtain ⟨-, -, -, -, f5, -, f7, -⟩ := fresh3_frame H (y.dropP t) t z.1
    obtain ⟨s1, s2⟩ := fresh3_seen H (y.dropP t) t z.1
    have hs1 : ∀ w, w ∈ (fresh3 H (y.dropP t) t z.1).seen ↔
        (w ∈ y.seen ∨ H.cmtVal t z.1 = some w) := s1
    have hs2 : (fresh3 H (y.dropP t) t z.1).hit = true ↔
        (y.hit = true ∨ ∃ v, H.cmtVal t z.1 = some v ∧ v ∈ y.seen) := s2
    have hpend_ne : ∀ t', t' ≠ t → (fresh3 H (y.dropP t) t z.1).g.pend t' = y.g.pend t' :=
      fun t' hne => by
        rw [fresh3_pend]
        exact cache_drop_apply_ne y.g.pend hne
    have hflag : ∀ {x : G3St H}, x.hit = true → x.flag = true := fun {x} hx => by
      unfold G3St.flag
      rw [hx, Bool.or_true]
      rfl
    rcases hy with hf | ⟨t0, u0, v, hp, hv, hor⟩
    · left
      unfold G3St.flag at hf ⊢
      rcases hb : y.g.bad with _ | _
      · rcases hh : y.hit with _ | _
        · rw [hb, hh] at hf
          have hl : y.late = true := hf
          have hl' : (fresh3 H (y.dropP t) t z.1).late = true := f5.trans hl
          rw [hl']
          exact Bool.or_true _
        · rw [hs2.mpr (Or.inl hh), Bool.or_true]
          rfl
      · have hb' : (fresh3 H (y.dropP t) t z.1).g.bad = true := by
          rw [f7]
          change (y.g.bad || y.g.bad) = true
          rw [hb]
          rfl
        rw [hb']
        rfl
    · rcases eq_or_ne t0 t with rfl | hne0
      · rw [h2] at hp
        cases hp
        rcases hor with hm | ⟨t1, u1, hne, hp1, hv1⟩
        · exact Or.inl (hflag (hs2.mpr (Or.inr ⟨v, hv, hm⟩)))
        · exact Or.inr ⟨t1, u1, v, by rw [hpend_ne t1 hne]; exact hp1, hv1,
            Or.inl ((hs1 v).mpr (Or.inr hv))⟩
      · refine Or.inr ⟨t0, u0, v, by rw [hpend_ne t0 hne0]; exact hp, hv, ?_⟩
        rcases hor with hm | ⟨t1, u1, hne, hp1, hv1⟩
        · exact Or.inl ((hs1 v).mpr (Or.inl hm))
        · rcases eq_or_ne t1 t with rfl | hne1
          · rw [h2] at hp1
            cases hp1
            exact Or.inl ((hs1 v).mpr (Or.inr hv1))
          · exact Or.inr ⟨t1, u1, hne, by rw [hpend_ne t1 hne1]; exact hp1, hv1⟩

/-- One query on the oracles of G4a keeps a bad state bad. -/
theorem base4a_badA (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hy : BadA y)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base4a H t).run y)) :
    BadA z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hy
  · exact hash4a_badA H t y hy z hz

/-- **One query on the oracles of the two games keeps the relation.** -/
theorem base4_rel (h : Party) (t : (unifSpec + S.roSpec).Domain) (ya yb : G3St H)
    (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA ((base4a H t).run ya) ((base3 H t).run yb) := by
  rcases t with n | t
  · change RelLe _ _ ((fun a => (a, ya)) <$> (liftM (unifSpec.query n) : ProbComp _))
      ((fun a => (a, yb)) <$> (liftM (unifSpec.query n) : ProbComp _))
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact RelLe.bind_same _ fun a _ => RelLe.pure a ya yb fun _ => R
  · exact hash_rel H h t ya yb R

/-! ## A sampling or hash query of the adversary -/

variable {H}

/-- **The relation of a state of the game G4a with marks and a state of the game G4**: one
record of the sessions, and the two states of the signers related. -/
def Rel4M (h : Party) (s : (SimTrack S × G3St H) × G4Aux S) (t : SimTrack S × G3St H) : Prop :=
  s.1.1 = t.1 ∧ Rel4 H h s.1.2 t.2

/-- **The bad state of the game G4a with marks**, of a state of its handler. -/
def Bad4M (s : (SimTrack S × G3St H) × G4Aux S) : Prop := Bad4m s.1.2 s.2

theorem Bad4M.of_badA {tr : SimTrack S} {y : G3St H} {a : G4Aux S} (hy : BadA y) :
    Bad4M ((tr, y), a) := by
  rcases hy with hf | hc
  · exact Or.inl hf
  · exact Or.inr (Or.inl hc)

theorem Bad4M.not_badA {tr : SimTrack S} {y : G3St H} {a : G4Aux S} (hn : ¬Bad4M ((tr, y), a)) :
    ¬BadA y := fun hy => hn (Bad4M.of_badA hy)

variable (H)

/-- **A sampling or hash query of the adversary keeps the relation** (`Sim/Plan.md`, G4,
goal E2, a hash query): against the handler of G4a with marks and against the signer of G4,
from related states, the same draw and related states after it, unless the state of G4a
with marks is then bad. -/
theorem implM_inl_rel (h : Party) (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inl t)).run s)
      ((simRunImpl (sim4 H p) (Sum.inl t)).run s') := by
  rw [implM_run_inl, sim4_run_inl]
  refine RelLe.map (base4_rel H h t s.1.2 s'.2 hR.2) _ _ (fun z hz => Bad4M.of_badA hz)
    fun a y1 y2 _ _ hR' => ⟨rfl, fun _ => ⟨hR.1, hR'⟩⟩

end Group101Proof
