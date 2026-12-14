import Group101Proof.Sim.G4Late

/-!
# The bound of the third event of the comparison of G3 with G4

`Sim/Plan.md`, section 5, game G4. The comparison `g3_le_g4_add_events` leaves three events
of the game G4a with marks. The third is: with the flag down, an answer kept beside the
table carries a 32-byte value that is on the list `seen`, or that another answer kept
carries (`ValClash`). This file bounds it:

    Pr[the flag of `g4mRun` is down and `ValClash` holds] ≤ qS · (qROs + 2·qS) / 2^256

(`g4m_clash_le`), under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an
adversary bounded as the lemma asks.

How. The two counts of the game G4a are put into the event: the joint count
(`g4a_joint_count`) and the count of the answers kept (`KeptLe`, from `g4a_kept_count`).
The event with the counts does not read a seed kept, so it has the same probability in the
game with the answers drawn late (`g4a_eq_late`). There the answers kept are drawn one after
the other after the whole run (`lateFin`), from a state that keeps none. An answer drawn at
an input of the commitment hash carries a uniform 32-byte value, which is on the list
`seen`, or is carried by an answer kept before it, with probability at most the joint count
over `2^256` (`clash_put_le`, by `cmtVal_guess` and a sum over a list); an answer drawn at
another input carries no value. At most `qS` answers are kept at inputs of the commitment
hash, or the count of the answers kept fails (`lateFin_clash_le`).

The last theorem (`g3half_g4_clash_le_fourth`) puts the bound of the hop G3 at half its term
and this bound together under the fourth term of `signHashLoss`, as a statement about the
two probabilities.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The count of the answers kept that can carry a value -/

/-- **At most `n` answers are kept at inputs of the commitment hash**: a list of at most `n`
entries holds every such input. -/
def KeptLe (n : ℕ) (y : G3St H) : Prop :=
  ∃ l : List S.ιRO,
    (∀ t, (y.g.pend t).isSome = true → (H.cmtOf t).isSome = true → t ∈ l) ∧ l.length ≤ n

/-- At the end of the game G4a at most `qS` answers are kept at inputs of the commitment
hash, for an adversary that starts at most `qS` attempts. -/
theorem g4a_keptLe (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) : KeptLe H qS z.2 := by
  obtain ⟨lm, ls, h1, -, h3, h4, -⟩ := g4a_kept_count H A hA z hz
  refine ⟨lm, fun t hp hv => ?_, h4⟩
  rcases h1 t hp with h | h
  · exact h
  · obtain ⟨mu, hi, rfl⟩ := h3 t h
    rw [cmtOf_chalIn] at hv
    cases hv

variable {H}

/-! ## An answer kept more -/

/-- An answer kept at an input that is no input of the commitment hash carries no value. -/
theorem cmtVal_none_of_cmtOf {t : S.ιRO} (h : H.cmtOf t = none) (u : S.roSpec.Range t) :
    H.cmtVal t u = none := by
  rcases e : H.cmtVal t u with _ | v
  · rfl
  · have h1 := H.cmtVal_isSome t u (by rw [e]; rfl)
    rw [h] at h1
    cases h1

/-- **An answer that carries no value, kept at an input where none was kept, does not change
the event of the early values.** -/
theorem valClash_putP_iff {y : G3St H} {t : S.ιRO} (u : S.roSpec.Range t)
    (hp : y.g.pend t = none) (hv : H.cmtVal t u = none) :
    ValClash (y.putP t u) ↔ ValClash y := by
  constructor
  · rintro ⟨t1, u1, v, h1, h2, h3⟩
    have hne1 : t1 ≠ t := fun e => by
      subst e
      rw [y.putP_pend_self] at h1
      cases h1
      rw [hv] at h2
      cases h2
    refine ⟨t1, u1, v, (y.putP_pend_ne hne1 u).symm.trans h1, h2, ?_⟩
    rcases h3 with hm | ⟨t2, u2, hne, h4, h5⟩
    · exact Or.inl hm
    · have hne2 : t2 ≠ t := fun e => by
        subst e
        rw [y.putP_pend_self] at h4
        cases h4
        rw [hv] at h5
        cases h5
      exact Or.inr ⟨t2, u2, hne, (y.putP_pend_ne hne2 u).symm.trans h4, h5⟩
  · rintro ⟨t1, u1, v, h1, h2, h3⟩
    have hne1 : t1 ≠ t := fun e => by
      subst e
      rw [hp] at h1
      cases h1
    refine ⟨t1, u1, v, (y.putP_pend_ne hne1 u).trans h1, h2, ?_⟩
    rcases h3 with hm | ⟨t2, u2, hne, h4, h5⟩
    · exact Or.inl hm
    · have hne2 : t2 ≠ t := fun e => by
        subst e
        rw [hp] at h4
        cases h4
      exact Or.inr ⟨t2, u2, hne, (y.putP_pend_ne hne2 u).trans h4, h5⟩

/-- A state with the answers kept replaced by a table that has lost none of them. -/
def MoreKept (y w : G3St H) : Prop :=
  ∃ c : S.roSpec.QueryCache, w = y.setP c ∧
    ∀ t, (y.g.pend t).isSome = true → (c t).isSome = true

theorem MoreKept.refl (y : G3St H) : MoreKept y y := ⟨y.g.pend, rfl, fun _ h => h⟩

theorem MoreKept.trans {x y z : G3St H} (h1 : MoreKept x y) (h2 : MoreKept y z) :
    MoreKept x z := by
  obtain ⟨c1, rfl, m1⟩ := h1
  obtain ⟨c2, rfl, m2⟩ := h2
  exact ⟨c2, rfl, fun t ht => m2 t (m1 t ht)⟩

theorem moreKept_putP (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t)
    (hp : y.g.pend t = none) : MoreKept y (y.putP t u) := by
  refine ⟨y.g.pend.cacheQuery t u, rfl, fun t' ht' => ?_⟩
  rcases eq_or_ne t' t with rfl | hne
  · rw [hp] at ht'
    cases ht'
  · rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact ht'

theorem MoreKept.pend {y w : G3St H} (h : MoreKept y w) (t : S.ιRO)
    (ht : (y.g.pend t).isSome = true) : (w.g.pend t).isSome = true := by
  obtain ⟨c, rfl, m⟩ := h
  exact m t ht

/-- The joint count passes back to a state that keeps fewer answers. -/
theorem MoreKept.jointLe {L : ℕ} {y w : G3St H} (h : MoreKept y w) (hw : JointLe H L w) :
    JointLe H L y := by
  obtain ⟨c, rfl, m⟩ := h
  obtain ⟨l, h1, h2⟩ := hw
  exact ⟨l, fun t hp ht hv => h1 t (m t hp) ht hv, h2⟩

/-- The count of the answers kept passes back to a state that keeps fewer answers. -/
theorem MoreKept.keptLe {n : ℕ} {y w : G3St H} (h : MoreKept y w) (hw : KeptLe H n w) :
    KeptLe H n y := by
  obtain ⟨c, rfl, m⟩ := h
  obtain ⟨l, h1, h2⟩ := hw
  exact ⟨l, fun t hp hv => h1 t (m t hp) hv, h2⟩

variable (H)

/-- **The answers drawn late only add answers kept.** -/
theorem lateFin_more : ∀ (L : List S.ιRO) (y w : G3St H), w ∈ support (lateFin H L y) →
    MoreKept y w
  | [], y, w, hw => by
    rw [lateFin_nil] at hw
    rw [mem_pure_eq hw]
    exact MoreKept.refl y
  | t :: L, y, w, hw => by
    by_cases hh : y.heldAt t = true
    · rw [lateFin_cons_held H t L y hh] at hw
      exact lateFin_more L y w hw
    · have hh' : y.heldAt t = false := Bool.eq_false_iff.mpr hh
      rw [lateFin_cons_free H t L y hh'] at hw
      obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
      exact (moreKept_putP y t u (G3St.not_held hh').2).trans (lateFin_more L _ w hw)

/-! ## One answer drawn -/

/-- **One of the values of a list is met with probability at most the length of the list
times the chance of one stated value.** -/
theorem prEvent_exists_mem_le {X V : Type} (samp : ProbComp X) (q : X → V → Prop) (β : ℝ≥0∞)
    (hβ : ∀ v, Pr{let x ← samp}[q x v] ≤ β) (l : List V) :
    Pr{let x ← samp}[∃ v ∈ l, q x v] ≤ (l.length : ℝ≥0∞) * β := by
  induction l with
  | nil =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx => ?_) zero_le
    obtain ⟨v, hv, -⟩ := hx
    exact List.not_mem_nil hv
  | cons a l ih =>
    have h1 : Pr{let x ← samp}[∃ v ∈ a :: l, q x v] ≤
        Pr{let x ← samp}[q x a] + Pr{let x ← samp}[∃ v ∈ l, q x v] := by
      refine le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => ?_) (prEvent_or_le samp _ _)
      obtain ⟨v, hv, hq⟩ := hx
      rcases List.mem_cons.mp hv with e | hv'
      · exact Or.inl (e ▸ hq)
      · exact Or.inr ⟨v, hv', hq⟩
    refine h1.trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (add_comm _ _).le.trans (add_le_add ih (hβ a))

/-- **A uniform answer kept at an input where none was kept makes the event of the early
values hold with probability at most the joint count over `2^256`**, from a state in which
the event does not hold and every answer kept is at an input that the table does not
hold. -/
theorem clash_put_le {Lc : ℕ} (y : G3St H) (t : S.ιRO) (hj : JointLe H Lc y)
    (hnv : ¬ValClash y) (hd : ∀ t', (y.g.pend t').isSome = true → y.g.st.tab t' = none)
    (hp : y.g.pend t = none) :
    Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[ValClash (y.putP t u)] ≤
      (Lc : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  obtain ⟨l0, hl0, hlen⟩ := hj
  have hmem : ∀ (t2 : S.ιRO) (u2 : S.roSpec.Range t2) (v : B32), y.g.pend t2 = some u2 →
      H.cmtVal t2 u2 = some v →
      v ∈ y.seen ++ l0.filterMap (fun t' => (y.g.pend t').bind (H.cmtVal t')) :=
    fun t2 u2 v h2 hv2 => by
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨t2, ?_, ?_⟩)
      · exact hl0 t2 (by rw [h2]; rfl) (hd t2 (by rw [h2]; rfl))
          (H.cmtVal_isSome t2 u2 (by rw [hv2]; rfl))
      · rw [h2]
        exact hv2
  refine le_trans (prEvent_mono_of_support _ _
    (fun u => ∃ v ∈ y.seen ++ l0.filterMap (fun t' => (y.g.pend t').bind (H.cmtVal t')),
      H.cmtVal t u = some v) fun u _ hu => ?_) ?_
  · obtain ⟨t1, u1, v, h1, h2, h3⟩ := hu
    rcases eq_or_ne t1 t with rfl | hne1
    · rw [y.putP_pend_self] at h1
      have hu1 : u = u1 := Option.some.inj h1
      rw [← hu1] at h2
      rcases h3 with hm | ⟨t2, u2, hne, h4, h5⟩
      · exact ⟨v, List.mem_append_left _ hm, h2⟩
      · exact ⟨v, hmem t2 u2 v ((y.putP_pend_ne hne u).symm.trans h4) h5, h2⟩
    · have h1' : y.g.pend t1 = some u1 := (y.putP_pend_ne hne1 u).symm.trans h1
      rcases h3 with hm | ⟨t2, u2, hne, h4, h5⟩
      · exact absurd ⟨t1, u1, v, h1', h2, Or.inl hm⟩ hnv
      · rcases eq_or_ne t2 t with rfl | hne2
        · rw [y.putP_pend_self] at h4
          have hu2 : u = u2 := Option.some.inj h4
          rw [← hu2] at h5
          exact ⟨v, hmem t1 u1 v h1' h2, h5⟩
        · exact absurd ⟨t1, u1, v, h1', h2,
            Or.inr ⟨t2, u2, hne, (y.putP_pend_ne hne2 u).symm.trans h4, h5⟩⟩ hnv
  · refine le_trans (prEvent_exists_mem_le _ (fun u v => H.cmtVal t u = some v) _
      (fun v => cmtVal_guess H t v) _) (mul_le_mul' (Nat.cast_le.2 ?_) le_rfl)
    rw [List.length_append]
    have hf := List.length_filterMap_le (fun t' => (y.g.pend t').bind (H.cmtVal t')) l0
    omega

/-! ## The answers drawn at the end -/

/-- **The answers drawn late make the event of the early values hold, within the two
counts, with probability at most `r · Lc / 2^256`**, from a state in which the event does
not hold, the joint count is at most `Lc`, every answer kept is at an input that the table
does not hold, and at most `r` more answers can be kept at inputs of the commitment hash
before more than `n` are. -/
theorem lateFin_clash_le (Lc n : ℕ) : ∀ (L : List S.ιRO) (y : G3St H) (r : ℕ),
    JointLe H Lc y → ¬ValClash y →
    (∀ t, (y.g.pend t).isSome = true → y.g.st.tab t = none) →
    (∀ l : List S.ιRO,
      (∀ t, (y.g.pend t).isSome = true → (H.cmtOf t).isSome = true → t ∈ l) →
      n ≤ l.length + r) →
    prEvent (lateFin H L y >>= fun w =>
      (pure (ValClash w ∧ JointLe H Lc w ∧ KeptLe H n w) : ProbComp Prop)) ≤
      (r : ℝ≥0∞) * ((Lc : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)
  | [], y, r, _, hnv, _, _ => by
    rw [lateFin_nil, pure_bind]
    exact le_of_eq_of_le (prEvent_pure_false fun h => hnv h.1) zero_le
  | t :: L, y, r, hj, hnv, hd, hroom => by
    by_cases hh : y.heldAt t = true
    · rw [lateFin_cons_held H t L y hh]
      exact lateFin_clash_le Lc n L y r hj hnv hd hroom
    · have hh' : y.heldAt t = false := Bool.eq_false_iff.mpr hh
      obtain ⟨hnt, hnp⟩ := G3St.not_held hh'
      rw [lateFin_cons_free H t L y hh', bind_assoc]
      -- every answer kept after the draw is at an input that the table does not hold
      have hd1 : ∀ u : S.roSpec.Range t, ∀ t', ((y.putP t u).g.pend t').isSome = true →
          (y.putP t u).g.st.tab t' = none := fun u t' ht' => by
        rcases eq_or_ne t' t with rfl | hne
        · exact hnt
        · rw [y.putP_pend_ne hne u] at ht'
          exact hd t' ht'
      -- where the joint count fails after the draw, the event cannot hold at the end
      have hzero : ∀ u : S.roSpec.Range t, ¬JointLe H Lc (y.putP t u) →
          prEvent (lateFin H L (y.putP t u) >>= fun w =>
            (pure (ValClash w ∧ JointLe H Lc w ∧ KeptLe H n w) : ProbComp Prop)) = 0 :=
        fun u hnj => prEvent_bind_eq_zero _ _ fun w hw =>
          prEvent_pure_false fun hE => hnj ((lateFin_more H L _ w hw).jointLe hE.2.1)
      by_cases hval : (H.cmtOf t).isSome = true
      · -- the input is one of the commitment hash: the answer carries a value
        have hroom1 : ∀ (u : S.roSpec.Range t) (l : List S.ιRO),
            (∀ t', ((y.putP t u).g.pend t').isSome = true → (H.cmtOf t').isSome = true →
              t' ∈ l) → n + 1 ≤ l.length + r := fun u l hl => by
          have htl : t ∈ l := hl t (by rw [y.putP_pend_self]; rfl) hval
          have h1 := hroom (l.erase t) fun t' hp' hv' => by
            have hne : t' ≠ t := fun e => by
              rw [e, hnp] at hp'
              cases hp'
            exact (List.mem_erase_of_ne hne).mpr
              (hl t' (by rw [y.putP_pend_ne hne u]; exact hp') hv')
          rw [List.length_erase_of_mem htl] at h1
          have hpos := List.length_pos_of_mem htl
          omega
        rcases r with _ | r'
        · -- no answer more can be kept within the count
          refine prEvent_bind_le_const _ _ _ fun u _ => le_of_eq_of_le ?_ zero_le
          refine prEvent_bind_eq_zero _ _ fun w hw => prEvent_pure_false fun hE => ?_
          obtain ⟨l, hl, hlen⟩ := (lateFin_more H L _ w hw).keptLe hE.2.2
          have h1 := hroom1 u l hl
          omega
        · refine le_trans (prEvent_bind_le_add _ _ (fun u => ValClash (y.putP t u))
            ((r' : ℝ≥0∞) * ((Lc : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)) fun u _ hnv1 => ?_) ?_
          · by_cases hj1 : JointLe H Lc (y.putP t u)
            · exact lateFin_clash_le Lc n L (y.putP t u) r' hj1 hnv1 (hd1 u) fun l hl => by
                have h1 := hroom1 u l hl
                omega
            · exact le_of_eq_of_le (hzero u hj1) zero_le
          · refine le_trans (add_le_add (clash_put_le H y t hj hnv hd hnp) le_rfl) (le_of_eq ?_)
            rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      · -- the input is no input of the commitment hash: the answer carries no value
        have hco : H.cmtOf t = none := Option.not_isSome_iff_eq_none.mp hval
        refine prEvent_bind_le_const _ _ _ fun u _ => ?_
        by_cases hj1 : JointLe H Lc (y.putP t u)
        · refine lateFin_clash_le Lc n L (y.putP t u) r hj1
            (fun hv1 => hnv ((valClash_putP_iff u hnp (cmtVal_none_of_cmtOf hco u)).mp hv1))
            (hd1 u) fun l hl => hroom l fun t' hp' hv' => ?_
          have hne : t' ≠ t := fun e => by
            rw [e, hco] at hv'
            cases hv'
          exact hl t' (by rw [y.putP_pend_ne hne u]; exact hp') hv'
        · exact le_of_eq_of_le (hzero u hj1) zero_le

/-! ## The game with the answers drawn late keeps no answer before the end -/

/-- A query of the adversary in the game with the answers drawn late keeps no answer. -/
theorem implL_pend (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × List S.ιRO) (hs : s.1.2.g.pend = ∅)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × List S.ιRO))
    (hw : w ∈ support ((implL H p t).run s)) : w.2.1.2.g.pend = ∅ := by
  rcases t with t | q
  · rw [implL_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [base4a_empty H t s.1.2 hs] at ha
    exact (base3_base3 H t s.1.2 a ha).pend.trans hs
  · rw [implL_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [sign4a_empty H p q s.1.2 hs] at ha
    exact (sign3_pend H true p q s.1.2 a ha).trans hs

/-! ## The bound -/

/-- The event that is bounded: the flag is down, an answer kept carries a value that is seen
or kept twice, and the two counts hold. -/
def ClashCut (Lc n : ℕ) (r : Bool × G3St H) : Prop :=
  ¬r.2.flag = true ∧ ValClash r.2 ∧ JointLe H Lc r.2 ∧ KeptLe H n r.2

/-- The event does not change by an answer kept at an input of the challenge hash that is
not held. -/
theorem clashCut_putP (Lc n : ℕ) (b : Bool) (mu : H.Mu) (hi : H.High) (y : G3St H)
    (u : S.roSpec.Range (H.chalIn mu hi)) (hy : y.heldAt (H.chalIn mu hi) = false) :
    ClashCut H Lc n (b, y.putP (H.chalIn mu hi) u) ↔ ClashCut H Lc n (b, y) := by
  obtain ⟨-, hp⟩ := G3St.not_held hy
  have hco := cmtOf_chalIn H mu hi
  have hval : ∀ t', (H.cmtOf t').isSome = true →
      (y.putP (H.chalIn mu hi) u).g.pend t' = y.g.pend t' := fun t' hv' => by
    have hne : t' ≠ H.chalIn mu hi := fun e => by
      rw [e, hco] at hv'
      cases hv'
    exact y.putP_pend_ne hne u
  have hvc := valClash_putP_iff u hp (cmtVal_chalIn H mu hi u)
  have hjl : JointLe H Lc (y.putP (H.chalIn mu hi) u) ↔ JointLe H Lc y :=
    ⟨fun h => (moreKept_putP y _ u hp).jointLe h, fun ⟨l, h1, h2⟩ =>
      ⟨l, fun t' hp' ht' hv' => h1 t' (by rw [← hval t' hv']; exact hp') ht' hv', h2⟩⟩
  have hkl : KeptLe H n (y.putP (H.chalIn mu hi) u) ↔ KeptLe H n y :=
    ⟨fun h => (moreKept_putP y _ u hp).keptLe h, fun ⟨l, h1, h2⟩ =>
      ⟨l, fun t' hp' hv' => h1 t' (by rw [← hval t' hv']; exact hp') hv', h2⟩⟩
  unfold ClashCut
  exact ⟨fun h => ⟨h.1, hvc.mp h.2.1, hjl.mp h.2.2.1, hkl.mp h.2.2.2⟩,
    fun h => ⟨h.1, hvc.mpr h.2.1, hjl.mpr h.2.2.1, hkl.mpr h.2.2.2⟩⟩

/-- **In the game with the answers drawn late the event with the two counts has probability
at most `n · Lc / 2^256`.** No hypothesis. -/
theorem g4l_clash_le (Lc n : ℕ) (A : IdealAdversary S) :
    Pr{let z ← g4lRun H A}[ClashCut H Lc n z] ≤
      (n : ℝ≥0∞) * ((Lc : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have e : Pr{let z ← g4lRun H A}[ClashCut H Lc n z] =
      prEvent (g4lRun H A >>= fun z => pure (ClashCut H Lc n z)) := by
    rw [bind_pure_comp]
  rw [e]
  unfold g4lRun gameLate
  rw [bind_assoc]
  refine prEvent_bind_le_const _ _ _ fun rho _ => ?_
  rw [bind_assoc]
  refine prEvent_bind_le_const _ _ _ fun z hz => ?_
  have hz0 : z.2.g.pend = ∅ := by
    rw [base4a_run_empty H _ _ rfl] at hz
    exact (base3_run_base3 H _ _ z hz).pend
  rw [bind_assoc]
  refine prEvent_bind_le_const _ _ _ fun piece _ => ?_
  rw [bind_assoc]
  refine prEvent_bind_le_const _ _ _ fun y hy => ?_
  have hy0 : y.2.1.2.g.pend = ∅ :=
    OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
      (implL H piece) (fun s => s.1.2.g.pend = ∅)
      (fun t s hs w hw => implL_pend H piece t s hs w hw) _ hz0 y hy
  rw [bind_assoc]
  refine prEvent_bind_le_const _ _ _ fun v hv => ?_
  have hv0 : v.2.g.pend = ∅ := by
    rw [base4a_run_empty H _ _ hy0] at hv
    exact (base3_run_base3 H _ _ v hv).pend.trans hy0
  have hnone : ∀ t, v.2.g.pend t = none := fun t => by
    rw [hv0]
    rfl
  rw [bind_assoc]
  simp only [pure_bind]
  refine le_trans (prEvent_bind_mono_of_support _ _
    (fun w => (pure (ValClash w ∧ JointLe H Lc w ∧ KeptLe H n w) : ProbComp Prop))
    fun w _ => prEvent_pure_mono fun h => h.2) ?_
  by_cases hj : JointLe H Lc v.2
  · refine lateFin_clash_le H Lc n _ v.2 n hj ?_ (fun t ht => ?_) fun l _ => Nat.le_add_left _ _
    · rintro ⟨t, u, -, hp, -⟩
      rw [hnone t] at hp
      cases hp
    · rw [hnone t] at ht
      cases ht
  · exact le_of_eq_of_le (prEvent_bind_eq_zero _ _ fun w hw =>
      prEvent_pure_false fun hE => hj ((lateFin_more H _ _ w hw).jointLe hE.2.1)) zero_le

/-- **The bound of the third event of `g3_le_g4_add_events`** (`Sim/Plan.md`, G4). Under
`HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary that starts at
most `qS` attempts and asks the hash functions at most `qRO` times: in the game G4a with
marks, the flag is down and an answer kept beside the table carries a 32-byte value that is
on the list `seen`, or that another answer kept carries, with probability at most
`qS · (qROs + 2·qS) / 2^256`. -/
theorem g4m_clash_le (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1] ≤
      (qS : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have e : Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1] =
      Pr{let z ← g4aRun H A}[¬z.2.flag = true ∧ ValClash z.2] := by
    rw [← g4m_proj H A, prEvent_map]
  rw [e]
  refine le_trans (prEvent_mono_of_support (g4aRun H A) _
    (fun z => ClashCut H (qROs + 2 * qS) qS z) fun z hz hE =>
      ⟨hE.1, hE.2, g4a_joint_count H hK hc hb A hA z hz, g4a_keptLe H A hA z hz⟩) ?_
  rw [g4a_eq_late H A (ClashCut H (qROs + 2 * qS) qS)
    (fun b mu hi y u hy => clashCut_putP H _ _ b mu hi y u hy)]
  exact g4l_clash_le H (qROs + 2 * qS) qS A

/-! ## The two terms in `1 / 2^256` against the fourth term of the statement -/

/-- **The bound of the hop G3 at half its term and the bound of the third event of the hop
G4 are together within the fourth term of `signHashLoss`**, at `Q = slotSessions S qS` and
`qROs`, as a statement about the two probabilities: the probability that a fresh 32-byte
value repeats one already seen in the game G3 that still answers, and the probability of
the third event of `g3_le_g4_add_events`. Under `HashCostBound` and `SimBudget`, in a scheme
with a slot, for an adversary bounded as the lemma asks. -/
theorem g3half_g4_clash_le_fourth (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g3xRun H A}[z.2.hit = true] +
        Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1] ≤
      (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
        ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits :=
  le_trans (add_le_add (g3x_hit_le_half H hc hb A hA) (g4m_clash_le H hK hc hb A hA))
    (g3half_g4_terms_le_fourth H hK hc hb)

/-- **The hops G3 and G4 together, up to the two events with marks** (`Sim/Plan.md`, G3 and
G4). Under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary bounded
as the lemma asks: the game G2 is won with its flag down at most as often as the game G4 is
won with its flag down, plus the probabilities, in the game G4a with marks, that a mark of a
slot is set and that a mark of an attempt is set, plus the fourth term of `signHashLoss` at
`Q = slotSessions S qS` and `qROs`. The two probabilities of the marks are not bounded
here. -/
theorem g2_le_g4_add_marks (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        (Pr{let z ← g4mRun H A}[z.2.2.SeedMarked] + Pr{let z ← g4mRun H A}[z.2.2.CmtMarked]) +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have h1 := g2_le_g3_add_hit H A
  have h2 := g3_le_g4_add_events H A
  have h3 := g3half_g4_clash_le_fourth H hK hc hb A hA
  refine le_trans h1 (le_trans (add_le_add h2 le_rfl) ?_)
  generalize Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] = g4 at h3 ⊢
  generalize Pr{let z ← g4mRun H A}[z.2.2.SeedMarked] = sm at h3 ⊢
  generalize Pr{let z ← g4mRun H A}[z.2.2.CmtMarked] = cm at h3 ⊢
  generalize Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1] = vc at h3 ⊢
  generalize Pr{let z ← g3xRun H A}[z.2.hit = true] = ht at h3 ⊢
  have e : g4 + (sm + (cm + vc)) + ht = g4 + (sm + cm) + (ht + vc) := by ring
  rw [e]
  exact add_le_add le_rfl h3

end Group101Proof
