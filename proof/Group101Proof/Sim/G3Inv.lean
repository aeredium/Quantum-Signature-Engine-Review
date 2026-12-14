import Group101Proof.Sim.G3Terms

/-!
# The invariant of the game G3 while no value repeats

`Sim/Plan.md`, section 5, game G3 (the paper's Game 4). In the game `g3xRun` the flag `late`
is raised when the three hashes open at a `round3` with vectors that are not the vectors
found at `round2`. This file proves that this happens only in a run in which the flag of G2
or the flag `hit` is raised: while both are down,

* every 32-byte value read off an answer of the table at an input of the commitment hash of
  another party is on the list `seen`, and two such inputs have two values;
* for a session that has revealed: the two hashes given are on the list `seen`; where the
  vectors were found, the table holds at their inputs answers that read as those hashes;
  where one was not found, the table holds no answer that reads as the hash of that party
  at any input of that party;
* the flag `late` is down.

`Core3` is that property and `Inv3` says it of a state with the two flags down.
`Core3.frame` says what keeps it; `hash3_inv`, `base3_run_inv`, `sign3_inv`, `sim3_inv`,
`sim3_run_inv` that every step of `g3xRun` keeps it; `g3x_inv` that the last state of the
game has it; `g3x_late` is the consequence: a last state with `late` raised has the flag of
G2 or `hit` raised.

No hypothesis is used. The laws `cmtOf_cmtIn`, `cmtIn_of_cmtOf`, `cmtVal_cmtIn` and
`hashCommit_eq` of `HashShape` are used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- A party other than `h` is one of the two after it. -/
theorem party_cases : ∀ h j : Party, j ≠ h → j = h + 1 ∨ j = h + 2 := by decide

theorem party_ne1 : ∀ h : Party, h + 1 ≠ h := by decide

theorem party_ne2 : ∀ h : Party, h + 2 ≠ h := by decide

theorem party_ne12 : ∀ h : Party, h + 1 ≠ h + 2 := by decide

variable {S : Scheme} (H : HashShape S)

/-- **An input of the commitment hash of a party other than `h`.** -/
def foreign (h : Party) (t : S.ιRO) : Prop := ∃ x, H.cmtOf t = some x ∧ x.2.1 ≠ h

theorem foreign_cmtIn (h : Party) (tr : B64) (j : Party) (w : Slot S → S.Rk) (hj : j ≠ h) :
    foreign H h (H.cmtIn tr j w) := ⟨(tr, j, w), H.cmtOf_cmtIn tr j w, hj⟩

theorem not_foreign_cmtIn (h : Party) (tr : B64) (w : Slot S → S.Rk) :
    ¬foreign H h (H.cmtIn tr h w) := by
  rintro ⟨x, hx, hne⟩
  rw [H.cmtOf_cmtIn] at hx
  cases hx
  exact hne rfl

/-- Two inputs of the commitment hash that are one input hash the same vectors. -/
theorem cmtIn_inj_vec (tr : B64) (j : Party) (w w' : Slot S → S.Rk)
    (h : H.cmtIn tr j w = H.cmtIn tr j w') : w = w' := by
  have h1 := H.cmtOf_cmtIn tr j w
  rw [h, H.cmtOf_cmtIn] at h1
  exact (congrArg (fun p : B64 × Party × (Slot S → S.Rk) => p.2.2) (Option.some.inj h1)).symm

/-- **Vectors found under a hash**: the table holds, at their input, an answer that reads as
the hash. -/
theorem findVec_some (st : SimState H) (tr : B64) (j : Party) (c : B32) (w : Slot S → S.Rk)
    (hf : findVec H st tr j c = some w) :
    ∃ u, st.tab (H.cmtIn tr j w) = some u ∧ H.cmtVal (H.cmtIn tr j w) u = some c := by
  unfold findVec at hf
  obtain ⟨t, -, ht⟩ := List.exists_of_findSome?_eq_some hf
  split at ht
  · rename_i tr' j' w' u hc htab
    split at ht
    · rename_i hcond
      cases ht
      obtain ⟨rfl, rfl, hv⟩ := hcond
      have e := H.cmtIn_of_cmtOf t _ hc
      subst e
      exact ⟨u, htab, hv⟩
    · cases ht
  · cases ht

/-- **No vectors found under a hash**: the table, every input of which is on the list of the
inputs asked, holds no answer that reads as the hash at any input of that party. -/
theorem findVec_none (st : SimState H) (tr : B64) (j : Party) (c : B32) (hL : Listed H st)
    (hf : findVec H st tr j c = none) (w : Slot S → S.Rk)
    (u : S.roSpec.Range (H.cmtIn tr j w)) (ht : st.tab (H.cmtIn tr j w) = some u) :
    H.cmtVal (H.cmtIn tr j w) u ≠ some c := by
  intro hv
  unfold findVec at hf
  rw [List.findSome?_eq_none_iff] at hf
  have h1 := hf (H.cmtIn tr j w) (hL _ (by rw [ht]; rfl))
  split at h1
  · rename_i tr' j' w' u' hc htab
    rw [H.cmtOf_cmtIn] at hc
    cases hc
    rw [ht] at htab
    cases htab
    rw [ite_eq_left ⟨rfl, rfl, hv⟩] at h1
    cases h1
  · rename_i hno
    exact hno _ _ _ u (H.cmtOf_cmtIn tr j w) ht

/-- **What holds of a session that has revealed**, for the hashes `cmts` it holds. -/
def RevOK (h : Party) (y : G3St H) (k : SimKey S) (sid : B32) (cmts : Party → B32) : Prop :=
  (∀ j, j ≠ h → cmts j ∈ y.seen) ∧
  (∀ ws, y.found sid = some ws →
    (∃ r1, y.g.kept sid = some r1 ∧ ws h = r1.w) ∧
      ∀ j, j ≠ h → ∃ u, y.g.st.tab (H.cmtIn k.tr j (ws j)) = some u ∧
        H.cmtVal (H.cmtIn k.tr j (ws j)) u = some (cmts j)) ∧
  (y.found sid = none → ∃ j, j ≠ h ∧ ∀ (w : Slot S → S.Rk) (u : S.roSpec.Range (H.cmtIn k.tr j w)),
    y.g.st.tab (H.cmtIn k.tr j w) = some u → H.cmtVal (H.cmtIn k.tr j w) u ≠ some (cmts j))

/-- **The property of a state of the game G3 in which no value has repeated.** -/
structure Core3 (h : Party) (y : G3St H) : Prop where
  listed : Listed H y.g.st
  keyh : ∀ k, y.g.st.key = some k → k.h = h
  vals : ∀ t u v, y.g.st.tab t = some u → foreign H h t → H.cmtVal t u = some v → v ∈ y.seen
  inj : ∀ t t' u u' v, y.g.st.tab t = some u → y.g.st.tab t' = some u' → foreign H h t →
    foreign H h t' → H.cmtVal t u = some v → H.cmtVal t' u' = some v → t = t'
  rev : ∀ sid msg ctx n cmts fd own z k,
    y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ → y.g.st.key = some k →
      RevOK H h y k sid cmts
  late : y.late = false

/-- **The invariant of the game G3 that still answers**: a state with the flag of G2 and the
flag `hit` down has the property `Core3`. -/
def Inv3 (h : Party) (y : G3St H) : Prop := y.g.bad = false → y.hit = false → Core3 H h y

variable {H}

/-- The flags of an earlier state are down when those of a later one are. -/
theorem FlagLe.down {y y' : G3St H} (h : FlagLe y y') (hb : y'.g.bad = false)
    (hh : y'.hit = false) : y.g.bad = false ∧ y.hit = false := by
  refine ⟨?_, ?_⟩
  · rcases e : y.g.bad with _ | _
    · rfl
    · rw [h.1 e] at hb
      cases hb
  · rcases e : y.hit with _ | _
    · rfl
    · rw [h.2.1 e] at hh
      cases hh

/-- **What keeps the property.** The key stays. An answer of the table at an input of
another party stays; a new one is alone, and its 32-byte value was not on the list `seen` and
is now. The list `seen` loses nothing. A session that has revealed is as it was, with the
vectors found and what is kept for it, or has what holds of such a session. The flag `late`
is down. -/
theorem Core3.frame {h : Party} {y y' : G3St H} (C : Core3 H h y) (hL : Listed H y'.g.st)
    (hkey : y'.g.st.key = y.g.st.key)
    (hold : ∀ t u, y.g.st.tab t = some u → foreign H h t → y'.g.st.tab t = some u)
    (hnew : ∀ t u, y'.g.st.tab t = some u → foreign H h t → y.g.st.tab t = some u ∨
      (y.g.st.tab t = none ∧ (∀ v, H.cmtVal t u = some v → v ∉ y.seen ∧ v ∈ y'.seen) ∧
        ∀ t' u', y'.g.st.tab t' = some u' → foreign H h t' → y.g.st.tab t' = none → t' = t))
    (hseen : ∀ v, v ∈ y.seen → v ∈ y'.seen)
    (hrev : ∀ sid msg ctx n cmts fd own z k,
      y'.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ → y'.g.st.key = some k →
        (y.g.st.sess sid = y'.g.st.sess sid ∧ y'.found sid = y.found sid ∧
          y'.g.kept sid = y.g.kept sid) ∨ RevOK H h y' k sid cmts)
    (hlate : y'.late = false) : Core3 H h y' := by
  refine ⟨hL, fun k hk => C.keyh k (hkey ▸ hk), fun t u v ht hf hv => ?_,
    fun t t' u u' v ht ht' hf hf' hv hv' => ?_, fun sid msg ctx n cmts fd own z k hs hk => ?_,
    hlate⟩
  · rcases hnew t u ht hf with ho | ⟨-, hn, -⟩
    · exact hseen v (C.vals t u v ho hf hv)
    · exact (hn v hv).2
  · rcases hnew t u ht hf with ho | ⟨hno, hn, hun⟩
    · rcases hnew t' u' ht' hf' with ho' | ⟨-, hn', -⟩
      · exact C.inj t t' u u' v ho ho' hf hf' hv hv'
      · exact absurd (C.vals t u v ho hf hv) (hn' v hv').1
    · rcases hnew t' u' ht' hf' with ho' | ⟨hno', -, -⟩
      · exact absurd (C.vals t' u' v ho' hf' hv') (hn v hv).1
      · exact (hun t' u' ht' hf' hno').symm
  · rcases hrev sid msg ctx n cmts fd own z k hs hk with ⟨e1, e2, e3⟩ | hr
    swap
    · exact hr
    obtain ⟨ha, hb, hc⟩ := C.rev sid msg ctx n cmts fd own z k (e1.trans hs) (hkey ▸ hk)
    refine ⟨fun j hj => hseen _ (ha j hj), fun ws hws => ?_, fun hno => ?_⟩
    · rw [e2] at hws
      obtain ⟨hk1, hent⟩ := hb ws hws
      rw [e3]
      refine ⟨hk1, fun j hj => ?_⟩
      obtain ⟨u, ht, hv⟩ := hent j hj
      exact ⟨u, hold _ u ht (foreign_cmtIn H h k.tr j _ hj), hv⟩
    · rw [e2] at hno
      obtain ⟨j, hj, hnone⟩ := hc hno
      refine ⟨j, hj, fun w u ht hv => ?_⟩
      rcases hnew _ u ht (foreign_cmtIn H h k.tr j w hj) with ho | ⟨-, hn, -⟩
      · exact hnone w u ho hv
      · exact (hn _ hv).1 (ha j hj)

/-- The property passes to a state with the same table, list of inputs and key, when the
list `seen` loses nothing and the sessions that have revealed are as they were. -/
theorem Core3.same_tab {h : Party} {y y' : G3St H} (C : Core3 H h y)
    (htab : y'.g.st.tab = y.g.st.tab) (hask : y'.g.st.asked = y.g.st.asked)
    (hkey : y'.g.st.key = y.g.st.key) (hseen : ∀ v, v ∈ y.seen → v ∈ y'.seen)
    (hrev : ∀ sid msg ctx n cmts fd own z,
      y'.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ →
        y.g.st.sess sid = y'.g.st.sess sid ∧ y'.found sid = y.found sid ∧
          y'.g.kept sid = y.g.kept sid)
    (hlate : y'.late = false) : Core3 H h y' :=
  C.frame (fun t ht => by rw [hask]; exact C.listed t (by rwa [htab] at ht)) hkey
    (fun t u ht _ => by rw [htab]; exact ht) (fun t u ht _ => Or.inl (by rwa [htab] at ht)) hseen
    (fun sid msg ctx n cmts fd own z k hs _ => Or.inl (hrev sid msg ctx n cmts fd own z hs))
    hlate

variable (H)

/-- The session `sid` set to a phase that has not revealed leaves the sessions that have
revealed as they were. -/
theorem update_revealed (f : B32 → Option (SimSess S)) (sid : B32) (v : Option (SimSess S))
    (hv : isRevealed v = false) (sid' : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (cmts : Party → B32) (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk)
    (z : Slot S → Option S.Mask)
    (hs : Function.update f sid v sid' = some ⟨msg, ctx, n, .revealed cmts fd own z⟩) :
    sid' ≠ sid ∧ f sid' = Function.update f sid v sid' := by
  rcases eq_or_ne sid' sid with rfl | hne
  · rw [Function.update_self] at hs
    rw [hs] at hv
    cases hv
  · exact ⟨hne, (Function.update_of_ne hne _ _).symm⟩

/-! ## A hash query and a public operation of the scheme -/

/-- **A hash query of G3 keeps the invariant.** -/
theorem hash3_inv (h : Party) (t : S.ιRO) (y : G3St H) (hI : Inv3 H h y)
    (z : S.roSpec.Range t × G3St H) (hz : z ∈ support ((hash3 H t).run y)) : Inv3 H h z.2 := by
  intro hb hh
  obtain ⟨hyb, hyh⟩ := (hash3_base3 H t y z hz).flagLe.down hb hh
  have C := hI hyb hyh
  rcases hash3_cases H t y z hz with ⟨-, e⟩ | ⟨hn, e⟩
  · rw [e]
    exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      C.late
  · rw [e] at hh ⊢
    have hold : ∀ t' u', y.g.st.tab t' = some u' →
        (y.g.st.tab.cacheQuery t z.1) t' = some u' := fun t' u' h' => by
      rcases eq_or_ne t' t with rfl | hne
      · rw [hn] at h'
        cases h'
      · rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact h'
    have hback : ∀ t' u', (y.g.st.tab.cacheQuery t z.1) t' = some u' → t' ≠ t →
        y.g.st.tab t' = some u' := fun t' u' h' hne => by
      rwa [QueryCache.cacheQuery_of_ne _ _ hne] at h'
    have hone : ∀ t' u', (y.g.st.tab.cacheQuery t z.1) t' = some u' → y.g.st.tab t' = none →
        t' = t := fun t' u' h' hno => by
      by_contra hne
      rw [hback t' u' h' hne] at hno
      cases hno
    rcases hv : H.cmtVal t z.1 with _ | v
    · rw [fresh3_none H y t z.1 hv]
      refine C.frame (listed_of_cache H y.g.st _ t z.1 rfl rfl C.listed) rfl
        (fun t' u' h' _ => hold t' u' h') (fun t' u' h' hf => ?_) (fun _ hv' => hv')
        (fun _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨rfl, rfl, rfl⟩) C.late
      rcases eq_or_ne t' t with rfl | hne
      · refine Or.inr ⟨hn, fun v' hv' => ?_, fun t'' u'' h'' _ hno => hone t'' u'' h'' hno⟩
        change (y.g.st.tab.cacheQuery t' z.1) t' = some u' at h'
        rw [QueryCache.cacheQuery_self] at h'
        cases h'
        rw [hv] at hv'
        cases hv'
      · exact Or.inl (hback t' u' h' hne)
    · rw [fresh3_some H y t z.1 v hv] at hh ⊢
      have hnv : v ∉ y.seen := fun hmem => by
        change (y.hit || decide (v ∈ y.seen)) = false at hh
        rw [decide_eq_true hmem, Bool.or_true] at hh
        cases hh
      refine C.frame (listed_of_cache H y.g.st _ t z.1 rfl rfl C.listed) rfl
        (fun t' u' h' _ => hold t' u' h') (fun t' u' h' hf => ?_)
        (fun _ hv' => List.mem_cons_of_mem _ hv')
        (fun _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨rfl, rfl, rfl⟩) C.late
      rcases eq_or_ne t' t with rfl | hne
      · refine Or.inr ⟨hn, fun v' hv' => ?_, fun t'' u'' h'' _ hno => hone t'' u'' h'' hno⟩
        change (y.g.st.tab.cacheQuery t' z.1) t' = some u' at h'
        rw [QueryCache.cacheQuery_self] at h'
        cases h'
        rw [hv] at hv'
        cases hv'
        exact ⟨hnv, List.mem_cons_self⟩
      · exact Or.inl (hback t' u' h' hne)

/-- One query on the oracles of G3 keeps the invariant. -/
theorem base3_inv (h : Party) (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hI : Inv3 H h y)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    Inv3 H h z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hI
  · exact hash3_inv H h t y hI z hz

/-- **A public operation of the scheme on the oracles of G3 keeps the invariant.** -/
theorem base3_run_inv (h : Party) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (y : G3St H) (hI : Inv3 H h y) (z : α × G3St H)
    (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) : Inv3 H h z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base3 H) (fun y' => Inv3 H h y') (fun t s hs w hw => base3_inv H h t s hs w hw) oa hI z hz

/-! ## The signing queries -/

variable {H}

/-- What is noted at a `round2` that is answered, written out. -/
theorem G3St.reveal_some (y : G3St H) (sid : B32) (cmt : Party → B32) (ownW : Slot S → S.Rk)
    (g' : G2St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hk : y.g.st.key = some k) (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    y.reveal sid cmt (some ownW) g' =
      { y with
        g := g'
        seen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) ::
          y.seen
        found := Function.update y.found sid
          (lookup H y.g.st k (Function.update cmt k.h c) ownW) } := by
  unfold G3St.reveal
  rw [hk, hs]

variable (H)

/-- **Where the three hashes open, the vectors sent are the vectors found**, in a state with
the property `Core3`: the table holds, at the input of each party's vectors, an answer that
reads as its hash, and two inputs of another party with one value are one input. -/
theorem agrees_of_open (h : Party) (y : G3St H) (C : Core3 H h y) (k : SimKey S)
    (hk : y.g.st.key = some k) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (cmts : Party → B32) (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk)
    (z : Slot S → Option S.Mask)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩) (r1 : Round1State S)
    (hkp : y.g.kept sid = some r1) (w : Party → Slot S → S.Rk)
    (hop : ∀ j, ∃ u, y.g.st.tab (H.cmtIn k.tr j (Function.update w k.h r1.w j)) = some u ∧
      H.cmtRead k.tr j (Function.update w k.h r1.w j) u = cmts j) :
    agrees (y.found sid) (Function.update w k.h r1.w) = true := by
  have khh := C.keyh k hk
  obtain ⟨-, hb, hc⟩ := C.rev sid msg ctx n cmts fd own z k hs hk
  rcases hf : y.found sid with _ | ws
  · obtain ⟨j, hj, hno⟩ := hc hf
    obtain ⟨u, ht, hr⟩ := hop j
    exact absurd (by rw [H.cmtVal_cmtIn, hr]) (hno _ u ht)
  · obtain ⟨⟨r1', hk', hwh⟩, hent⟩ := hb ws hf
    rw [hkp] at hk'
    cases hk'
    change decide (Function.update w k.h r1.w = ws) = true
    refine decide_eq_true (funext fun j => ?_)
    by_cases hj : j = h
    · rw [hj, ← khh, Function.update_self, khh]
      exact hwh.symm
    · obtain ⟨u, ht, hv⟩ := hent j hj
      obtain ⟨u', ht', hr'⟩ := hop j
      exact (cmtIn_inj_vec H k.tr j _ _ (C.inj _ _ u u' (cmts j) ht ht'
        (foreign_cmtIn H h k.tr j _ hj) (foreign_cmtIn H h k.tr j _ hj) hv
        (by rw [H.cmtVal_cmtIn, hr']))).symm

/-- **A signing query of the game G3 that still answers keeps the invariant.** -/
theorem sign3_inv (h : Party) (p : S.Piece) (q : SignQuery S) (y : G3St H) (hI : Inv3 H h y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H false p q y)) :
    Inv3 H h z.2 := by
  intro hb hh
  obtain ⟨hyb, hyh⟩ := (sign3_flagLe H false p q y z hz).down hb hh
  have C := hI hyb hyh
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      refine C.same_tab rfl rfl rfl (fun _ hv => List.mem_cons_of_mem _ hv)
        (fun sid' msg' ctx' n' cmts fd own z' hs' => ?_) C.late
      obtain ⟨-, e⟩ := update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z' hs'
      exact ⟨e, rfl, rfl⟩
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        C.late
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        refine C.same_tab rfl rfl rfl (fun _ hv => List.mem_cons_of_mem _ hv)
          (fun sid' msg' ctx' n' cmts fd own z' hs' => ?_) C.late
        obtain ⟨-, e⟩ := update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z'
          hs'
        exact ⟨e, rfl, rfl⟩
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        refine C.same_tab rfl rfl rfl (fun _ hv => hv)
          (fun sid' msg' ctx' n' cmts fd own z' hs' => ?_) C.late
        obtain ⟨-, e⟩ := update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z'
          hs'
        exact ⟨e, rfl, rfl⟩
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        C.late
  | round2 sid cmt =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs] at hr
      obtain ⟨hd, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      change Core3 H h (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
        (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd)))
      rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
      have khh := C.keyh k hk
      subst khh
      have hne : ∀ t, foreign H k.h t → t ≠ H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s) :=
        fun t hf e => not_foreign_cmtIn H k.h k.tr _ (e ▸ hf)
      refine C.frame (listed_of_cache H y.g.st _ _ _ rfl rfl C.listed) rfl
        (fun t u ht hf => ?_) (fun t u ht hf => Or.inl ?_)
        (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
        (fun sid' msg' ctx' n' cmts fd own z' k' hs' hk' => ?_) C.late
      · change (y.g.st.tab.cacheQuery _ _) t = some u
        rw [QueryCache.cacheQuery_of_ne _ _ (hne t hf)]
        exact ht
      · change (y.g.st.tab.cacheQuery _ _) t = some u at ht
        rwa [QueryCache.cacheQuery_of_ne _ _ (hne t hf)] at ht
      · change Function.update y.g.st.sess sid _ sid' = _ at hs'
        change y.g.st.key = some k' at hk'
        rw [hk] at hk'
        cases hk'
        rcases eq_or_ne sid' sid with rfl | hsne
        · rw [Function.update_self] at hs'
          cases hs'
          refine Or.inr ⟨fun j hj => ?_, fun ws hws => ?_, fun hno => ?_⟩
          · rcases party_cases k.h j hj with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
          · change Function.update y.found sid' _ sid' = some ws at hws
            rw [Function.update_self] at hws
            unfold lookup at hws
            split at hws
            · rename_i w1 w2 h1 h2
              cases hws
              refine ⟨⟨_, Function.update_self _ _ _, ?_⟩, fun j hj => ?_⟩
              · rw [Function.update_of_ne (party_ne2 k.h).symm,
                  Function.update_of_ne (party_ne1 k.h).symm]
              · rcases party_cases k.h j hj with rfl | rfl
                · obtain ⟨u, ht, hv⟩ := findVec_some H y.g.st k.tr _ _ w1 h1
                  rw [Function.update_of_ne (party_ne12 k.h), Function.update_self]
                  refine ⟨u, ?_, hv⟩
                  change (y.g.st.tab.cacheQuery _ _) _ = some u
                  rw [QueryCache.cacheQuery_of_ne _ _
                    (hne _ (foreign_cmtIn H k.h k.tr _ w1 (party_ne1 k.h)))]
                  exact ht
                · obtain ⟨u, ht, hv⟩ := findVec_some H y.g.st k.tr _ _ w2 h2
                  rw [Function.update_self]
                  refine ⟨u, ?_, hv⟩
                  change (y.g.st.tab.cacheQuery _ _) _ = some u
                  rw [QueryCache.cacheQuery_of_ne _ _
                    (hne _ (foreign_cmtIn H k.h k.tr _ w2 (party_ne2 k.h)))]
                  exact ht
            · cases hws
          · change Function.update y.found sid' _ sid' = none at hno
            rw [Function.update_self] at hno
            have hback : ∀ (j : Party), j ≠ k.h → ∀ (w : Slot S → S.Rk)
                (u : S.roSpec.Range (H.cmtIn k.tr j w)),
                (y.g.st.tab.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))
                  (H.cmtAns k.tr k.h (fun s => S.commit k.rho (hd.1 s)) c hd.2))
                  (H.cmtIn k.tr j w) = some u → y.g.st.tab (H.cmtIn k.tr j w) = some u :=
              fun j hj w u ht => by
                rwa [QueryCache.cacheQuery_of_ne _ _ (hne _ (foreign_cmtIn H k.h k.tr j w hj))]
                  at ht
            rcases h1 : findVec H y.g.st k.tr (k.h + 1) (Function.update cmt k.h c (k.h + 1))
              with _ | w1
            · exact ⟨k.h + 1, party_ne1 k.h, fun w u ht =>
                findVec_none H y.g.st k.tr _ _ C.listed h1 w u (hback _ (party_ne1 k.h) w u ht)⟩
            · rcases h2 : findVec H y.g.st k.tr (k.h + 2) (Function.update cmt k.h c (k.h + 2))
                with _ | w2
              · exact ⟨k.h + 2, party_ne2 k.h, fun w u ht =>
                  findVec_none H y.g.st k.tr _ _ C.listed h2 w u
                    (hback _ (party_ne2 k.h) w u ht)⟩
              · unfold lookup at hno
                rw [h1, h2] at hno
                cases hno
        · rw [Function.update_of_ne hsne] at hs'
          exact Or.inl ⟨by
            change y.g.st.sess sid' = Function.update y.g.st.sess sid _ sid'
            rw [Function.update_of_ne hsne], Function.update_of_ne hsne _ _,
            Function.update_of_ne hsne _ _⟩
    · rw [signG_round2_none H p sid cmt y.g hc] at hr
      rw [mem_pure_eq hr]
      exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        C.late
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H false p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have I1 := base3_run_inv H h _ y hI r hr
      split at hz
      · rename_i hok
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz
        obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have b2 := base3_run_base3 H _ _ z1 hz1
        rw [mem_pure_eq hz] at hb hh ⊢
        have hzb : z1.2.g.bad = false := (Bool.or_eq_false_iff.mp hb).2
        have hzh : z1.2.hit = false := hh
        obtain ⟨hrb, hrh⟩ := b2.flagLe.down hzb hzh
        have C1 := I1 hrb hrh
        have ha : agrees (y.found sid) (Function.update w k.h r1.w) = true := by
          rw [← b1.found]
          exact agrees_of_open H h r.2 C1 k (b1.key.trans hk) sid msg ctx n cmts fd own z0
            (by rw [b1.sess]; exact hs) r1 (by rw [b1.kept]; exact hkp) w
            (fun j => check3_ok H (keyOf k p) cmts _ y r hr hok j)
        rw [ha] at hz1
        have Cm : Core3 H h (r.2.mark true) :=
          C1.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
            (by change (r.2.late || !true) = false; rw [C1.late]; rfl)
        have C2 := base3_run_inv H h _ (r.2.mark true) (fun _ _ => Cm) z1 hz1 hzb hzh
        refine C2.same_tab rfl rfl rfl (fun _ hv => hv)
          (fun sid' msg' ctx' n' cmts' fd' own' z' hs' => ?_) C2.late
        obtain ⟨-, e⟩ := update_revealed z1.2.g.st.sess sid _ rfl sid' msg' ctx' n' cmts' fd'
          own' z' hs'
        exact ⟨e, rfl, rfl⟩
      · rw [mem_pure_eq hz] at hb hh ⊢
        have C1 := I1 (Bool.or_eq_false_iff.mp hb).2 hh
        refine C1.same_tab rfl rfl rfl (fun _ hv => hv)
          (fun sid' msg' ctx' n' cmts' fd' own' z' hs' => ?_) C1.late
        obtain ⟨-, e⟩ := update_revealed r.2.g.st.sess sid _ rfl sid' msg' ctx' n' cmts' fd'
          own' z' hs'
        exact ⟨e, rfl, rfl⟩
    · rw [sign3_round3_none H false p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        C.late
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H false p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have I1 := base3_run_inv H h _ y hI r hr
      rw [mem_pure_eq hz] at hb hh ⊢
      have C1 := I1 (Bool.or_eq_false_iff.mp hb).2 hh
      refine C1.same_tab rfl rfl rfl (fun _ hv => hv)
        (fun sid' msg' ctx' n' cmts' fd' own' z' hs' => ?_) C1.late
      obtain ⟨-, e⟩ := update_revealed r.2.g.st.sess sid _ rfl sid' msg' ctx' n' cmts' fd'
        own' z' hs'
      exact ⟨e, rfl, rfl⟩
    · rw [sign3_finish_none H false p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact C.same_tab rfl rfl rfl (fun _ hv => hv) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        C.late

/-! ## The game -/

/-- **Every query of the adversary against the signer that still answers keeps the
invariant.** -/
theorem sim3_inv (h : Party) (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (hs : Inv3 H h s.2) (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim3 H false p) t).run s)) : Inv3 H h w.2.2 := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact base3_inv H h t s.2 hs a ha
  · rw [sim3_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign3_inv H h p q s.2 hs a ha

/-- The second stage keeps the invariant. -/
theorem sim3_run_inv (h : Party) (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (hs : Inv3 H h s.2) (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim3 H false p)) oa).run s)) : Inv3 H h z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim3 H false p)) (fun y => Inv3 H h y.2)
    (fun t s hs w hw => sim3_inv H h p t s hs w hw) oa hs z hz

/-- The first state has the invariant. -/
theorem inv3_init (h : Party) : Inv3 H h (G3St.init H) := fun _ _ =>
  ⟨listed_init H, fun k hk => (by cases hk), fun t u v ht _ _ => (by cases ht),
    fun t t' u u' v ht _ _ _ _ _ => (by cases ht),
    fun sid msg ctx n cmts fd own z k hs _ => (by cases hs), rfl⟩

/-- The invariant when the signer is told the key, before any session. -/
theorem Inv3.setKey {h : Party} {y : G3St H} (hI : Inv3 H h y)
    (hs : y.g.st.sess = fun _ => none) (k : SimKey S) (hk : k.h = h) :
    Inv3 H h (y.setKey k) := by
  intro hb hh
  have C := hI hb hh
  refine ⟨C.listed, fun k' hk' => ?_, C.vals, C.inj,
    fun sid msg ctx n cmts fd own z k' hs' _ => ?_, C.late⟩
  · cases hk'
    exact hk
  · change y.g.st.sess sid = _ at hs'
    rw [hs] at hs'
    cases hs'

/-- **The last state of the game G3 that still answers has the invariant** (`Sim/Plan.md`,
G3). -/
theorem g3x_inv (A : IdealAdversary S) (z : Bool × G3St H) (hz : z ∈ support (g3xRun H A)) :
    Inv3 H A.honest z.2 := by
  unfold g3xRun at hz
  rw [game3_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail3 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  have I1 := base3_run_inv H A.honest _ _ (inv3_init H A.honest) z1 hz1
  have b1 := base3_run_base3 H _ _ z1 hz1
  refine base3_run_inv H A.honest _ y.2.2 (sim3_run_inv H A.honest piece _ _ ?_ y hy) v hv
  exact I1.setKey H b1.sess _ rfl

/-- **The flag `late` is raised only in a run in which the flag of G2 or the flag `hit` is
raised** (`Sim/Plan.md`, G3): in the last state of the game G3 that still answers, if the
three hashes opened at a `round3` with vectors that were not the vectors found, then an
answer was written at an input the table held, or a fresh 32-byte value repeated one already
seen. -/
theorem g3x_late (A : IdealAdversary S) (z : Bool × G3St H) (hz : z ∈ support (g3xRun H A))
    (hl : z.2.late = true) : z.2.g.bad = true ∨ z.2.hit = true := by
  rcases hb : z.2.g.bad with _ | _
  · rcases hh : z.2.hit with _ | _
    · have C := g3x_inv H A z hz hb hh
      rw [C.late] at hl
      cases hl
    · exact Or.inr rfl
  · exact Or.inl rfl

end Group101Proof
