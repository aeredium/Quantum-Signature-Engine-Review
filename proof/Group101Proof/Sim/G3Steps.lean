import Group101Proof.Sim.G3Proj

/-!
# The steps of the game G3, written out

`Sim/Plan.md`, section 5, game G3. What each step of the game G3 is as a program, and what a
hash query and a public operation of the scheme leave of the state:

* `freshSt`, `simHash_run_none`: a hash query of the simulator at an input the table does not
  hold, as a draw followed by the state after it;
* `G2St.kb`, `hashPlain_run_none`, `hashPlain_run_some`, `fresh3`, `hash3_run_none`,
  `hash3_run_some`: a hash query of G2 and of G3, where the table holds the input and where
  it does not;
* `signG_start_some`, `signG_start_none`, `signG_next_some`, `signG_next_last`,
  `signG_next_none`, `signG_round2_some`, `signG_round2_none`: the `start`, `next` and
  `round2` queries of G2;
* `Base3`, `hash3_base3`, `base3_run_base3`: what a hash query and a public operation of the
  scheme leave: the sessions, the key, what is kept, the vectors found and the flags of G2
  and of `round3` stay; the table loses no answer; the lists only grow, and the list `seen`
  by no more than the list of the inputs asked;
* `hash3_ans`: after a hash query the table holds its answer;
* `base3_roQuery`, `open3_ok`, `check3_ok`: where the check of the three hashes passes, the
  table holds, at the input of each party's vectors, an answer that reads as its hash.

No hypothesis is used. The law `hashCommit_eq` of `HashShape` is used for the check.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## A hash query -/

/-- **The state of the simulator after a fresh answer `u` at the input `t`.** -/
def freshSt (st : SimState H) (t : S.ιRO) (u : S.roSpec.Range t) : SimState H :=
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

/-- A hash query of the simulator at an input the table does not hold: a uniform answer,
then the state after it. -/
theorem simHash_run_none (t : S.ιRO) (st : SimState H) (h : st.tab t = none) :
    (simHash H t).run st =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        pure (u, freshSt H st t u) := by
  change (match st.tab t with
    | some u => pure (u, st)
    | none => _) = _
  rw [h]
  rfl

variable {H}

/-- A state of G2 with the flag of an earlier state kept. -/
def G2St.kb (x x' : G2St H) : G2St H := { x' with bad := x.bad || x'.bad }

variable (H)

/-- A hash query of G2 at an input the table does not hold. -/
theorem hashPlain_run_none (t : S.ιRO) (x : G2St H) (h : x.st.tab t = none) :
    (hashPlain H t).run x =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        pure (u, x.kb { x with st := freshSt H x.st t u }) := by
  unfold hashPlain
  rw [keepBad_run, simHash_run_none H t x.st h, map_bind, map_bind]
  refine bind_congr fun u => ?_
  rw [map_pure, map_pure]
  rfl

/-- A hash query of G2 at an input the table holds. -/
theorem hashPlain_run_some (t : S.ιRO) (x : G2St H) (u : S.roSpec.Range t)
    (h : x.st.tab t = some u) : (hashPlain H t).run x = pure (u, x.kb x) := by
  unfold hashPlain
  rw [keepBad_run, simHash_of_some H t x.st u h, map_pure, map_pure]
  rfl

/-- **The state of G3 after a fresh answer `u` at the input `t`.** -/
def fresh3 (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : G3St H :=
  y.see (H.cmtVal t u) (y.g.kb { y.g with st := freshSt H y.g.st t u })

/-- **A hash query of G3 at an input the table does not hold**: a uniform answer, then the
state after it. -/
theorem hash3_run_none (t : S.ιRO) (y : G3St H) (h : y.g.st.tab t = none) :
    (hash3 H t).run y =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        pure (u, fresh3 H y t u) := by
  change (fun r : S.roSpec.Range t × G2St H => (r.1, y.see (newVal H y.g.st t r.1) r.2)) <$>
    (hashPlain H t).run y.g = _
  rw [hashPlain_run_none H t y.g h, map_bind]
  refine bind_congr fun u => ?_
  rw [map_pure]
  unfold newVal fresh3
  rw [h]
  rfl

/-- **A hash query of G3 at an input the table holds** is answered from the table, and
nothing is noted. -/
theorem hash3_run_some (t : S.ιRO) (y : G3St H) (u : S.roSpec.Range t)
    (h : y.g.st.tab t = some u) : (hash3 H t).run y = pure (u, y.see none (y.g.kb y.g)) := by
  change (fun r : S.roSpec.Range t × G2St H => (r.1, y.see (newVal H y.g.st t r.1) r.2)) <$>
    (hashPlain H t).run y.g = _
  rw [hashPlain_run_some H t y.g u h, map_pure]
  unfold newVal
  rw [h]
  rfl

/-! ## The `start`, `next` and `round2` queries of G2 -/

theorem signG_start_some (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (x : G2St H)
    (k : SimKey S) (hk : x.st.key = some k) (hs : x.st.sess sid = none) :
    (signG H p (.start sid msg ctx) x : ProbComp (Option B32 × G2St H)) =
      ($ᵗ B32 : ProbComp B32) >>= fun c =>
        pure (some c, x.kb (x.setSess sid (some ⟨msg, ctx, 1, .committed c⟩))) := by
  unfold signG
  rw [keepBad_run, signWith_start_some _ _ _ p sid msg ctx x k hk hs]
  change (fun r : Option B32 × G2St H => (r.1, ({ r.2 with bad := x.bad || r.2.bad } : G2St H))) <$>
    ((($ᵗ B32 : ProbComp B32) >>= fun c => (pure (c, x) : ProbComp (B32 × G2St H))) >>= fun r =>
      (pure (some r.1, r.2.setSess sid (some ⟨msg, ctx, 1, .committed r.1⟩)) :
        ProbComp (Option B32 × G2St H))) = _
  rw [bind_assoc, map_bind]
  refine bind_congr fun c => ?_
  rw [pure_bind, map_pure]
  rfl

theorem signG_start_none (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (x : G2St H)
    (hne : ¬∃ k, x.st.key = some k ∧ x.st.sess sid = none) :
    (signG H p (.start sid msg ctx) x : ProbComp (Option B32 × G2St H)) =
      pure (none, x.kb x) := by
  unfold signG
  rw [keepBad_run, signWith_start_none _ _ _ p sid msg ctx x hne]
  erw [map_pure]
  rfl

theorem signG_next_some (p : S.Piece) (sid : B32) (x : G2St H) (k : SimKey S) (ss : SimSess S)
    (hk : x.st.key = some k) (hs : x.st.sess sid = some ss) (hlt : ss.attempt < S.maxAttempts) :
    (signG H p (.next sid) x : ProbComp (Option B32 × G2St H)) =
      ($ᵗ B32 : ProbComp B32) >>= fun c =>
        pure (some c, x.kb (x.setSess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed c }))) := by
  unfold signG
  rw [keepBad_run, signWith_next_some _ _ _ p sid x k ss hk hs hlt]
  change (fun r : Option B32 × G2St H => (r.1, ({ r.2 with bad := x.bad || r.2.bad } : G2St H))) <$>
    ((($ᵗ B32 : ProbComp B32) >>= fun c => (pure (c, x) : ProbComp (B32 × G2St H))) >>= fun r =>
      (pure (some r.1, r.2.setSess sid
        (some { ss with attempt := ss.attempt + 1, phase := .committed r.1 })) :
        ProbComp (Option B32 × G2St H))) = _
  rw [bind_assoc, map_bind]
  refine bind_congr fun c => ?_
  rw [pure_bind, map_pure]
  rfl

theorem signG_next_last (p : S.Piece) (sid : B32) (x : G2St H) (k : SimKey S) (ss : SimSess S)
    (hk : x.st.key = some k) (hs : x.st.sess sid = some ss)
    (hlt : ¬ss.attempt < S.maxAttempts) :
    (signG H p (.next sid) x : ProbComp (Option B32 × G2St H)) =
      pure (none, x.kb (x.setSess sid (some { ss with phase := .closed }))) := by
  unfold signG
  rw [keepBad_run, signWith_next_last _ _ _ p sid x k ss hk hs hlt]
  erw [map_pure]
  rfl

theorem signG_next_none (p : S.Piece) (sid : B32) (x : G2St H)
    (hne : ¬∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss) :
    (signG H p (.next sid) x : ProbComp (Option B32 × G2St H)) = pure (none, x.kb x) := by
  unfold signG
  rw [keepBad_run, signWith_next_none _ _ _ p sid x hne]
  erw [map_pure]
  rfl

/-- **The state of G2 after a `round2` that is answered**, for the masks and the rest
drawn: the answer made of the first message and the rest is written at the input of the
commitments of the masks, the flag of G2 is raised when the table held that input, and the
session has revealed. -/
def revealedSt (x : G2St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (h : (Slot S → S.Mask) × H.Rest) : G2St H :=
  (({ x with
    st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))
      (H.cmtAns k.tr k.h (fun s => S.commit k.rho (h.1 s)) c h.2) x.st
    kept := Function.update x.kept sid (some ⟨h.1, fun s => S.commit k.rho (h.1 s), c⟩)
    bad := x.bad || (x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome } :
      G2St H)).setSess sid (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h c) none
        (fun s => S.commit k.rho (h.1 s)) (fun _ => none)⟩)

theorem signG_round2_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : G2St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (signG H p (.round2 sid cmt) x : ProbComp (Option (Slot S → S.Rk) × G2St H)) =
      hidDraw H >>= fun h =>
        pure (some (fun s => S.commit k.rho (h.1 s)),
          x.kb (revealedSt H x k sid cmt msg ctx n c h)) := by
  unfold signG
  rw [keepBad_run, signWith_round2_some _ _ _ p sid cmt x k msg ctx n c hk hs, revealLazy_eq]
  erw [bind_assoc, map_bind]
  refine bind_congr fun h => ?_
  unfold revealWith
  erw [pure_bind, map_pure]
  rfl

theorem signG_round2_none (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : G2St H)
    (hne : ¬∃ k msg ctx n c, x.st.key = some k ∧
      x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    (signG H p (.round2 sid cmt) x : ProbComp (Option (Slot S → S.Rk) × G2St H)) =
      pure (none, x.kb x) := by
  unfold signG
  rw [keepBad_run, signWith_round2_none _ _ _ p sid cmt x hne]
  erw [map_pure]
  rfl

/-! ## What a hash query and a public operation of the scheme leave -/

variable {H}

/-- A value noted, when there is none. -/
theorem G3St.see_none (y : G3St H) (g' : G2St H) : y.see none g' = { y with g := g' } := rfl

/-- A value noted, when there is one. -/
theorem G3St.see_some (y : G3St H) (v : B32) (g' : G2St H) :
    y.see (some v) g' =
      { y with g := g', seen := v :: y.seen, hit := y.hit || decide (v ∈ y.seen) } := rfl

variable (H)

/-- The state after a fresh answer that carries no 32-byte value. -/
theorem fresh3_none (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) (hv : H.cmtVal t u = none) :
    fresh3 H y t u = { y with g := y.g.kb { y.g with st := freshSt H y.g.st t u } } := by
  unfold fresh3
  rw [hv]
  rfl

/-- The state after a fresh answer that carries the 32-byte value `v`. -/
theorem fresh3_some (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) (v : B32)
    (hv : H.cmtVal t u = some v) :
    fresh3 H y t u =
      { y with
        g := y.g.kb { y.g with st := freshSt H y.g.st t u }
        seen := v :: y.seen
        hit := y.hit || decide (v ∈ y.seen) } := by
  unfold fresh3
  rw [hv]
  rfl

/-- **What a hash query of G3 gives**: the answer the table holds and nothing noted, or a
fresh answer and the state after it. -/
theorem hash3_cases (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash3 H t).run y)) :
    (y.g.st.tab t = some z.1 ∧ z.2 = y.see none (y.g.kb y.g)) ∨
      (y.g.st.tab t = none ∧ z.2 = fresh3 H y t z.1) := by
  rcases h : y.g.st.tab t with _ | u
  · rw [hash3_run_none H t y h] at hz
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact Or.inr ⟨rfl, rfl⟩
  · rw [hash3_run_some H t y u h] at hz
    rw [mem_pure_eq hz]
    exact Or.inl ⟨rfl, rfl⟩

variable {H}

/-- **What a hash query and a public operation of the scheme leave of a state of G3.** The
sessions, the key, what is kept, the answers kept, the flag of G2, the vectors found and the
flag `late` stay. A raised flag `hit` stays raised. The table loses no answer. The list
`seen` and the list of the inputs asked only grow, the first by no more than the second.
Every input of the table stays on the list of the inputs asked. -/
structure Base3 (y y' : G3St H) : Prop where
  kept : y'.g.kept = y.g.kept
  pend : y'.g.pend = y.g.pend
  bad : y'.g.bad = y.g.bad
  key : y'.g.st.key = y.g.st.key
  sess : y'.g.st.sess = y.g.st.sess
  found : y'.found = y.found
  late : y'.late = y.late
  hit : y.hit = true → y'.hit = true
  tab : ∀ t u, y.g.st.tab t = some u → y'.g.st.tab t = some u
  seen : y.seen <:+ y'.seen
  asked : y.g.st.asked <:+ y'.g.st.asked
  count : y'.seen.length + y.g.st.asked.length ≤ y.seen.length + y'.g.st.asked.length
  listed : Listed H y.g.st → Listed H y'.g.st

theorem Base3.refl (y : G3St H) : Base3 y y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ _ h => h, List.suffix_refl _, List.suffix_refl _,
    le_refl _, id⟩

theorem Base3.trans {x y z : G3St H} (h1 : Base3 x y) (h2 : Base3 y z) : Base3 x z :=
  ⟨h2.kept.trans h1.kept, h2.pend.trans h1.pend, h2.bad.trans h1.bad, h2.key.trans h1.key,
    h2.sess.trans h1.sess, h2.found.trans h1.found, h2.late.trans h1.late,
    fun h => h2.hit (h1.hit h), fun t u h => h2.tab t u (h1.tab t u h), h1.seen.trans h2.seen,
    h1.asked.trans h2.asked, by have a := h1.count; have b := h2.count; omega,
    fun h => h2.listed (h1.listed h)⟩

variable (H)

/-- **A hash query of G3, from a state to the next.** -/
theorem hash3_base3 (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash3 H t).run y)) : Base3 y z.2 := by
  rcases hash3_cases H t y z hz with ⟨-, e⟩ | ⟨hn, e⟩
  · rw [e]
    exact ⟨rfl, rfl, Bool.or_self _, rfl, rfl, rfl, rfl, id, fun _ _ h => h, List.suffix_refl _,
      List.suffix_refl _, le_refl _, id⟩
  · rw [e]
    have htab : ∀ t' u', y.g.st.tab t' = some u' →
        (y.g.st.tab.cacheQuery t z.1) t' = some u' := fun t' u' h' => by
      rcases eq_or_ne t' t with rfl | hne
      · rw [hn] at h'
        cases h'
      · rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact h'
    rcases hv : H.cmtVal t z.1 with _ | v
    · rw [fresh3_none H y t z.1 hv]
      exact ⟨rfl, rfl, Bool.or_self _, rfl, rfl, rfl, rfl, id, htab, List.suffix_refl _,
        List.suffix_cons _ _, Nat.add_le_add_left (Nat.le_succ _) _,
        fun h => listed_of_cache H y.g.st _ t z.1 rfl rfl h⟩
    · rw [fresh3_some H y t z.1 v hv]
      refine ⟨rfl, rfl, Bool.or_self _, rfl, rfl, rfl, rfl, fun h => ?_, htab,
        List.suffix_cons _ _, List.suffix_cons _ _, ?_,
        fun h => listed_of_cache H y.g.st _ t z.1 rfl rfl h⟩
      · change (y.hit || decide (v ∈ y.seen)) = true
        rw [h]
        rfl
      · change (v :: y.seen).length + y.g.st.asked.length ≤
          y.seen.length + (t :: y.g.st.asked).length
        rw [List.length_cons, List.length_cons]
        omega

/-- One query on the oracles of G3, from a state to the next. -/
theorem base3_base3 (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    Base3 y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Base3.refl y
  · exact hash3_base3 H t y z hz

/-- **A public operation of the scheme on the oracles of G3, from a state to the last.** -/
theorem base3_run_base3 {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) : Base3 y z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base3 H) (fun y' => Base3 y y') (fun t s hs w hw => hs.trans (base3_base3 H t s w hw)) oa
    (Base3.refl y) z hz

/-- **After a hash query the table holds its answer.** -/
theorem hash3_ans (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash3 H t).run y)) : z.2.g.st.tab t = some z.1 := by
  rcases hash3_cases H t y z hz with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]
    exact h
  · rw [e]
    unfold fresh3
    rw [G3St.see_g]
    exact QueryCache.cacheQuery_self _ _ _

/-! ## The check of the three hashes -/

/-- A query to a hash function of the scheme, run on the oracles of G3, is `hash3`. -/
theorem base3_roQuery (t : S.ιRO) (y : G3St H) :
    (simulateQ (base3 H) (liftM (S.roSpec.query t) : SchemeComp S _)).run y =
      (hash3 H t).run y := by
  have e : (liftM (S.roSpec.query t) : SchemeComp S _) =
      (liftM ((unifSpec + S.roSpec).query (Sum.inr t)) : SchemeComp S _) := rfl
  rw [e]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

/-- **The check of one hash, where it passes**: the table then holds, at the input of the
vectors, an answer that reads as the hash. -/
theorem open3_ok (tr : B64) (j : Party) (wj : Slot S → S.Rk) (c : B32) (y : G3St H)
    (r : Bool × G3St H)
    (hr : r ∈ support ((simulateQ (base3 H) (do
      let h ← S.hashCommit tr j wj
      return decide (c = h))).run y)) (hok : r.1 = true) :
    ∃ u, r.2.g.st.tab (H.cmtIn tr j wj) = some u ∧ H.cmtRead tr j wj u = c := by
  rw [H.hashCommit_eq, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map,
    base3_roQuery, bind_map_left] at hr
  obtain ⟨a, ha, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [simulateQ_pure] at hr
  have hr' := mem_pure_eq hr
  rw [hr'] at hok ⊢
  exact ⟨a.1, hash3_ans H _ y a ha, (of_decide_eq_true hok).symm⟩

/-- **The check of the three hashes, where it passes** (`Sim/Plan.md`, G3): the table then
holds, at the input of each party's vectors, an answer that reads as the hash of that
party. -/
theorem check3_ok (key : SigningKey S) (cmt : Party → B32) (w : Party → Slot S → S.Rk)
    (y : G3St H) (r : Bool × G3St H)
    (hr : r ∈ support ((simulateQ (base3 H) (commitmentsOpen S key cmt w)).run y))
    (hok : r.1 = true) (j : Party) :
    ∃ u, r.2.g.st.tab (H.cmtIn key.tr j (w j)) = some u ∧ H.cmtRead key.tr j (w j) u = cmt j := by
  unfold commitmentsOpen allParties at hr
  rw [simulateQ_bind, StateT.run_bind] at hr
  obtain ⟨a0, h0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [simulateQ_bind, StateT.run_bind] at hr
  obtain ⟨a1, h1, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [simulateQ_bind, StateT.run_bind] at hr
  obtain ⟨a2, h2, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [simulateQ_pure] at hr
  have hr' := mem_pure_eq hr
  rw [hr'] at hok ⊢
  have hb : a0.1 = true ∧ a1.1 = true ∧ a2.1 = true := by
    change (a0.1 && a1.1 && a2.1) = true at hok
    rcases a0 with ⟨_ | _, s0⟩ <;> rcases a1 with ⟨_ | _, s1⟩ <;> rcases a2 with ⟨_ | _, s2⟩ <;>
      first | exact ⟨rfl, rfl, rfl⟩ | cases hok
  have b1 := base3_run_base3 H _ a0.2 a1 h1
  have b2 := base3_run_base3 H _ a1.2 a2 h2
  obtain ⟨u0, t0, e0⟩ := open3_ok H key.tr 0 (w 0) (cmt 0) y a0 h0 hb.1
  obtain ⟨u1, t1, e1⟩ := open3_ok H key.tr 1 (w 1) (cmt 1) a0.2 a1 h1 hb.2.1
  obtain ⟨u2, t2, e2⟩ := open3_ok H key.tr 2 (w 2) (cmt 2) a1.2 a2 h2 hb.2.2
  change ∃ u, a2.2.g.st.tab (H.cmtIn key.tr j (w j)) = some u ∧ _
  fin_cases j
  · exact ⟨u0, b2.tab _ _ (b1.tab _ _ t0), e0⟩
  · exact ⟨u1, b2.tab _ _ t1, e1⟩
  · exact ⟨u2, t2, e2⟩

end Group101Proof
