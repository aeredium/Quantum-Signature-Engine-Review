import Group101Proof.Sim.G2Lazy

/-!
# The draws of an attempt moved from its `start` to its `round2`

`Sim/Plan.md`, section 5, game G2, step 2 of the route by a bad state, and section 8, goal 5.
The game G2b draws the masks and the rest of an attempt at its `start`; the game G2 draws them
at its `round2`. This file proves that G2b is won with its flag down at most as often as G2 is
won with its flag down (`g2b_good_le_g2`).

The game `g2cRun` of `Sim/G2Lazy.lean` is the game G2 in distribution (`g2c_eq_g2`). Here G2b
is compared with it for a given family, step by step, by a relation of the two states
(`RelB`): while the flag of G2b is down, the state of G2b has its invariant (`InvB`), the two
states of the simulator are one, the flag of the other game is down, what G2b keeps for a
session that waits is what the family holds for it, and what the two games keep for a session
that has revealed is the same. Every step keeps the relation, on the runs in which the flag
of G2b stays down (`base_rel`, `sign_rel`, `main_rel`), with the same draws on both sides; so
does the game (`g2b_rel_g2cWith`). `g1Run_le_g2_add_flag` puts this with the first step:
G1' is won at most as often as G2 is won with its flag down, plus the probability of the flag
of G2b.

No hypothesis is used, and no law of `HashShape`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## The signing queries written out -/

section Forms

variable (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
  (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
  (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
  (p : S.Piece)

theorem signWith_start_some (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (x : G2St H) (k : SimKey S)
    (hk : x.st.key = some k) (hs : x.st.sess sid = none) :
    signWith B op rv p (.start sid msg ctx) x =
      op k sid x >>= fun r =>
        pure (some r.1, r.2.setSess sid (some ⟨msg, ctx, 1, .committed r.1⟩)) := by
  unfold signWith
  dsimp only
  rw [hk, hs]
  rfl

theorem signWith_start_none (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (x : G2St H)
    (hne : ¬∃ k, x.st.key = some k ∧ x.st.sess sid = none) :
    signWith B op rv p (.start sid msg ctx) x = pure (none, x) := by
  unfold signWith
  dsimp only
  split
  · rename_i k hk hs
    exact absurd ⟨k, hk, hs⟩ hne
  · rfl

theorem signWith_next_some (sid : B32) (x : G2St H) (k : SimKey S) (ss : SimSess S)
    (hk : x.st.key = some k) (hs : x.st.sess sid = some ss) (hlt : ss.attempt < S.maxAttempts) :
    signWith B op rv p (.next sid) x =
      op k sid x >>= fun r =>
        pure (some r.1, r.2.setSess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed r.1 })) := by
  unfold signWith
  dsimp only
  rw [hk, hs]
  exact ite_eq_left hlt

theorem signWith_next_last (sid : B32) (x : G2St H) (k : SimKey S) (ss : SimSess S)
    (hk : x.st.key = some k) (hs : x.st.sess sid = some ss)
    (hlt : ¬ss.attempt < S.maxAttempts) :
    signWith B op rv p (.next sid) x =
      pure (none, x.setSess sid (some { ss with phase := .closed })) := by
  unfold signWith
  dsimp only
  rw [hk, hs]
  exact ite_eq_right hlt

theorem signWith_next_none (sid : B32) (x : G2St H)
    (hne : ¬∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss) :
    signWith B op rv p (.next sid) x = pure (none, x) := by
  unfold signWith
  dsimp only
  split
  · rename_i k ss hk hs
    exact absurd ⟨k, ss, hk, hs⟩ hne
  · rfl

theorem signWith_round3_some (sid : B32) (w : Party → Slot S → S.Rk) (x : G2St H) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (r1 : Round1State S) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hkp : x.kept sid = some r1) :
    signWith B op rv p (.round3 sid w) x =
      (simulateQ B (signRound3 S (keyOf k p) msg ctx r1.mask cmts
          (Function.update w k.h r1.w))).run x >>= fun r =>
        pure (r.1, r.2.setSess sid (some ⟨msg, ctx, n,
          match r.1 with
          | some zs => .responded (Function.update w k.h r1.w) zs
          | none => .closed⟩)) := by
  unfold signWith
  dsimp only
  rw [hk, hs, hkp]
  rfl

theorem signWith_round3_none (sid : B32) (w : Party → Slot S → S.Rk) (x : G2St H)
    (hne : ¬∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
      x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1) :
    signWith B op rv p (.round3 sid w) x = pure (none, x) := by
  unfold signWith
  dsimp only
  split
  · rename_i k msg ctx n cmts fd own z r1 hk hs hkp
    exact absurd ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ hne
  · rfl

theorem signWith_finish_some (sid : B32) (zz : Party → Slot S → Option S.Resp) (x : G2St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk)
    (zOwn : Slot S → Option S.Resp) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    signWith B op rv p (.finish sid zz) x =
      (simulateQ B (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run x >>=
        fun r => pure (r.1, r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)) := by
  unfold signWith
  dsimp only
  rw [hk, hs]
  rfl

theorem signWith_finish_none (sid : B32) (zz : Party → Slot S → Option S.Resp) (x : G2St H)
    (hne : ¬∃ k msg ctx n w zOwn, x.st.key = some k ∧
      x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    signWith B op rv p (.finish sid zz) x = pure (none, x) := by
  unfold signWith
  dsimp only
  split
  · rename_i k msg ctx n w zOwn hk hs
    exact absurd ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ hne
  · rfl

end Forms

variable (H)

/-- The first message of an attempt of G2b, with its draws in order: the masks, the 32 bytes,
the rest. -/
theorem openCmt_false_eq (k : SimKey S) (sid : B32) (x : G2St H) :
    openCmt H false k sid x =
      finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
        ($ᵗ B32 : ProbComp B32) >>= fun c => ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r =>
          pure (c, ({ x with
            kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s), c⟩)
            pend := x.pend.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))
              (H.cmtAns k.tr k.h (fun s => S.commit k.rho (m s)) c r)
            bad := x.bad ||
              (tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome } : G2St H)) := by
  unfold openCmt openAt cmtFill
  refine bind_congr fun m => ?_
  rw [ite_eq_right Bool.false_ne_true]
  simp only [bind_assoc, pure_bind]

/-! ## The signing queries of the game with the draws made early, written out -/

/-- A signing query that is not answered, or does not draw. -/
theorem signC_pure (p : S.Piece) (q : SignQuery S) (y y' : G2St H) (hid : Hid H)
    (a : (signSpec S).Range q) (hb : y.bad = false)
    (hW : signWith (baseOf H (hashPlain H)) (openLazy H)
      (fun k sid c z => revealWith H (hid sid) k sid c z) p q y = pure (a, y'))
    (ha : accepted q a = false) : signC H p q (y, hid) = pure (a, (y', hid)) := by
  unfold signC
  dsimp only
  rw [keepBad_of_not _ _ hb, hW, pure_bind]
  dsimp only
  rw [ha]
  rfl

/-- A signing query that never draws: it is the query of G2, with the family beside. -/
theorem signC_of_not_accepted (p : S.Piece) (q : SignQuery S) (y : G2St H) (hid : Hid H)
    (hb : y.bad = false) (ha : ∀ a, accepted q a = false) :
    signC H p q (y, hid) = (fun r : (signSpec S).Range q × G2St H => (r.1, (r.2, hid))) <$>
      signWith (baseOf H (hashPlain H)) (openLazy H)
        (fun k sid c z => revealWith H (hid sid) k sid c z) p q y := by
  unfold signC
  dsimp only
  rw [keepBad_of_not _ _ hb, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rw [ha]
  rfl

/-- A signing query that is answered and draws, when the query of G2 is one draw followed by
its outcome: the draw, then a fresh value for the session. -/
theorem signC_bind (p : S.Piece) (q : SignQuery S) (y : G2St H) (hid : Hid H)
    (hb : y.bad = false) {γ : Type} (d : ProbComp γ) (f : γ → (signSpec S).Range q × G2St H)
    (hW : signWith (baseOf H (hashPlain H)) (openLazy H)
      (fun k sid c z => revealWith H (hid sid) k sid c z) p q y = d >>= fun c => pure (f c))
    (ha : ∀ c, accepted q (f c).1 = true) :
    signC H p q (y, hid) =
      d >>= fun c => hidDraw H >>= fun h =>
        pure ((f c).1, ((f c).2, Function.update hid (qsid q) h)) := by
  unfold signC
  dsimp only
  rw [keepBad_of_not _ _ hb, hW, bind_assoc]
  refine bind_congr fun c => ?_
  rw [pure_bind, ha c, ite_eq_left rfl]

/-- A `start` that is answered: the 32 bytes, then a fresh value for the session. -/
theorem signC_start_some (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (y : G2St H)
    (hid : Hid H) (k : SimKey S) (hb : y.bad = false) (hk : y.st.key = some k)
    (hs : y.st.sess sid = none) :
    signC H p (.start sid msg ctx) (y, hid) =
      ($ᵗ B32 : ProbComp B32) >>= fun c => hidDraw H >>= fun h =>
        pure ((some c : Option B32), (y.setSess sid (some ⟨msg, ctx, 1, .committed c⟩),
          Function.update hid sid h)) :=
  signC_bind H p (.start sid msg ctx) y hid hb ($ᵗ B32 : ProbComp B32)
    (fun c => ((some c : Option B32), y.setSess sid (some ⟨msg, ctx, 1, .committed c⟩)))
    ((signWith_start_some _ _ _ p sid msg ctx y k hk hs).trans
      ((bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _))) fun _ => rfl

/-- A `next` that is answered: the 32 bytes, then a fresh value for the session. -/
theorem signC_next_some (p : S.Piece) (sid : B32) (y : G2St H) (hid : Hid H) (k : SimKey S)
    (ss : SimSess S) (hb : y.bad = false) (hk : y.st.key = some k)
    (hs : y.st.sess sid = some ss) (hlt : ss.attempt < S.maxAttempts) :
    signC H p (.next sid) (y, hid) =
      ($ᵗ B32 : ProbComp B32) >>= fun c => hidDraw H >>= fun h =>
        pure ((some c : Option B32), (y.setSess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed c }),
          Function.update hid sid h)) :=
  signC_bind H p (.next sid) y hid hb ($ᵗ B32 : ProbComp B32)
    (fun c => ((some c : Option B32), y.setSess sid
      (some { ss with attempt := ss.attempt + 1, phase := .committed c })))
    ((signWith_next_some _ _ _ p sid y k ss hk hs hlt).trans
      ((bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _))) fun _ => rfl

/-- A `round2` on a session that waits: the reveal with the value of the session, then a
fresh value for it. -/
theorem signC_round2_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G2St H)
    (hid : Hid H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hb : y.bad = false) (hk : y.st.key = some k)
    (hs : y.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    signC H p (.round2 sid cmt) (y, hid) =
      hidDraw H >>= fun h' =>
        pure ((some fun s => S.commit k.rho ((hid sid).1 s) : Option (Slot S → S.Rk)),
          ((({ y with
            st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))
              (H.cmtAns k.tr k.h (fun s => S.commit k.rho ((hid sid).1 s)) c (hid sid).2) y.st
            kept := Function.update y.kept sid
              (some ⟨(hid sid).1, fun s => S.commit k.rho ((hid sid).1 s), c⟩)
            bad := y.bad ||
              (y.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))).isSome } :
              G2St H).setSess sid (some ⟨msg, ctx, n,
                .revealed (Function.update cmt k.h c) none
                  (fun s => S.commit k.rho ((hid sid).1 s)) (fun _ => none)⟩)),
            Function.update hid sid h')) := by
  unfold signC
  dsimp only
  rw [keepBad_of_not _ _ hb, signWith_round2_some _ _ _ p sid cmt y k msg ctx n c hk hs]
  rfl

variable {H}

/-! ## The relation of the two states -/

/-- **What ties a state of G2b to a state of the game with the draws made early**, for a
family: the two states of the simulator are one; the flag of the second is down; for a session
that waits, G2b keeps the masks the family holds for it, their commitments and the first
message, and the answer made of the first message and the rest the family holds; for a
session that has revealed the two games keep the same. -/
def RelT (x y : G2St H) (hid : Hid H) : Prop :=
  x.st = y.st ∧ y.bad = false ∧
    ∀ k, x.st.key = some k → ∀ sid,
      (∀ msg ctx n c, x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ →
        x.kept sid = some ⟨(hid sid).1, fun s => S.commit k.rho ((hid sid).1 s), c⟩ ∧
        x.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s)) =
          some (H.cmtAns k.tr k.h (fun s => S.commit k.rho ((hid sid).1 s)) c (hid sid).2)) ∧
      (∀ msg ctx n cmts fd own z,
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ → x.kept sid = y.kept sid)

/-- **The relation of a state of G2b and a state of the game with the draws made early**: the
first has the invariant of G2b, and while its flag is down the two are tied. -/
def RelB (hid : Hid H) (x y : G2St H) : Prop := InvB x ∧ (x.bad = false → RelT x y hid)

/-- A hash query at an input for which no answer is kept away from the table keeps the
invariant. -/
theorem InvB.hashed {x : G2St H} (hx : InvB x) (t : S.ιRO)
    (hneg : ∀ u, x.st.tab t = none → x.pend t = some u → False)
    (r : S.roSpec.Range t × SimState H) (hr : r ∈ support ((simHash H t).run x.st)) :
    InvB ({ x with st := r.2 } : G2St H) := by
  refine hx.frame (fun h => h) (simHash_sess H t x.st r hr) (simHash_key H t x.st r hr) rfl rfl
    fun t' ht' hp' => ?_
  change r.2.tab t' = none
  rcases simHash_tab_cases H t x.st r hr with e | ⟨hn, u, e⟩
  · rw [e]
    exact ht'
  · rw [e, QueryCache.cacheQuery_of_ne _ _ fun he => ?_]
    · exact ht'
    · subst he
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hp'
      exact hneg u' hn hu'

/-- The tie stays when the state of the simulator changes on both sides alike, with the key
and the sessions as they were. -/
theorem RelT.frame_st {x y : G2St H} {hid : Hid H} (hT : RelT x y hid) (st' : SimState H)
    (hk : st'.key = x.st.key) (hs : st'.sess = x.st.sess) :
    RelT ({ x with st := st' } : G2St H) ({ y with st := st' } : G2St H) hid := by
  obtain ⟨-, hyb, htie⟩ := hT
  refine ⟨rfl, hyb, fun k hkk sid => ?_⟩
  change st'.key = some k at hkk
  rw [hk] at hkk
  obtain ⟨hw, hr⟩ := htie k hkk sid
  refine ⟨fun msg ctx n c hss => ?_, fun msg ctx n cmts fd own z hss => ?_⟩
  · change st'.sess sid = _ at hss
    rw [hs] at hss
    exact hw msg ctx n c hss
  · change st'.sess sid = _ at hss
    rw [hs] at hss
    exact hr msg ctx n cmts fd own z hss

/-- Whether a session has revealed its commitments and not yet answered `round3`. -/
def isRevealed : Option (SimSess S) → Bool
  | some ⟨_, _, _, .revealed _ _ _ _⟩ => true
  | _ => false

/-- The tie stays when a session is set, on both sides, to a phase that does not wait; if the
phase is the one after the reveal, the two games must keep the same for it. -/
theorem RelT.setSess {x y : G2St H} {hid : Hid H} (hT : RelT x y hid) (sid : B32)
    (v : Option (SimSess S)) (hv : isCommitted v = false)
    (hrv : isRevealed v = true → x.kept sid = y.kept sid) :
    RelT (x.setSess sid v) (y.setSess sid v) hid := by
  obtain ⟨hst, hyb, htie⟩ := hT
  refine ⟨?_, hyb, fun k hk s => ?_⟩
  · unfold G2St.setSess
    dsimp only
    rw [hst]
  · obtain ⟨hw, hr⟩ := htie k hk s
    refine ⟨fun msg ctx n c hss => ?_, fun msg ctx n cmts fd own z hss => ?_⟩
    · change Function.update x.st.sess sid v s = _ at hss
      rcases eq_or_ne s sid with rfl | hn
      · rw [Function.update_self] at hss
        rw [hss] at hv
        cases hv
      · rw [Function.update_of_ne hn] at hss
        exact hw msg ctx n c hss
    · change Function.update x.st.sess sid v s = _ at hss
      rcases eq_or_ne s sid with rfl | hn
      · rw [Function.update_self] at hss
        exact hrv (by rw [hss]; rfl)
      · rw [Function.update_of_ne hn] at hss
        exact hr msg ctx n cmts fd own z hss

/-- **The tie after the first message of an attempt**: G2b keeps the masks `m`, the first
message `c` and the answer made of `c` and the rest `r`; the family holds `(m, r)` for the
session; the session waits with `c` on both sides. -/
theorem RelT.opened {x y : G2St H} {hid : Hid H} (hT : RelT x y hid) (k : SimKey S)
    (hk : x.st.key = some k) (sid : B32) (m : Slot S → S.Mask) (c : B32) (r : H.Rest)
    (v : SimSess S) (hv : ∃ msg ctx n, v = ⟨msg, ctx, n, .committed c⟩)
    (hfree : (tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome = false) :
    RelT (({ x with
        kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s), c⟩)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))
          (H.cmtAns k.tr k.h (fun s => S.commit k.rho (m s)) c r)
        bad := x.bad || (tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome } :
        G2St H).setSess sid (some v))
      (y.setSess sid (some v)) (Function.update hid sid (m, r)) := by
  obtain ⟨hst, hyb, htie⟩ := hT
  obtain ⟨-, hp0⟩ := tabL_none hfree
  obtain ⟨msg, ctx, n, rfl⟩ := hv
  refine ⟨?_, hyb, fun k' hk' s => ?_⟩
  · unfold G2St.setSess
    dsimp only
    rw [hst]
  · change x.st.key = some k' at hk'
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hr⟩ := htie k hk s
    rcases eq_or_ne s sid with rfl | hn
    · refine ⟨fun msg' ctx' n' c' hss => ?_, fun msg' ctx' n' cmts fd own z hss => ?_⟩
      · change Function.update x.st.sess s _ s = _ at hss
        rw [Function.update_self] at hss
        cases hss
        dsimp only [G2St.setSess]
        rw [show Function.update hid s (m, r) s = (m, r) from Function.update_self _ _ _,
          Function.update_self]
        exact ⟨rfl, QueryCache.cacheQuery_self _ _ _⟩
      · change Function.update x.st.sess s _ s = _ at hss
        rw [Function.update_self] at hss
        cases hss
    · refine ⟨fun msg' ctx' n' c' hss => ?_, fun msg' ctx' n' cmts fd own z hss => ?_⟩
      · change Function.update x.st.sess sid _ s = _ at hss
        rw [Function.update_of_ne hn] at hss
        obtain ⟨e1, e2⟩ := hw msg' ctx' n' c' hss
        dsimp only [G2St.setSess]
        rw [show Function.update hid sid (m, r) s = hid s from Function.update_of_ne hn _ _,
          Function.update_of_ne hn]
        refine ⟨e1, ?_⟩
        rw [QueryCache.cacheQuery_of_ne _ _ fun he => ?_]
        · exact e2
        · have h1 : (x.pend (H.cmtIn k.tr k.h fun s' => S.commit k.rho ((hid s).1 s'))).isSome =
              true := by rw [e2]; rfl
          rw [he, hp0] at h1
          cases h1
      · change Function.update x.st.sess sid _ s = _ at hss
        rw [Function.update_of_ne hn] at hss
        change Function.update x.kept sid _ s = y.kept s
        rw [Function.update_of_ne hn]
        exact hr msg' ctx' n' cmts fd own z hss

/-- **The tie after the reveal of a session that waits**: both games write the same answer
at the input of the commitments, which the table did not hold; the other game now keeps what
G2b keeps; the session is set to a phase that does not wait; the family may hold anything
for it. -/
theorem RelT.revealed {x y : G2St H} {hid : Hid H} (hT : RelT x y hid) (k : SimKey S)
    (hk : x.st.key = some k) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩)
    (htab : x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s)) = none)
    (v : Option (SimSess S)) (hv : isCommitted v = false)
    (h' : (Slot S → S.Mask) × H.Rest) :
    RelT (({ x with
        st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))
          (H.cmtAns k.tr k.h (fun s => S.commit k.rho ((hid sid).1 s)) c (hid sid).2) x.st } :
        G2St H).setSess sid v)
      (({ y with
        st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))
          (H.cmtAns k.tr k.h (fun s => S.commit k.rho ((hid sid).1 s)) c (hid sid).2) y.st
        kept := Function.update y.kept sid
          (some ⟨(hid sid).1, fun s => S.commit k.rho ((hid sid).1 s), c⟩)
        bad := y.bad ||
          (y.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))).isSome } :
        G2St H).setSess sid v) (Function.update hid sid h') := by
  obtain ⟨hst, hyb, htie⟩ := hT
  refine ⟨?_, ?_, fun k' hk' s => ?_⟩
  · unfold G2St.setSess
    dsimp only
    rw [hst]
  · change (y.bad || (y.st.tab _).isSome) = false
    rw [hyb, ← hst, htab]
    rfl
  · change x.st.key = some k' at hk'
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hr⟩ := htie k hk s
    rcases eq_or_ne s sid with rfl | hn
    · refine ⟨fun msg' ctx' n' c' hss => ?_, fun msg' ctx' n' cmts fd own z _ => ?_⟩
      · change Function.update x.st.sess s v s = _ at hss
        rw [Function.update_self] at hss
        rw [hss] at hv
        cases hv
      · change x.kept s = Function.update y.kept s _ s
        rw [Function.update_self]
        exact ((htie k hk s).1 msg ctx n c hs).1
    · refine ⟨fun msg' ctx' n' c' hss => ?_, fun msg' ctx' n' cmts fd own z hss => ?_⟩
      · change Function.update x.st.sess sid v s = _ at hss
        rw [Function.update_of_ne hn] at hss
        dsimp only [G2St.setSess]
        rw [show Function.update hid sid h' s = hid s from Function.update_of_ne hn _ _]
        exact hw msg' ctx' n' c' hss
      · change Function.update x.st.sess sid v s = _ at hss
        rw [Function.update_of_ne hn] at hss
        change x.kept s = Function.update y.kept sid _ s
        rw [Function.update_of_ne hn]
        exact hr msg' ctx' n' cmts fd own z hss

/-- The first states are related, for every family. -/
theorem RelB.init (hid : Hid H) : RelB hid (G2St.init H) (G2St.init H) :=
  ⟨InvB.of_no_sess rfl, fun _ => ⟨rfl, rfl, fun k hk => by cases hk⟩⟩

/-- Two related states with no session are related once the signer is told the key. -/
theorem RelB.setKey {hid : Hid H} {x y : G2St H} (hR : RelB hid x y)
    (hs : x.st.sess = fun _ => none) (k : SimKey S) : RelB hid (x.setKey k) (y.setKey k) := by
  refine ⟨InvB.of_no_sess hs, fun hb => ?_⟩
  obtain ⟨hst, hyb, -⟩ := hR.2 hb
  refine ⟨?_, hyb, fun k' _ sid => ⟨fun msg ctx n c hss => ?_, fun msg ctx n cmts fd own z hss => ?_⟩⟩
  · unfold G2St.setKey
    dsimp only
    rw [hst]
  · change x.st.sess sid = _ at hss
    rw [hs] at hss
    cases hss
  · change x.st.sess sid = _ at hss
    rw [hs] at hss
    cases hss

/-! ## Every step keeps the relation -/

variable (H)

/-- The bad state of G2b, as a predicate. -/
abbrev BadB : G2St H → Prop := fun x => x.bad = true

/-- **One query on the oracles of G2b and of the game with the draws made early**, from
related states. -/
theorem base_rel (hid : Hid H) (t : (unifSpec + S.roSpec).Domain) (x y : G2St H)
    (hx : ¬x.bad = true) (hR : RelB hid x y) :
    RelLe (RelB hid) (BadB H) ((baseOf H (hash2 H false) t).run x)
      ((baseOf H (hashPlain H) t).run y) := by
  have hxb : x.bad = false := Bool.eq_false_iff.mpr hx
  rcases t with n | t
  · change RelLe _ _ ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _))
      ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _))
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact RelLe.bind_same _ fun a _ => RelLe.pure a x y fun _ => hR
  · obtain ⟨hI, hT⟩ := hR
    obtain ⟨hst, hyb, htie⟩ := hT hxb
    change RelLe _ _ ((hash2 H false t).run x) ((hashPlain H t).run y)
    unfold hash2 hashPlain
    rw [keepBad_of_not _ x hxb, keepBad_of_not _ y hyb]
    split
    · refine RelLe.of_bad _ fun z hz => ?_
      rw [ite_eq_right Bool.false_ne_true, support_map] at hz
      obtain ⟨r, -, rfl⟩ := hz
      rfl
    · rename_i hneg
      rw [← hst, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      refine RelLe.bind_same _ fun r hr => RelLe.pure _ _ _ fun _ => ?_
      exact ⟨hI.hashed t hneg r hr, fun _ => RelT.frame_st ⟨hst, hyb, htie⟩ r.2
        (simHash_key H t x.st r hr) (simHash_sess H t x.st r hr)⟩

/-- **A public operation of the scheme on the oracles of the two games**, from related
states. -/
theorem base_run_rel (hid : Hid H) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (x y : G2St H) (h : ¬x.bad = true → RelB hid x y) :
    RelLe (RelB hid) (BadB H) ((simulateQ (baseOf H (hash2 H false)) oa).run x)
      ((simulateQ (baseOf H (hashPlain H)) oa).run y) :=
  RelLe.simulateQ_run _ _ (fun t s s' hs hR => base_rel H hid t s s' hs hR)
    (fun t s hs z hz => base2_mono H false t s hs z hz) oa x y h

/-- The relation with the family as a part of the second state. -/
abbrev RelC : G2St H → G2St H × Hid H → Prop := fun x t => RelB t.2 x t.1

/-- **A signing query of G2b and of the game with the draws made early**, from related states
with the flag of G2b down. -/
theorem sign_rel (p : S.Piece) (q : SignQuery S) (x y : G2St H) (hid : Hid H)
    (hx : x.bad = false) (hR : RelB hid x y) :
    RelLe (RelC H) (BadB H)
      (signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q x)
      (signC H p q (y, hid)) := by
  obtain ⟨hI, hT⟩ := hR
  have hT' := hT hx
  obtain ⟨hst, hyb, htie⟩ := hT'
  obtain ⟨yst, ykept, ypend, ybad⟩ := y
  dsimp only at hst hyb
  subst hst
  subst hyb
  set Y : G2St H := ⟨x.st, ykept, ypend, false⟩ with hY
  have hTY : RelT x Y hid := ⟨rfl, rfl, htie⟩
  have hRY : RelB hid x Y := ⟨hI, fun _ => hTY⟩
  cases q with
  | start sid msg ctx =>
    by_cases hc : ∃ k, x.st.key = some k ∧ x.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signWith_start_some _ _ _ p sid msg ctx x k hk hs,
        signC_start_some H p sid msg ctx Y hid k rfl hk hs, openCmt_false_eq]
      unfold hidDraw
      simp only [bind_assoc, pure_bind]
      refine RelLe.swap_left (RelLe.bind_same _ fun c _ => RelLe.bind_same _ fun m _ =>
        RelLe.bind_same _ fun r _ => RelLe.pure _ _ _ fun _ => ?_)
      exact ⟨hI.opened k hk sid ⟨m, fun s => S.commit k.rho (m s), c⟩ _ msg ctx 1, fun hb =>
        RelT.opened hTY k hk sid m c r _ ⟨msg, ctx, 1, rfl⟩
          (Bool.or_eq_false_iff.mp hb).2⟩
    · rw [signWith_start_none _ _ _ p sid msg ctx x hc,
        signC_pure H p (.start sid msg ctx) Y Y hid none rfl
          (signWith_start_none _ _ _ p sid msg ctx Y hc) rfl]
      exact RelLe.pure _ _ _ fun _ => hRY
  | next sid =>
    by_cases hc : ∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signWith_next_some _ _ _ p sid x k ss hk hs hlt,
          signC_next_some H p sid Y hid k ss rfl hk hs hlt, openCmt_false_eq]
        unfold hidDraw
        simp only [bind_assoc, pure_bind]
        refine RelLe.swap_left (RelLe.bind_same _ fun c _ => RelLe.bind_same _ fun m _ =>
          RelLe.bind_same _ fun r _ => RelLe.pure _ _ _ fun _ => ?_)
        exact ⟨hI.opened k hk sid ⟨m, fun s => S.commit k.rho (m s), c⟩ _ ss.msg ss.ctx
          (ss.attempt + 1), fun hb =>
          RelT.opened hTY k hk sid m c r _ ⟨ss.msg, ss.ctx, ss.attempt + 1, rfl⟩
            (Bool.or_eq_false_iff.mp hb).2⟩
      · rw [signWith_next_last _ _ _ p sid x k ss hk hs hlt,
          signC_pure H p (.next sid) Y _ hid none rfl
            (signWith_next_last _ _ _ p sid Y k ss hk hs hlt) rfl]
        refine RelLe.pure _ _ _ fun _ => ⟨hI.setSess sid _ rfl, fun _ => ?_⟩
        exact RelT.setSess hTY sid _ rfl fun h => absurd h Bool.false_ne_true
    · rw [signWith_next_none _ _ _ p sid x hc,
        signC_pure H p (.next sid) Y Y hid none rfl (signWith_next_none _ _ _ p sid Y hc) rfl]
      exact RelLe.pure _ _ _ fun _ => hRY
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n c, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      obtain ⟨hkp, hpd⟩ := (htie k hk sid).1 msg ctx n c hs
      obtain ⟨r1, e1, -, e3, -⟩ := (hI hx k hk).1 sid msg ctx n c hs
      rw [hkp] at e1
      cases e1
      have hw : writeKept H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s)) x =
          { x with st := (writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s))
            (H.cmtAns k.tr k.h (fun s => S.commit k.rho ((hid sid).1 s)) c (hid sid).2) x.st) } := by
        unfold writeKept
        rw [e3, hpd]
      have hB : signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p
          (.round2 sid cmt) x =
          pure ((some fun s => S.commit k.rho ((hid sid).1 s) : Option (Slot S → S.Rk)),
            (writeKept H (H.cmtIn k.tr k.h fun s => S.commit k.rho ((hid sid).1 s)) x).setSess
              sid (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h c) none
                (fun s => S.commit k.rho ((hid sid).1 s)) (fun _ => none)⟩)) := by
        rw [signWith_round2_some _ _ _ p sid cmt x k msg ctx n c hk hs]
        unfold revealKept
        rw [hkp]
        rfl
      rw [hB, signC_round2_some H p sid cmt Y hid k msg ctx n c rfl hk hs]
      refine RelLe.draw_right _ fun h' _ => RelLe.pure _ _ _ fun _ => ⟨?_, fun _ => ?_⟩
      · exact hI.reveal k hk sid (by rw [hs]; rfl) _ hkp _ rfl
      · rw [hw]
        exact RelT.revealed hTY k hk sid msg ctx n c hs e3
          (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h c) none
            (fun s => S.commit k.rho ((hid sid).1 s)) (fun _ => none)⟩) rfl h'
    · rw [signWith_round2_none _ _ _ p sid cmt x hc,
        signC_pure H p (.round2 sid cmt) Y Y hid none rfl
          (signWith_round2_none _ _ _ p sid cmt Y hc) rfl]
      exact RelLe.pure _ _ _ fun _ => hRY
  | round3 sid w =>
    rw [signC_of_not_accepted H p (.round3 sid w) Y hid rfl fun _ => rfl]
    refine RelLe.map_right (R := RelB hid) ?_ (fun t => (t, hid)) fun _ _ h => h
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
      have hke : ykept sid = some r1 :=
        ((htie k hk sid).2 msg ctx n cmts fd own z hs).symm.trans hkp
      rw [signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 hk hs hkp,
        signWith_round3_some _ _ _ p sid w Y k msg ctx n cmts fd own z r1 hk hs hke]
      refine RelLe.bind (base_run_rel H hid _ x Y fun _ => hRY)
        (fun a s t _ hs' hR' => RelLe.pure _ _ _ fun _ => ?_) fun z hz w' hw' => ?_
      · rcases a with _ | zs
        · exact ⟨hR'.1.setSess sid _ rfl, fun hb => (hR'.2 hb).setSess sid _ rfl
            fun h => absurd h Bool.false_ne_true⟩
        · exact ⟨hR'.1.setSess sid _ rfl, fun hb => (hR'.2 hb).setSess sid _ rfl
            fun h => absurd h Bool.false_ne_true⟩
      · erw [support_pure, Set.mem_singleton_iff] at hw'
        rw [hw']
        exact hz
    · have hc' : ¬∃ k msg ctx n cmts fd own z r1, Y.st.key = some k ∧
          Y.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
          Y.kept sid = some r1 := by
        rintro ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩
        exact hc ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs,
          ((htie k hk sid).2 msg ctx n cmts fd own z hs).trans hkp⟩
      rw [signWith_round3_none _ _ _ p sid w x hc, signWith_round3_none _ _ _ p sid w Y hc']
      exact RelLe.pure _ _ _ fun _ => hRY
  | finish sid zz =>
    rw [signC_of_not_accepted H p (.finish sid zz) Y hid rfl fun _ => rfl]
    refine RelLe.map_right (R := RelB hid) ?_ (fun t => (t, hid)) fun _ _ h => h
    by_cases hc : ∃ k msg ctx n w zOwn, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn hk hs,
        signWith_finish_some _ _ _ p sid zz Y k msg ctx n w zOwn hk hs]
      refine RelLe.bind (base_run_rel H hid _ x Y fun _ => hRY)
        (fun a s t _ hs' hR' => RelLe.pure _ _ _ fun _ => ?_) fun z hz w' hw' => ?_
      · exact ⟨hR'.1.setSess sid _ rfl, fun hb => (hR'.2 hb).setSess sid _ rfl
          fun h => absurd h Bool.false_ne_true⟩
      · erw [support_pure, Set.mem_singleton_iff] at hw'
        rw [hw']
        exact hz
    · rw [signWith_finish_none _ _ _ p sid zz x hc, signWith_finish_none _ _ _ p sid zz Y hc]
      exact RelLe.pure _ _ _ fun _ => hRY

/-- The relation of the two states of the second stage: the record of the game is the same,
and the states are related for the family that the second carries. -/
abbrev RelM : SimTrack S × G2St H → (SimTrack S × G2St H) × Hid H → Prop :=
  fun s t => s.1 = t.1.1 ∧ RelB t.2 s.2 t.1.2

/-- **One query of the adversary against the signer of G2b and in the game with the draws
made early**, from related states. -/
theorem main_rel (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (s' : (SimTrack S × G2St H) × Hid H) (hs : ¬s.2.bad = true) (hR : RelM H s s') :
    RelLe (RelM H) (fun s : SimTrack S × G2St H => s.2.bad = true)
      ((simRunImpl (simB H p) t).run s) ((mainC H p t).run s') := by
  obtain ⟨⟨tr', y⟩, hid⟩ := s'
  obtain ⟨htr, hRB⟩ := hR
  dsimp only at htr hRB
  subst htr
  rcases t with t | q
  · rw [sim2_run_inl]
    exact RelLe.map (base_rel H hid t s.2 y hs hRB)
      (fun a => (a.1, (s.1, a.2))) (fun a => (a.1, ((s.1, a.2), hid))) (fun _ h => h)
      fun a x1 y1 _ _ h1 => ⟨rfl, fun _ => ⟨rfl, h1⟩⟩
  · rw [sim2_run_inr, keepBad_of_not _ s.2 (Bool.eq_false_iff.mpr hs)]
    exact RelLe.map (sign_rel H p q s.2 y hid (Bool.eq_false_iff.mpr hs) hRB)
      (fun a => (a.1, (s.1.after q, a.2))) (fun a => (a.1, ((s.1.after q, a.2.1), a.2.2)))
      (fun _ h => h) fun a x1 y1 _ _ h1 => ⟨rfl, fun _ => ⟨rfl, h1⟩⟩

/-! ## The games -/

/-- **The game G2b against the game with the draws made early, for a given family**: G2b is
compared with it on the runs in which the flag of G2b is down, and there the flag of the other
game is down. -/
theorem g2b_rel_g2cWith (A : IdealAdversary S) (hid : Hid H) :
    RelLe (fun (_ : G2St H) (y : G2St H) => y.bad = false) (BadB H) (g2bRun H A)
      (g2cWith H A hid) := by
  unfold g2bRun g2cWith
  rw [game2_eq]
  refine RelLe.bind_same _ fun rho _ => ?_
  refine RelLe.bind (R := RelB hid) (bad := BadB H)
    (base_run_rel H hid (A.choose rho) _ _ fun _ => RelB.init hid)
    (fun a s t hm hs hR => ?_) (fun z hz w hw => tail2_mono H false A rho z hz w hw)
  obtain ⟨i1, -, -⟩ := base2_run_inert H false _ _ (a, s) hm
  unfold tail2
  refine RelLe.bind_same _ fun piece _ => ?_
  have hmono : ∀ y : (S.Msg × S.Ctx × S.Sig) × (SimTrack S × G2St H), y.2.2.bad = true →
      ∀ w ∈ support ((simulateQ (baseOf H (hash2 H false))
        (S.mldsa.verify (S.publicKey rho (keySum A a.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
        (pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2) :
          ProbComp (Bool × G2St H))), w.2.bad = true := fun y hy w hw => by
    obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact base2_run_mono H false _ _ hy v hv
  refine RelLe.bind (R := RelM H) (bad := fun s : SimTrack S × G2St H => s.2.bad = true)
    (RelLe.simulateQ_run (simRunImpl (simB H piece)) (mainC H piece)
      (fun t s s' hs hR => main_rel H piece t s s' hs hR)
      (fun t s hs z hz => sim2_mono H _ (base2_mono H false) _ _ piece t s hs z hz) _ _ _
      fun _ => ⟨rfl, RelB.setKey hR (i1.trans rfl) _⟩)
    (fun out s2 t2 _ hs2 hR2 => ?_) (fun z hz w hw => hmono z hz w hw)
  rw [bind_pure_comp, bind_pure_comp]
  refine RelLe.map (base_run_rel H t2.2 _ s2.2 t2.1.2 fun _ => hR2.2) _ _ (fun _ h => h)
    fun a x1 y1 _ hx1 h1 => ⟨?_, fun _ => (h1.2 (Bool.eq_false_iff.mpr hx1)).2.1⟩
  change (a && !decide ((out.1, out.2.1) ∈ s2.1.signed)) =
    (a && !decide ((out.1, out.2.1) ∈ t2.1.1.signed))
  rw [hR2.1]

/-- An event that is false has probability 0. -/
theorem prEvent_pure_false {p : Prop} (h : ¬p) : prEvent (pure p : ProbComp Prop) = 0 := by
  have e := prEvent_eq_zero_of_forall_mem_support (pure () : ProbComp Unit) (fun _ => p)
    fun _ _ hp => h hp
  rwa [map_pure] at e

/-- **G2b against the game with the draws made early**: G2b is won with its flag down at
most as often as that game is won with its flag down. -/
theorem g2b_good_le_g2c (A : IdealAdversary S) :
    Pr{let z ← g2bRun H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g2cRun H A}[z.1 = true ∧ ¬z.2.bad = true] := by
  have key : ∀ hid : Hid H,
      prEvent (g2bRun H A >>= fun z => pure (z.1 = true ∧ ¬z.2.bad = true)) ≤
        prEvent (g2cWith H A hid >>= fun z => pure (z.1 = true ∧ ¬z.2.bad = true)) := fun hid =>
    g2b_rel_g2cWith H A hid _ _ (fun z hz => prEvent_pure_false fun h => h.2 hz)
      fun a s t _ hs ht => le_of_eq (congrArg (fun q : Prop => prEvent (pure q : ProbComp Prop))
        (propext ⟨fun h => ⟨h.1, by rw [ht]; exact Bool.false_ne_true⟩, fun h => ⟨h.1, hs⟩⟩))
  have e : ∀ m : ProbComp (Bool × G2St H), Pr{let z ← m}[z.1 = true ∧ ¬z.2.bad = true] =
      prEvent (m >>= fun z => pure (z.1 = true ∧ ¬z.2.bad = true)) := fun m => by
    rw [bind_pure_comp]
  rw [e, e]
  unfold g2cRun
  rw [bind_assoc, ← OracleComp.prEvent_bind_const (drawAll (hidDraw H) : ProbComp (Hid H))
    (g2bRun H A >>= fun z => pure (z.1 = true ∧ ¬z.2.bad = true))]
  exact prEvent_bind_mono_of_support _ _ _ fun hid _ => key hid

/-- **The game G2b against the game G2** (`Sim/Plan.md`, G2, step 2): G2b is won with its
flag down at most as often as G2 is won with its flag down. The draws of the masks and of the
rest of every attempt are moved from its `start` to its `round2`. No hypothesis. -/
theorem g2b_good_le_g2 (A : IdealAdversary S) :
    Pr{let z ← g2bRun H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] :=
  (g2b_good_le_g2c H A).trans (le_of_eq (g2c_eq_g2 H A _))

/-- **The game G1' against the game G2, with the flag of G2b as the additive term**
(`Sim/Plan.md`, G2, steps 1 and 2 together): G1' is won at most as often as G2 is won with
its flag down, plus the probability that the flag of G2b is raised. No hypothesis. The
probability of the flag of G2b is not bounded here. -/
theorem g1Run_le_g2_add_flag (A : IdealAdversary S) :
    Pr{let b ← g1Run H A}[b = true] ≤
      Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] +
        Pr{let z ← g2bRun H A}[z.2.bad = true] :=
  (g1Run_le_g2b H A).trans (add_le_add (g2b_good_le_g2 H A) le_rfl)

end Group101Proof
