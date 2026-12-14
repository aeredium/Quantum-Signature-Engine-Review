import Group101Proof.Sim.G5Rel

/-!
# The signing queries of G4 and of `g5Run`, but `round2`

`Sim/PlanG5.md`, sections 1 (d) and 3. A `start`, a `next`, a `round3` and a `finish` of the
game G4 and of the game `g5Run`, from related states, give the same answer and related states
unless the state of G4 is then bad (`Bad5`). None of the four changes what `g5Run` keeps
between rounds 2 and 3.

* `simSignD_start_none`, `simSignD_start_some`, `simSignD_next_some`, `simSignD_next_last`,
  `simSignD_next_none`, `simSignD_round3_some`, `simSignD_round3_none`,
  `simSignD_finish_some`, `simSignD_finish_none`: the queries of the simulator written out;
* `conv5_some`, `conv5_responded`, `conv5_committed`: the phase of a session as the simulator
  keeps it;
* `Bad5.keep_setSess`, `Bad5.mark`: the bad state stays through what a query notes;
* `simulateQ_finMapM_pure`, `challenge_run_kept`, `signSlots_run_kept`: the slots of `round3`
  in G4, where the table holds the answer of the message hash and the seeds written: every
  slot is answered with the response that `sign5` computes from the seed and the mask kept,
  and the state stays. This is where the shape of the response is used (`respond_eq_testZ`);
* `start_rel5`, `next_rel5`, `finish_rel5`, `round3_rel5`: the four queries.

No hypothesis is used. The laws of `HashShape` used are `challenge_eq` and `seedRead_seedAns`;
of `RejShape`, `respond_eq`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S} (F : RejShape S)

/-! ## The queries of the simulator, written out -/

theorem simSignD_start_none (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (msg : S.Msg) (ctx : S.Ctx) (st : SimState H) (hs : st.sess sid = none) :
    (simSignD H F D (.start sid msg ctx)).run st =
      ($ᵗ B32 : ProbComp B32) >>= fun c =>
        pure ((some c : Option B32), ({ st with
          cmtSeen := c :: st.cmtSeen
          failed := st.failed || decide (c ∈ st.cmtSeen)
          sess := Function.update st.sess sid (some ⟨msg, ctx, 1, .committed c⟩) } :
            SimState H)) := by
  change (simSignD H F D (.start sid msg ctx)) st = _
  unfold simSignD
  dsimp only
  rw [hs]
  change ((($ᵗ B32 : ProbComp B32) >>= fun c =>
    (pure (c, _) : ProbComp (B32 × SimState H))) >>= _) = _
  rw [bind_assoc]
  refine bind_congr fun c => ?_
  rw [pure_bind]
  rfl

theorem simSignD_start_some (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (msg : S.Msg) (ctx : S.Ctx) (st : SimState H) (v : SimSess S) (hs : st.sess sid = some v) :
    (simSignD H F D (.start sid msg ctx)).run st = pure (none, st) := by
  change (simSignD H F D (.start sid msg ctx)) st = _
  unfold simSignD
  dsimp only
  rw [hs]
  rfl

theorem simSignD_next_some (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (st : SimState H) (v : SimSess S) (hs : st.sess sid = some v)
    (hlt : v.attempt < S.maxAttempts) :
    (simSignD H F D (.next sid)).run st =
      ($ᵗ B32 : ProbComp B32) >>= fun c =>
        pure ((some c : Option B32), ({ st with
          cmtSeen := c :: st.cmtSeen
          failed := st.failed || decide (c ∈ st.cmtSeen)
          sess := Function.update st.sess sid
            (some { v with attempt := v.attempt + 1, phase := .committed c }) } :
            SimState H)) := by
  change (simSignD H F D (.next sid)) st = _
  unfold simSignD
  dsimp only
  rw [hs]
  dsimp only
  rw [ite_eq_left hlt]
  change ((($ᵗ B32 : ProbComp B32) >>= fun c =>
    (pure (c, _) : ProbComp (B32 × SimState H))) >>= _) = _
  rw [bind_assoc]
  refine bind_congr fun c => ?_
  rw [pure_bind]
  rfl

theorem simSignD_next_last (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (st : SimState H) (v : SimSess S) (hs : st.sess sid = some v)
    (hlt : ¬v.attempt < S.maxAttempts) :
    (simSignD H F D (.next sid)).run st =
      pure (none, ({ st with
        sess := Function.update st.sess sid (some { v with phase := .closed }) } :
          SimState H)) := by
  change (simSignD H F D (.next sid)) st = _
  unfold simSignD
  dsimp only
  rw [hs]
  dsimp only
  rw [ite_eq_right hlt]
  rfl

theorem simSignD_next_none (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (st : SimState H) (hs : st.sess sid = none) :
    (simSignD H F D (.next sid)).run st = pure (none, st) := by
  change (simSignD H F D (.next sid)) st = _
  unfold simSignD
  dsimp only
  rw [hs]
  rfl

theorem simSignD_finish_some (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (st : SimState H) (k : SimKey S) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk) (zOwn : Slot S → Option S.Resp)
    (hk : st.key = some k) (hs : st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    (simSignD H F D (.finish sid zz)).run st =
      (simulateQ (simBase H)
          (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run st >>= fun r =>
        pure (r.1, ({ r.2 with
          sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) } : SimState H)) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (simSignD H F D (.finish sid zz)) _ = _
  unfold simSignD
  dsimp only
  simp only [hs]
  rfl

theorem simSignD_finish_none (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (st : SimState H)
    (hne : ¬∃ k msg ctx n w zOwn, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    (simSignD H F D (.finish sid zz)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (simSignD H F D (.finish sid zz)) _ = _
  unfold simSignD
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _
    · rfl
    · rfl
    · exact absurd ⟨k, m', c', n', w, z, rfl, hs⟩ hne
    · rfl

/-- What a `round3` query of the simulator does after the check of the three hashes. -/
def r3After (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (found : Option (Party → Slot S → S.Rk)) (w' : Party → Slot S → S.Rk)
    (z : Slot S → Option S.Mask) (r : Bool × SimState H) :
    ProbComp (Option (Slot S → Option S.Resp) × SimState H) :=
  if r.1 = true then
    match found with
    | some ws =>
      if w' = ws then
        pure (some (fun s => (z s).map F.out), { r.2 with
          sess := Function.update r.2.sess sid
            (some ⟨msg, ctx, n, .responded w' (fun s => (z s).map F.out)⟩) })
      else
        pure (none, { r.2 with
          failed := true
          sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) })
    | none =>
      pure (none, { r.2 with
        failed := true
        sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) })
  else
    pure (none, { r.2 with
      sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) })

theorem simSignD_round3_some (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (w : Party → Slot S → S.Rk) (st : SimState H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (cmts : Party → B32) (found : Option (Party → Slot S → S.Rk)) (ownW : Slot S → S.Rk)
    (z : Slot S → Option S.Mask) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩) :
    (simSignD H F D (.round3 sid w)).run st =
      (simulateQ (simBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh))).run st >>= fun r =>
        r3After F sid msg ctx n found (Function.update w k.h ownW) z r := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (simSignD H F D (.round3 sid w)) _ = _
  unfold simSignD
  dsimp only
  simp only [hs]
  refine bind_congr fun r => ?_
  rcases r with ⟨ok, st1⟩
  unfold r3After
  cases ok <;> rfl

theorem simSignD_round3_none (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (sid : B32)
    (w : Party → Slot S → S.Rk) (st : SimState H)
    (hne : ¬∃ k msg ctx n cmts found ownW z, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩) :
    (simSignD H F D (.round3 sid w)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (simSignD H F D (.round3 sid w)) _ = _
  unfold simSignD
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w0, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w0, z⟩ | _
    · rfl
    · exact absurd ⟨k, m', c', n', cm, found, own, z, rfl, hs⟩ hne
    · rfl
    · rfl

/-! ## The phase of a session as the simulator keeps it -/

/-- A session as the simulator keeps it has the message, the context string and the number of
the attempt that it had. -/
theorem conv5_some (fd : Option (Party → Slot S → S.Rk)) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (ph : SimPhase S) : ∃ ph', conv5 fd (some ⟨msg, ctx, n, ph⟩) = some ⟨msg, ctx, n, ph'⟩ := by
  rcases ph with c | ⟨cmts, f0, own, z⟩ | ⟨w, z⟩ | _
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A session that the simulator keeps as one that has responded has responded. -/
theorem conv5_responded (fd : Option (Party → Slot S → S.Rk)) (v : Option (SimSess S))
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk) (zOwn : Slot S → Option S.Resp)
    (h : conv5 fd v = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    v = some ⟨msg, ctx, n, .responded w zOwn⟩ := by
  rcases v with _ | ⟨m', c', n', ph⟩
  · cases h
  · rcases ph with c | ⟨cmts, f0, own, z⟩ | ⟨w0, z⟩ | _
    · cases h
    · cases h
    · exact h
    · cases h

/-- A session that the simulator keeps as one that waits for its `round2` waits for it. -/
theorem conv5_committed (fd : Option (Party → Slot S → S.Rk)) (v : Option (SimSess S))
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (h : conv5 fd v = some ⟨msg, ctx, n, .committed c⟩) :
    v = some ⟨msg, ctx, n, .committed c⟩ := by
  rcases v with _ | ⟨m', c', n', ph⟩
  · cases h
  · rcases ph with c0 | ⟨cmts, f0, own, z⟩ | ⟨w0, z⟩ | _
    · exact h
    · cases h
    · cases h
    · cases h

/-- A session that the simulator keeps as one that has revealed has revealed, and the
simulator keeps the vectors found beside the state of G4. -/
theorem conv5_revealed (fd : Option (Party → Slot S → S.Rk)) (v : Option (SimSess S))
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (found : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (h : conv5 fd v = some ⟨msg, ctx, n, .revealed cmts found own z⟩) :
    found = fd ∧ ∃ f0, v = some ⟨msg, ctx, n, .revealed cmts f0 own z⟩ := by
  rcases v with _ | ⟨m', c', n', ph⟩
  · cases h
  · rcases ph with c0 | ⟨cm, f0, own0, z0⟩ | ⟨w0, z0⟩ | _
    · cases h
    · cases h
      exact ⟨rfl, f0, rfl⟩
    · cases h
    · cases h

/-! ## The bad state through what a query notes -/

/-- The bad state stays when a session is set and the flag of G2 of another state is kept. -/
theorem Bad5.keep_setSess {z : G3St H} (h : Bad5 z) (y : G3St H) (sid : B32)
    (v : Option (SimSess S)) : Bad5 (y.keep (z.setSess sid v)) :=
  Bad5.mono (y := z) ⟨⟨fun hb => by
    change (y.g.bad || z.g.bad) = true
    rw [hb]
    exact Bool.or_true _, id, id⟩, id⟩ ⟨List.suffix_refl _, le_refl _, le_refl _⟩ h

/-- The bad state stays when the flag `late` is noted. -/
theorem Bad5.mark {z : G3St H} (h : Bad5 z) (ok : Bool) : Bad5 (z.mark ok) :=
  Bad5.mono (y := z) ⟨⟨id, id, fun hl => by
    change (z.late || !ok) = true
    rw [hl]
    rfl⟩, id⟩ ⟨List.suffix_refl _, le_refl _, le_refl _⟩ h

/-! ## `start`, `next` and `finish` -/

/-- **A `start` in G4 and in `g5Run`**, from related states. -/
theorem start_rel5 (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (y : G3St H)
    (kp : Kept H) (hK : KeptOK y kp) (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p (.start sid msg ctx) y)
      ((sign5 H F p (.start sid msg ctx)).run (proj5 y, kp)) := by
  obtain ⟨k, hk⟩ := hkey
  change RelLe _ _ ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) y.g)
    ((fun r : Option B32 × SimState H => (r.1, (r.2, kp))) <$>
      (simSignD H F (fun _ => nullDraw H) (.start sid msg ctx)).run (proj5 y))
  rcases hs : y.g.st.sess sid with _ | v
  · have hs5 : (proj5 y).sess sid = none := by
      change conv5 _ (y.g.st.sess sid) = none
      rw [hs]
      rfl
    rw [signG_start_some H p sid msg ctx y.g k hk hs,
      simSignD_start_none F _ sid msg ctx _ hs5, map_bind, map_bind]
    refine RelLe.bind_same _ fun c _ => ?_
    rw [map_pure, map_pure]
    refine RelLe.pure _ _ _ fun hb => ⟨?_, ?_, ⟨k, hk⟩⟩
    · obtain ⟨-, hhit, -, -, -⟩ := Bad5.down hb
      change (y.hit || decide (c ∈ y.seen)) = false at hhit
      refine simState_ext rfl rfl rfl rfl rfl ?_ ?_
      · exact (sess5_update (y := y)
          (y' := y.see (some c) (y.g.kb (y.g.setSess sid (some ⟨msg, ctx, 1, .committed c⟩))))
          sid _ rfl (fun _ _ => rfl)).symm
      · change (false || decide (c ∈ y.seen)) = false
        rw [(Bool.or_eq_false_iff.mp hhit).2]
        rfl
    · exact hK.setSess sid _ rfl rfl rfl rfl rfl (fun _ _ h => h)
  · have hc : ¬∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none := fun ⟨_, _, h⟩ => by
      rw [hs] at h
      cases h
    obtain ⟨m0, c0, n0, ph⟩ := v
    obtain ⟨ph', hph⟩ := conv5_some (y.found sid) m0 c0 n0 ph
    have hs5 : (proj5 y).sess sid = some ⟨m0, c0, n0, ph'⟩ := by
      change conv5 _ (y.g.st.sess sid) = _
      rw [hs]
      exact hph
    rw [signG_start_none H p sid msg ctx y.g hc, simSignD_start_some F _ sid msg ctx _ _ hs5,
      map_pure, map_pure]
    exact RelLe.pure _ _ _ fun _ => ⟨rfl, hK, ⟨k, hk⟩⟩

/-- **A `next` in G4 and in `g5Run`**, from related states. -/
theorem next_rel5 (p : S.Piece) (sid : B32) (y : G3St H) (kp : Kept H) (hK : KeptOK y kp)
    (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p (.next sid) y)
      ((sign5 H F p (.next sid)).run (proj5 y, kp)) := by
  obtain ⟨k, hk⟩ := hkey
  change RelLe _ _ ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.next sid) y.g)
    ((fun r : Option B32 × SimState H => (r.1, (r.2, kp))) <$>
      (simSignD H F (fun _ => nullDraw H) (.next sid)).run (proj5 y))
  rcases hs : y.g.st.sess sid with _ | v
  · have hs5 : (proj5 y).sess sid = none := by
      change conv5 _ (y.g.st.sess sid) = none
      rw [hs]
      rfl
    have hc : ¬∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss := fun ⟨_, _, _, h⟩ => by
      rw [hs] at h
      cases h
    rw [signG_next_none H p sid y.g hc, simSignD_next_none F _ sid _ hs5, map_pure, map_pure]
    exact RelLe.pure _ _ _ fun _ => ⟨rfl, hK, ⟨k, hk⟩⟩
  · obtain ⟨m0, c0, n0, ph⟩ := v
    obtain ⟨ph', hph⟩ := conv5_some (y.found sid) m0 c0 n0 ph
    have hs5 : (proj5 y).sess sid = some ⟨m0, c0, n0, ph'⟩ := by
      change conv5 _ (y.g.st.sess sid) = _
      rw [hs]
      exact hph
    by_cases hlt : n0 < S.maxAttempts
    · rw [signG_next_some H p sid y.g k ⟨m0, c0, n0, ph⟩ hk hs hlt,
        simSignD_next_some F _ sid _ ⟨m0, c0, n0, ph'⟩ hs5 hlt, map_bind, map_bind]
      refine RelLe.bind_same _ fun c _ => ?_
      rw [map_pure, map_pure]
      refine RelLe.pure _ _ _ fun hb => ⟨?_, ?_, ⟨k, hk⟩⟩
      · obtain ⟨-, hhit, -, -, -⟩ := Bad5.down hb
        change (y.hit || decide (c ∈ y.seen)) = false at hhit
        refine simState_ext rfl rfl rfl rfl rfl ?_ ?_
        · exact (sess5_update (y := y)
            (y' := y.see (some c) (y.g.kb (y.g.setSess sid (some ⟨m0, c0, n0 + 1, .committed c⟩))))
            sid _ rfl (fun _ _ => rfl)).symm
        · change (false || decide (c ∈ y.seen)) = false
          rw [(Bool.or_eq_false_iff.mp hhit).2]
          rfl
      · exact hK.setSess sid _ rfl rfl rfl rfl rfl (fun _ _ h => h)
    · rw [signG_next_last H p sid y.g k ⟨m0, c0, n0, ph⟩ hk hs hlt,
        simSignD_next_last F _ sid _ ⟨m0, c0, n0, ph'⟩ hs5 hlt, map_pure, map_pure]
      refine RelLe.pure _ _ _ fun _ => ⟨?_, ?_, ⟨k, hk⟩⟩
      · refine simState_ext rfl rfl rfl rfl rfl ?_ rfl
        exact (sess5_update (y := y)
          (y' := y.see none (y.g.kb (y.g.setSess sid (some ⟨m0, c0, n0, .closed⟩))))
          sid _ rfl (fun _ _ => rfl)).symm
      · exact hK.setSess sid _ rfl rfl rfl rfl rfl (fun _ _ h => h)

/-- **A `finish` in G4 and in `g5Run`**, from related states. -/
theorem finish_rel5 (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (y : G3St H) (kp : Kept H) (hK : KeptOK y kp) (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p (.finish sid zz) y)
      ((sign5 H F p (.finish sid zz)).run (proj5 y, kp)) := by
  obtain ⟨k0, hk0⟩ := hkey
  change RelLe _ _ (sign3 H true p (.finish sid zz) y)
    ((fun r : Option S.Sig × SimState H => (r.1, (r.2, kp))) <$>
      (simSignD H F (fun _ => nullDraw H) (.finish sid zz)).run (proj5 y))
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    have hs5 : (proj5 y).sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩ := by
      change conv5 _ (y.g.st.sess sid) = _
      rw [hs]
      rfl
    rw [sign3_finish_some H true p sid zz y k msg ctx n w zOwn hk hs,
      simSignD_finish_some F _ sid zz (proj5 y) k msg ctx n w zOwn hk hs5, map_bind]
    refine RelLe.bind (base_run_rel5 (sess5 y) _ y) (fun a s t hm _ hR => ?_)
      (fun z hz w' hw' => ?_)
    · have b := base3_run_base3 H _ y (a, s) hm
      rw [hR, map_pure]
      refine RelLe.pure _ _ _ fun _ => ⟨?_, ?_, ⟨k, b.key.trans hk⟩⟩
      · refine simState_ext rfl rfl rfl rfl rfl ?_ rfl
        refine (sess5_update (y := y) (y' := y.keep (s.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
          sid (some ⟨msg, ctx, n, .closed⟩) ?_ (fun s' _ => congrFun b.found s')).symm
        change Function.update s.g.st.sess sid _ = _
        rw [b.sess]
      · refine hK.setSess sid (some ⟨msg, ctx, n, .closed⟩) rfl ?_ b.key b.found b.kept b.tab
        change Function.update s.g.st.sess sid _ = _
        rw [b.sess]
    · rw [mem_pure_eq hw']
      exact hz.keep_setSess y sid _
  · have hc5 : ¬∃ k msg ctx n w zOwn, (proj5 y).key = some k ∧
        (proj5 y).sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩ :=
      fun ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ =>
        hc ⟨k, msg, ctx, n, w, zOwn, hk, conv5_responded _ _ msg ctx n w zOwn hs⟩
    rw [sign3_finish_none H true p sid zz y hc, simSignD_finish_none F _ sid zz _ hc5, map_pure]
    exact RelLe.pure _ _ _ fun _ => ⟨rfl, hK, ⟨k0, hk0⟩⟩

/-! ## The slots of `round3` where the table holds the seeds written -/

/-- An operation run for every index, each of which gives one result and leaves the state,
gives the family of the results and leaves the state. -/
theorem simulateQ_finMapM_pure {α : Type} :
    ∀ (n : ℕ) (f : Fin n → SchemeComp S α) (g : Fin n → α) (y : G3St H),
      (∀ i, (simulateQ (base3 H) (f i)).run y = pure (g i, y)) →
      (simulateQ (base3 H) (finMapM n f)).run y = pure (g, y)
  | 0, f, g, y, _ => by
    change (simulateQ (base3 H) (pure Fin.elim0 : SchemeComp S _)).run y = _
    rw [simulateQ_pure]
    exact congrArg (fun h : Fin 0 → α => (pure (h, y) : ProbComp _)) (funext fun i => i.elim0)
  | n + 1, f, g, y, hf => by
    change (simulateQ (base3 H) (f 0 >>= fun a => finMapM n (fun i => f i.succ) >>= fun rest =>
      pure (Fin.cons (α := fun _ => α) a rest))).run y = _
    rw [simulateQ_bind, StateT.run_bind, hf 0, pure_bind, simulateQ_bind, StateT.run_bind,
      simulateQ_finMapM_pure n (fun i => f i.succ) (fun i => g i.succ) y (fun i => hf i.succ),
      pure_bind, simulateQ_pure]
    exact congrArg (fun h : Fin (n + 1) → α => (pure (h, y) : ProbComp _)) (Fin.cons_self_tail g)

/-- **The challenge of a slot where the table holds its two inputs**: it is the challenge of
the answer that the table holds at the input of the challenge hash, and the state stays. -/
theorem challenge_run_kept (tr : B64) (msg : S.Msg) (ctx : S.Ctx) (w : S.Rk) (y : G3St H)
    (a : S.roSpec.Range (H.muIn tr msg ctx))
    (b : S.roSpec.Range (H.chalIn (H.muRead tr msg ctx a) (H.high w)))
    (ha : y.g.st.tab (H.muIn tr msg ctx) = some a)
    (hb : y.g.st.tab (H.chalIn (H.muRead tr msg ctx a) (H.high w)) = some b) :
    (simulateQ (base3 H) (S.challenge tr msg ctx w)).run y =
      pure (H.ball (H.seedRead (H.muRead tr msg ctx a) (H.high w) b), y) := by
  rw [H.challenge_eq, simulateQ_bind, StateT.run_bind, base3_roQuery, hash3_run_some H _ y a ha,
    G3St.see_none_kb, pure_bind, simulateQ_bind, StateT.run_bind, base3_roQuery,
    hash3_run_some H _ y b hb, G3St.see_none_kb, pure_bind, simulateQ_pure]
  rfl

/-- **The slots of `round3` in G4, where the table holds the answer of the message hash and
the seeds written** (`Sim/PlanG5.md`, 1 (d3)): every slot is answered with the part sent of
the tested full response of the seed and the mask kept, which is what `sign5` sends, and the
state stays. The response of the scheme is the tested full response by the shape `F`. -/
theorem signSlots_run_kept (k : SimKey S) (p : S.Piece) (msg : S.Msg) (ctx : S.Ctx)
    (mask : Slot S → S.Mask) (ws : Party → Slot S → S.Rk) (d : Slot S → H.Seed × S.Mask)
    (y : G3St H) (a : S.roSpec.Range (H.muIn k.tr msg ctx))
    (ha : y.g.st.tab (H.muIn k.tr msg ctx) = some a)
    (hsl : ∀ s : Slot S, y.g.st.tab (H.chalIn (H.muRead k.tr msg ctx a)
        (H.high (ws 0 s + ws 1 s + ws 2 s))) =
      some (H.seedAns (H.muRead k.tr msg ctx a) (H.high (ws 0 s + ws 1 s + ws 2 s)) (d s).1))
    (hm : ∀ s, mask s = (d s).2) :
    (simulateQ (base3 H) (signSlots S (keyOf k p) msg ctx mask ws)).run y =
      pure (fun s => (testZ H F p (d s)).map F.out, y) := by
  unfold signSlots
  refine simulateQ_finMapM_pure S.slots _ _ y fun s => ?_
  rw [simulateQ_bind, StateT.run_bind]
  change (simulateQ (base3 H) (S.challenge k.tr msg ctx (ws 0 s + ws 1 s + ws 2 s))).run y >>=
    _ = _
  rw [challenge_run_kept k.tr msg ctx _ y a _ ha (hsl s), pure_bind, H.seedRead_seedAns]
  change (simulateQ (base3 H) (liftM (S.respond (H.ball (d s).1) p (mask s)) :
    SchemeComp S (Option S.Resp))).run y = _
  rw [hm s, respond_eq_testZ H F p (d s)]
  rfl

/-- A state in which the flag `late` was just raised is bad. -/
theorem Bad5.mark_false (z : G3St H) : Bad5 (z.mark false) := by
  refine Or.inl ?_
  change (z.g.bad || z.hit || (z.late || !false) || z.seedBad) = true
  simp only [Bool.not_false, Bool.or_true, Bool.true_or]

/-! ## `round3` -/

/-- **A `round3` in G4 and in `g5Run`**, from related states. Where the three hashes open and
the vectors sent are the vectors found, G4 asks the challenge of every slot of the oracle and
answers by `S.respond`, and `g5Run` computes the response from the seed and the mask kept;
the two are one answer by `signSlots_run_kept`. -/
theorem round3_rel5 (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (kp : Kept H) (hK : KeptOK y kp) (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p (.round3 sid w) y)
      ((sign5 H F p (.round3 sid w)).run (proj5 y, kp)) := by
  obtain ⟨k, hk⟩ := hkey
  change RelLe _ _ (sign3 H true p (.round3 sid w) y)
    ((fun r : Option (Slot S → Option S.Resp) × SimState H => (r.1, (r.2, kp))) <$>
      (simSignD H F (fun _ => nullDraw H) (.round3 sid w)).run
        (projF false (Function.update (sess5 y) sid (fillSess H F p (kp sid) (sess5 y sid))) y))
  by_cases hc : ∃ msg ctx n cmts fd own z,
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩
  · obtain ⟨msg, ctx, n, cmts, fd, own, z, hs⟩ := hc
    obtain ⟨⟨r1, hkp, hown⟩, hfound⟩ := hK sid msg ctx n cmts fd own z hs
    have hs5 : sess5 y sid = some ⟨msg, ctx, n, .revealed cmts (y.found sid) own z⟩ := by
      unfold sess5
      rw [hs]
      rfl
    obtain ⟨z', hz', hzf⟩ : ∃ z', fillSess H F p (kp sid) (sess5 y sid) =
        some ⟨msg, ctx, n, .revealed cmts (y.found sid) own z'⟩ ∧
        (∀ ws, y.found sid = some ws →
          z' = fun s => (kp sid).bind fun a => testZ H F p (a s)) := by
      rw [hs5]
      rcases y.found sid with _ | ws
      · exact ⟨z, rfl, fun ws h => by cases h⟩
      · exact ⟨_, rfl, fun _ _ => rfl⟩
    have hs' : (projF false (Function.update (sess5 y) sid
        (fillSess H F p (kp sid) (sess5 y sid))) y).sess sid =
        some ⟨msg, ctx, n, .revealed cmts (y.found sid) own z'⟩ := by
      change Function.update (sess5 y) sid _ sid = _
      rw [Function.update_self]
      exact hz'
    rw [sign3_round3_some H true p sid w y k msg ctx n cmts fd own z r1 hk hs hkp,
      simSignD_round3_some F _ sid w (projF false _ y) k msg ctx n cmts (y.found sid) own z' hk
        hs', map_bind, hown]
    refine RelLe.bind (base_run_rel5 _ _ y) (fun a s t hm _ hR => ?_) (fun zz hz w' hw' => ?_)
    · have b := base3_run_base3 H _ y (a, s) hm
      have hsess : ∀ v : Option (SimSess S),
          (y.keep (s.setSess sid v)).g.st.sess = Function.update y.g.st.sess sid v := fun v => by
        change Function.update s.g.st.sess sid v = _
        rw [b.sess]
      have hrel : ∀ (ss0 : B32 → Option (SimSess S)) (s1 : G3St H) (v : Option (SimSess S)),
          isRevealed v = false → s1.g.st = s.g.st → s1.seen = s.seen → s1.found = s.found →
          s1.g.kept = s.g.kept → (∀ s', s' ≠ sid → ss0 s' = sess5 y s') →
          Rel5 (y.keep (s1.setSess sid v))
            (({ projF false ss0 s with sess := Function.update ss0 sid v } : SimState H), kp) := by
        intro ss0 s1 v hv e1 e2 e3 e4 hss0
        have hsess1 : (y.keep (s1.setSess sid v)).g.st.sess =
            Function.update y.g.st.sess sid v := by
          change Function.update s1.g.st.sess sid v = _
          rw [e1, b.sess]
        refine ⟨?_, ?_, ⟨k, ?_⟩⟩
        · refine simState_ext ?_ ?_ ?_ ?_ ?_ ?_ rfl
          · change s.g.st.tab = s1.g.st.tab
            rw [e1]
          · change s.g.st.asked = s1.g.st.asked
            rw [e1]
          · exact e2.symm
          · change s.g.st.muSeen = s1.g.st.muSeen
            rw [e1]
          · change s.g.st.key = s1.g.st.key
            rw [e1]
          · refine Eq.trans ?_ (sess5_update (y := y) (y' := y.keep (s1.setSess sid v)) sid v
              hsess1 (fun s' _ => (congrFun e3 s').trans (congrFun b.found s'))).symm
            rw [conv5_of_not _ v hv]
            change Function.update ss0 sid v = Function.update (sess5 y) sid v
            funext s'
            rcases eq_or_ne s' sid with rfl | hne
            · rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hne, Function.update_of_ne hne]
              exact hss0 s' hne
        · refine hK.setSess sid v hv hsess1 ?_ (e3.trans b.found) (e4.trans b.kept) ?_
          · change s1.g.st.key = _
            rw [e1]
            exact b.key
          · intro t' u' ht'
            change s1.g.st.tab t' = some u'
            rw [e1]
            exact b.tab t' u' ht'
        · change s1.g.st.key = some k
          rw [e1]
          exact b.key.trans hk
      have hss : ∀ (X : Option (SimSess S)) (s' : B32), s' ≠ sid →
          Function.update (sess5 y) sid X s' = sess5 y s' := fun X s' hne =>
        Function.update_of_ne hne _ _
      rw [hR]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold r3After
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_pure]
        exact RelLe.pure _ _ _ fun _ => hrel _ s _ rfl rfl rfl rfl rfl (hss _)
      · rcases hfd : y.found sid with _ | ws
        · have hag : agrees (none : Option (Party → Slot S → S.Rk))
              (Function.update w k.h own) = false := rfl
          simp only [hag, Bool.not_false, Bool.and_self, ↓reduceIte]
          unfold r3After
          simp only [↓reduceIte]
          rw [map_pure]
          exact RelLe.pure _ _ _ fun hb =>
            absurd ((Bad5.mark_false s).keep_setSess y sid _) hb
        · by_cases hw : Function.update w k.h own = ws
          · have hag : agrees (some ws) (Function.update w k.h own) = true :=
              decide_eq_true hw
            have huse : useVec true (some ws) (Function.update w k.h own) = ws := by
              unfold useVec
              rw [ite_eq_left rfl]
            obtain ⟨d, r1', a0, d1, d2, d3, d4, d5⟩ := hfound k ws hk hfd
            rw [hkp] at d2
            cases d2
            have ez := hzf ws hfd
            simp only [hag, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, huse]
            rw [signSlots_run_kept F k p msg ctx r1.mask ws d (s.mark true) a0
              (b.tab _ _ d4) (fun s' => b.tab _ _ (d5 s')) d3, pure_bind]
            unfold r3After
            simp only [↓reduceIte, hw]
            rw [map_pure, ez, d1]
            exact RelLe.pure _ _ _ fun _ => hrel _ (s.mark true) _ rfl rfl rfl rfl rfl (hss _)
          · have hag : agrees (some ws) (Function.update w k.h own) = false :=
              decide_eq_false hw
            simp only [hag, Bool.not_false, Bool.and_self, ↓reduceIte]
            unfold r3After
            simp only [↓reduceIte, hw]
            rw [map_pure]
            exact RelLe.pure _ _ _ fun hb =>
              absurd ((Bad5.mark_false s).keep_setSess y sid _) hb
    · split at hw'
      · split at hw'
        · rw [mem_pure_eq hw']
          exact (hz.mark false).keep_setSess y sid _
        · obtain ⟨z1, hz1, hw'⟩ := (mem_support_bind_iff _ _ _).mp hw'
          rw [mem_pure_eq hw']
          exact (base3_run_bad5 _ _ (hz.mark _) z1 hz1).keep_setSess y sid _
      · rw [mem_pure_eq hw']
        exact hz.keep_setSess y sid _
  · have hc3 : ¬∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1 :=
      fun ⟨_, msg, ctx, n, cmts, fd, own, z, _, _, hs, _⟩ => hc ⟨msg, ctx, n, cmts, fd, own, z, hs⟩
    have hnr : isRevealed (y.g.st.sess sid) = false := by
      rcases hs : y.g.st.sess sid with _ | ⟨m0, c0, n0, ph⟩
      · rfl
      · rcases ph with c1 | ⟨cm, f0, own0, z0⟩ | ⟨w0, z0⟩ | _
        · rfl
        · exact absurd ⟨m0, c0, n0, cm, f0, own0, z0, hs⟩ hc
        · rfl
        · rfl
    have hfill : fillSess H F p (kp sid) (sess5 y sid) = sess5 y sid := by
      have e : sess5 y sid = y.g.st.sess sid := conv5_of_not _ _ hnr
      rw [e]
      rcases hs : y.g.st.sess sid with _ | ⟨m0, c0, n0, ph⟩
      · rfl
      · rcases ph with c1 | ⟨cm, f0, own0, z0⟩ | ⟨w0, z0⟩ | _
        · rfl
        · exact absurd ⟨m0, c0, n0, cm, f0, own0, z0, hs⟩ hc
        · rfl
        · rfl
    rw [hfill, Function.update_eq_self]
    have hc5 : ¬∃ k msg ctx n cmts found ownW z, (projF false (sess5 y) y).key = some k ∧
        (projF false (sess5 y) y).sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩ :=
      fun ⟨_, msg, ctx, n, cmts, found, ownW, z, _, hs⟩ => by
        obtain ⟨-, f0, hv⟩ := conv5_revealed _ _ msg ctx n cmts found ownW z hs
        exact hc ⟨msg, ctx, n, cmts, f0, ownW, z, hv⟩
    rw [sign3_round3_none H true p sid w y hc3, simSignD_round3_none F _ sid w _ hc5, map_pure]
    exact RelLe.pure _ _ _ fun _ => ⟨rfl, hK, ⟨k, hk⟩⟩

end Group101Proof
