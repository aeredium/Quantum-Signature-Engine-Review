import Group101Proof.Sim.G3Games

/-!
# The game G3 that still answers, seen without what is noted, is the game G2

`Sim/Plan.md`, section 5, game G3. The game `g3xRun` is the game G3 in which `round3` still
answers where the vectors sent are not the vectors found. What it notes beside the state of
G2 (the values seen, the vectors found, the flags `hit` and `late`) is read by no step. This
file proves that, seen through the map that keeps the state of G2 only, it is the game G2:

* `sign3_round3_some`, `sign3_round3_none`, `sign3_finish_some`, `sign3_finish_none`: the
  `round3` and `finish` queries written out;
* `hash3_proj`, `base3_proj`, `base3_run_proj`: a hash query, one query and a public operation
  of the scheme;
* `sign3_proj`: a signing query;
* `sim3_proj`: a query of the adversary;
* `g3x_proj`: the game.

No hypothesis is used, and no law of `HashShape`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The `round3` and `finish` queries written out -/

/-- A `round3` query on a session that has revealed, written out. -/
theorem sign3_round3_some (strict : Bool) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (y : G3St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (r1 : Round1State S) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hkp : y.g.kept sid = some r1) :
    sign3 H strict p (.round3 sid w) y =
      (simulateQ (base3 H) (commitmentsOpen S (keyOf k p) cmts
          (Function.update w k.h r1.w))).run y >>= fun r =>
        if r.1 = true then
          if (strict && !agrees (y.found sid) (Function.update w k.h r1.w)) = true then
            pure (none, y.keep (((r.2.mark false).setSess sid (some ⟨msg, ctx, n, .closed⟩))))
          else
            (simulateQ (base3 H) (signSlots S (keyOf k p) msg ctx r1.mask
                (useVec strict (y.found sid) (Function.update w k.h r1.w)))).run
              (r.2.mark (agrees (y.found sid) (Function.update w k.h r1.w))) >>= fun z =>
            pure (some z.1, y.keep (z.2.setSess sid (some ⟨msg, ctx, n,
              .responded (useVec strict (y.found sid) (Function.update w k.h r1.w)) z.1⟩)))
        else
          pure (none, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩))) := by
  unfold sign3
  dsimp only
  rw [hk, hs, hkp]
  rfl

/-- A `round3` query on a session that has not revealed is refused. -/
theorem sign3_round3_none (strict : Bool) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (y : G3St H)
    (hne : ¬∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1) :
    sign3 H strict p (.round3 sid w) y = pure (none, y.keep y) := by
  unfold sign3
  dsimp only
  split
  · rename_i k msg ctx n cmts fd own z r1 hk hs hkp
    exact absurd ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ hne
  · rfl

/-- A `finish` query on a session that has responded, written out. -/
theorem sign3_finish_some (strict : Bool) (p : S.Piece) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (y : G3St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (w : Party → Slot S → S.Rk) (zOwn : Slot S → Option S.Resp)
    (hk : y.g.st.key = some k) (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    sign3 H strict p (.finish sid zz) y =
      (simulateQ (base3 H) (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run y >>=
        fun r => pure (r.1, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩))) := by
  unfold sign3
  dsimp only
  rw [hk, hs]
  rfl

/-- A `finish` query on a session that has not responded is refused. -/
theorem sign3_finish_none (strict : Bool) (p : S.Piece) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (y : G3St H)
    (hne : ¬∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    sign3 H strict p (.finish sid zz) y = pure (none, y.keep y) := by
  unfold sign3
  dsimp only
  split
  · rename_i k msg ctx n w zOwn hk hs
    exact absurd ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ hne
  · rfl

/-! ## The steps seen without what is noted -/

/-- A step of G2 with something noted beside, seen without what is noted, is the step. -/
theorem map_note_g {α : Type} (m : ProbComp (α × G2St H)) (f : α × G2St H → G3St H)
    (hf : ∀ r, (f r).g = r.2) :
    (fun r : α × G3St H => (r.1, r.2.g)) <$> ((fun r : α × G2St H => (r.1, f r)) <$> m) = m := by
  rw [Functor.map_map]
  have e : (fun r : α × G2St H => (r.1, (f r).g)) = id := by
    funext r
    rw [hf]
    rfl
  exact (congrArg (fun f => f <$> m) e).trans (id_map _)

/-- **A hash query of G3, seen without what is noted, is the hash query of G2.** -/
theorem hash3_proj (t : S.ιRO) (y : G3St H) :
    (fun r : S.roSpec.Range t × G3St H => (r.1, r.2.g)) <$> (hash3 H t).run y =
      (hashPlain H t).run y.g := by
  exact map_note_g H _ (fun r => y.see (newVal H y.g.st t r.1) r.2) fun r => G3St.see_g _ _ _

/-- One query on the oracles of G3, seen without what is noted. -/
theorem base3_proj (t : (unifSpec + S.roSpec).Domain) (y : G3St H) :
    (fun r : (unifSpec + S.roSpec).Range t × G3St H => (r.1, r.2.g)) <$> (base3 H t).run y =
      (baseOf H (hashPlain H) t).run y.g := by
  rcases t with n | t
  · change (fun r => (r.1, r.2.g)) <$> ((fun a => (a, y)) <$>
      (liftM (unifSpec.query n) : ProbComp _)) = (fun a => (a, y.g)) <$>
      (liftM (unifSpec.query n) : ProbComp _)
    rw [Functor.map_map]
  · exact hash3_proj H t y

/-- **A public operation of the scheme on the oracles of G3, seen without what is noted, is
the operation on the oracles of G2.** -/
theorem base3_run_proj {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H) :
    (fun r : α × G3St H => (r.1, r.2.g)) <$> (simulateQ (base3 H) oa).run y =
      (simulateQ (baseOf H (hashPlain H)) oa).run y.g :=
  simulateQ_run_map_state (base3 H) (baseOf H (hashPlain H)) G3St.g
    (fun t s => base3_proj H t s) oa y

/-- **A `round3` query of G2 on a session that has revealed, written out**: the check of the
commitments, then the slots. -/
theorem signG_round3_some (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (x : G2St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (r1 : Round1State S) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hkp : x.kept sid = some r1) :
    (signG H p (.round3 sid w) x : ProbComp (Option (Slot S → Option S.Resp) × G2St H)) =
      (simulateQ (baseOf H (hashPlain H)) (commitmentsOpen S (keyOf k p) cmts
          (Function.update w k.h r1.w))).run x >>= fun r =>
        if r.1 = true then
          (simulateQ (baseOf H (hashPlain H)) (signSlots S (keyOf k p) msg ctx r1.mask
              (Function.update w k.h r1.w))).run r.2 >>= fun z =>
            pure (some z.1, ({ z.2.setSess sid (some ⟨msg, ctx, n,
              .responded (Function.update w k.h r1.w) z.1⟩) with
                bad := x.bad || z.2.bad } : G2St H))
        else
          pure (none, ({ r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩) with
            bad := x.bad || r.2.bad } : G2St H)) := by
  unfold signG
  rw [keepBad_run, signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 hk hs hkp,
    signRound3_eq]
  erw [simulateQ_bind, StateT.run_bind, map_bind, bind_assoc]
  refine bind_congr fun r => ?_
  rcases r with ⟨ok, x1⟩
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
    erw [pure_bind, map_pure]
    rfl
  · simp only [↓reduceIte]
    erw [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun z => ?_
    simp only [simulateQ_pure]
    erw [pure_bind, map_pure]
    rfl

/-- A `finish` query of G2 on a session that has responded, written out. -/
theorem signG_finish_some (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (x : G2St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk)
    (zOwn : Slot S → Option S.Resp) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    (signG H p (.finish sid zz) x : ProbComp (Option S.Sig × G2St H)) =
      (simulateQ (baseOf H (hashPlain H))
          (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run x >>= fun r =>
        pure (r.1, ({ r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩) with
          bad := x.bad || r.2.bad } : G2St H)) := by
  unfold signG
  rw [keepBad_run, signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn hk hs]
  erw [map_bind]
  refine bind_congr fun r => ?_
  erw [map_pure]
  rfl

/-- **A signing query of the game G3 that still answers, seen without what is noted, is the
signing query of G2.** -/
theorem sign3_proj (p : S.Piece) (q : SignQuery S) (y : G3St H) :
    (fun r : (signSpec S).Range q × G3St H => (r.1, r.2.g)) <$> sign3 H false p q y =
      signG H p q y.g := by
  cases q with
  | start sid msg ctx =>
    exact map_note_g H (signG H p (.start sid msg ctx) y.g) (fun r => y.see r.1 r.2)
      fun r => G3St.see_g _ _ _
  | next sid =>
    exact map_note_g H (signG H p (.next sid) y.g) (fun r => y.see r.1 r.2)
      fun r => G3St.see_g _ _ _
  | round2 sid cmt =>
    exact map_note_g H (signG H p (.round2 sid cmt) y.g) (fun r => y.reveal sid cmt r.1 r.2)
      fun r => G3St.reveal_g _ _ _ _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
      rw [signG_round3_some H p sid w y.g k msg ctx n cmts fd own z r1 hk hs hkp,
        sign3_round3_some H false p sid w y k msg ctx n cmts fd own z r1 hk hs hkp,
        ← base3_run_proj H (commitmentsOpen S (keyOf k p) cmts (Function.update w k.h r1.w)) y,
        bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨ok, y1⟩
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]
        erw [map_pure]
        rfl
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have e := base3_run_proj H (signSlots S (keyOf k p) msg ctx r1.mask
          (Function.update w k.h r1.w))
          (y1.mark (agrees (y.found sid) (Function.update w k.h r1.w)))
        change _ = (simulateQ (baseOf H (hashPlain H)) _).run y1.g at e
        rw [← e, bind_map_left]
        erw [map_bind]
        refine bind_congr fun z => ?_
        erw [map_pure]
        rfl
    · unfold signG
      rw [keepBad_run, sign3_round3_none H false p sid w y hc,
        signWith_round3_none _ _ _ p sid w y.g hc]
      erw [map_pure]
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [signG_finish_some H p sid zz y.g k msg ctx n w zOwn hk hs,
        sign3_finish_some H false p sid zz y k msg ctx n w zOwn hk hs,
        ← base3_run_proj H (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn)) y,
        bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      rfl
    · unfold signG
      rw [keepBad_run, sign3_finish_none H false p sid zz y hc,
        signWith_finish_none _ _ _ p sid zz y.g hc]
      erw [map_pure]

/-- **A query of the adversary against the signer of the game G3 that still answers, seen
without what is noted, is the query against the signer of G2.** -/
theorem sim3_proj (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H) :
    (fun w : (IdealSpec S).Range t × (SimTrack S × G3St H) => (w.1, (w.2.1, w.2.2.g))) <$>
        (simRunImpl (sim3 H false p) t).run s =
      (simRunImpl (simG H p) t).run (s.1, s.2.g) := by
  rcases t with t | q
  · rw [sim3_run_inl, sim2_run_inl, Functor.map_map, ← base3_proj, Functor.map_map]
  · rw [sim3_run_inr, sim2_run_inr, Functor.map_map]
    change _ = (fun a : (signSpec S).Range q × G2St H => (a.1, (s.1.after q, a.2))) <$>
      signG H p q s.2.g
    rw [← sign3_proj, Functor.map_map]

/-- **The game G3 that still answers, seen without what is noted, is the game G2**
(`Sim/Plan.md`, G3). -/
theorem g3x_proj (A : IdealAdversary S) :
    (fun z : Bool × G3St H => (z.1, z.2.g)) <$> g3xRun H A = g2Run H A := by
  unfold g3xRun g2Run
  rw [game3_eq, game2_eq]
  unfold tail3 tail2
  rw [map_bind]
  refine bind_congr fun rho => ?_
  have e0 := base3_run_proj H (A.choose rho) (G3St.init H)
  change _ = (simulateQ (baseOf H (hashPlain H)) (A.choose rho)).run (G2St.init H) at e0
  rw [← e0, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  rw [map_bind]
  refine bind_congr fun piece => ?_
  have hrun := simulateQ_run_map_state (simRunImpl (sim3 H false piece))
    (simRunImpl (simG H piece)) (fun s : SimTrack S × G3St H => (s.1, s.2.g))
    (fun t s => sim3_proj H piece t s)
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩)
  rw [map_bind]
  dsimp only at hrun
  change _ = (simulateQ (simRunImpl (simG H piece)) _).run
    (⟨[], []⟩, z.2.g.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) at hrun
  rw [← hrun, bind_map_left]
  refine bind_congr fun y => ?_
  rw [← base3_run_proj, bind_map_left, map_bind]
  refine bind_congr fun v => ?_
  rw [map_pure]

end Group101Proof
