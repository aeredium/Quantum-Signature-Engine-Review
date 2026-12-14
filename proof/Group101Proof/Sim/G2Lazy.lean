import Group101Proof.Sim.G2Inv
import Group101Proof.Sim.DrawEarly

/-!
# The game G2 with the draws of every session made before they are used

`Sim/Plan.md`, section 5, game G2, step 2 of the route by a bad state. The game G2 draws the
masks and the rest of an attempt at its `round2`. The game G2b draws them at its `start`.
Between the two stands the game of this file, `g2cRun`: it is the game G2, but beside the state
it carries, for every session identifier, the masks and the rest that the next reveal of that
session is to use (`Hid`). The family is drawn before the game; a `start`, a `next` and
a `round2` that are answered draw the value of their session again. Nothing reads the value of
a session but its reveal, so the game is the game G2:

* `hidDraw`, `revealWith`, `revealLazy_eq`: the draw of the masks and the rest, and the reveal
  of G2 with them given;
* `accepted`, `signC`, `mainC`, `g2cWith`, `g2cRun`: the signer and the game, for a given
  family and with the family drawn;
* `signC_ker`, `mainC_ker`: each step, from a family drawn afresh, is the step of G2 followed
  by a family drawn afresh. It rests on `drawAll_resample`;
* `g2c_eq_g2`: every event of the outcome and the last state has the same probability in
  `g2cRun` and in `g2Run`.

No hypothesis is used, and no law of `HashShape`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- What is drawn for the reveal of a session: the masks and the rest of its commitment
answer, for every session identifier. -/
abbrev Hid : Type := B32 → (Slot S → S.Mask) × H.Rest

/-- The draw for one reveal: the masks of the slots and a rest. -/
def hidDraw : ProbComp ((Slot S → S.Mask) × H.Rest) :=
  finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
    ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r => pure (m, r)

/-- **The reveal of G2 with the masks and the rest given.** -/
def revealWith (h : (Slot S → S.Mask) × H.Rest) (k : SimKey S) (sid : B32) (c : B32)
    (x : G2St H) : ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H) :=
  pure (some (fun s => S.commit k.rho (h.1 s), c),
    { x with
      st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))
        (H.cmtAns k.tr k.h (fun s => S.commit k.rho (h.1 s)) c h.2) x.st
      kept := Function.update x.kept sid (some ⟨h.1, fun s => S.commit k.rho (h.1 s), c⟩)
      bad := x.bad || (x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome })

/-- The reveal of G2 is the draw followed by the reveal with what was drawn. -/
theorem revealLazy_eq (k : SimKey S) (sid : B32) (c : B32) (x : G2St H) :
    revealLazy H k sid c x = hidDraw H >>= fun h => revealWith H h k sid c x := by
  unfold revealLazy hidDraw revealWith cmtFill
  simp only [bind_assoc, pure_bind]

variable {H}

/-- Whether a signing query that draws was answered: a `start`, a `next` or a `round2` with an
answer. -/
def accepted : (q : SignQuery S) → (signSpec S).Range q → Bool
  | .start _ _ _ => fun (o : Option B32) => o.isSome
  | .next _ => fun (o : Option B32) => o.isSome
  | .round2 _ _ => fun (o : Option (Slot S → S.Rk)) => o.isSome
  | .round3 _ _ => fun _ => false
  | .finish _ _ => fun _ => false

/-- A `round2` query on a session that waits, written out. -/
theorem signWith_round2_some (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : G2St H) (k : SimKey S) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : x.st.key = some k)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    signWith B op rv p (.round2 sid cmt) x =
      rv k sid c x >>= fun r =>
        match r.1 with
        | some wc =>
          pure (some wc.1, r.2.setSess sid
            (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h wc.2) none wc.1
              (fun _ => none)⟩))
        | none => pure (none, x) := by
  unfold signWith
  dsimp only
  rw [hk, hs]
  rfl

/-- A `round2` query on a session that does not wait is refused. -/
theorem signWith_round2_none (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : G2St H)
    (hne : ¬∃ k msg ctx n c, x.st.key = some k ∧
      x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    signWith B op rv p (.round2 sid cmt) x = pure (none, x) := by
  unfold signWith
  dsimp only
  split
  · rename_i k msg ctx n c hk hs
    exact absurd ⟨k, msg, ctx, n, c, hk, hs⟩ hne
  · rfl

variable (H)

/-- **A signing query of the game with the draws made early.** It is the signing query of G2
with the reveal of the session taken from the family; a query that is answered and draws
gives its session a fresh value. -/
def signC (p : S.Piece) (q : SignQuery S) (z : G2St H × Hid H) :
    ProbComp ((signSpec S).Range q × (G2St H × Hid H)) :=
  (keepBad (signWith (baseOf H (hashPlain H)) (openLazy H)
    (fun k sid c y => revealWith H (z.2 sid) k sid c y) p q)).run z.1 >>= fun r =>
    if accepted q r.1 = true then
      hidDraw H >>= fun h => pure (r.1, (r.2, Function.update z.2 (qsid q) h))
    else pure (r.1, (r.2, z.2))

/-- **The handler of the second stage of the game with the draws made early.** Its state is
the record of the game, the state of G2, and the family. -/
def mainC (p : S.Piece) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × G2St H) × Hid H) ProbComp) where
  toFun
    | .inl t => fun s =>
      (fun a => (a.1, ((s.1.1, a.2), s.2))) <$> (baseOf H (hashPlain H) t).run s.1.2
    | .inr q => fun s =>
      (fun a => (a.1, ((s.1.1.after q, a.2.1), a.2.2))) <$> signC H p q (s.1.2, s.2)

/-- **The game G2 with the draws of every session taken from a given family.** The first
stage and the verification are those of G2. -/
def g2cWith (A : IdealAdversary S) (hid : Hid H) : ProbComp (Bool × G2St H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (baseOf H (hashPlain H)) (A.choose rho)).run (G2St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        (simulateQ (mainC H piece)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), hid) >>= fun y =>
        (simulateQ (baseOf H (hashPlain H))
            (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
              (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed), v.2)

/-- **The game G2 with the draws of every session made before they are used**: the family is
drawn, and the game is played with it. -/
noncomputable def g2cRun (A : IdealAdversary S) : ProbComp (Bool × G2St H) :=
  (drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun hid => g2cWith H A hid

/-- A family drawn afresh, with the value of one session drawn again or not, is a family
drawn afresh. -/
theorem drawAll_ite (sid : B32) (b : Bool) (K : Hid H → ProbComp Prop) :
    prEvent ((drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h =>
      if b = true then hidDraw H >>= fun h' => K (Function.update h sid h') else K h) =
      prEvent ((drawAll (hidDraw H) : ProbComp (Hid H)) >>= K) := by
  cases b
  · rfl
  · exact (drawAll_resample (hidDraw H) sid K).symm

/-- **A signing query from a family drawn afresh** is the signing query of G2 followed by a
family drawn afresh. -/
theorem signC_ker (p : S.Piece) (q : SignQuery S) (y : G2St H)
    (K : (signSpec S).Range q × (G2St H × Hid H) → ProbComp Prop) :
    prEvent ((drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h => signC H p q (y, h) >>= K) =
      prEvent ((keepBad (signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p q)).run
        y >>= fun r => (drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h =>
          K (r.1, (r.2, h))) := by
  -- where the reveal is not asked, the family is not read
  have hfree : (∀ h : Hid H, signWith (baseOf H (hashPlain H)) (openLazy H)
        (fun k sid c y' => revealWith H (h sid) k sid c y') p q y =
        signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p q y) →
      prEvent ((drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h => signC H p q (y, h) >>= K) =
      prEvent ((keepBad (signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p q)).run
        y >>= fun r => (drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h =>
          K (r.1, (r.2, h))) := fun e => by
    have e' : ∀ h : Hid H, signC H p q (y, h) >>= K =
        (keepBad (signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p q)).run y >>=
          fun r => if accepted q r.1 = true then
            hidDraw H >>= fun h' => K (r.1, (r.2, Function.update h (qsid q) h'))
          else K (r.1, (r.2, h)) := fun h => by
      unfold signC
      rw [bind_assoc]
      change (fun r : (signSpec S).Range q × G2St H =>
        (r.1, { r.2 with bad := y.bad || r.2.bad })) <$> signWith (baseOf H (hashPlain H))
          (openLazy H) (fun k sid c y' => revealWith H (h sid) k sid c y') p q y >>= _ = _
      rw [e h]
      refine bind_congr fun r => ?_
      split
      · rw [bind_assoc]
        simp only [pure_bind]
      · rw [pure_bind]
    simp only [e']
    rw [prEvent_bind_bind_swap]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun r _ =>
      drawAll_ite H (qsid q) (accepted q r.1) fun h => K (r.1, (r.2, h))
  cases q with
  | start sid msg ctx => exact hfree fun _ => rfl
  | next sid => exact hfree fun _ => rfl
  | round3 sid w => exact hfree fun _ => rfl
  | finish sid z => exact hfree fun _ => rfl
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n c, y.st.key = some k ∧
        y.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    swap
    · exact hfree fun h => by
        rw [signWith_round2_none _ _ _ p sid cmt y hc, signWith_round2_none _ _ _ p sid cmt y hc]
    obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    -- the query with the masks and the rest given: one outcome, and it is answered
    let out : (Slot S → S.Mask) × H.Rest → (signSpec S).Range (.round2 sid cmt) × G2St H :=
      fun h0 => ((some fun s => S.commit k.rho (h0.1 s) : Option (Slot S → S.Rk)),
        { ({ y with
            st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho (h0.1 s))
              (H.cmtAns k.tr k.h (fun s => S.commit k.rho (h0.1 s)) c h0.2) y.st
            kept := Function.update y.kept sid
              (some ⟨h0.1, fun s => S.commit k.rho (h0.1 s), c⟩)
            bad := y.bad ||
              (y.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h0.1 s))).isSome } :
              G2St H).setSess sid (some ⟨msg, ctx, n,
                .revealed (Function.update cmt k.h c) none
                  (fun s => S.commit k.rho (h0.1 s)) (fun _ => none)⟩) with
          bad := y.bad || (y.bad ||
            (y.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h0.1 s))).isSome) })
    have hW : ∀ h0 : (Slot S → S.Mask) × H.Rest,
        (keepBad (signWith (baseOf H (hashPlain H)) (openLazy H)
          (fun k sid c y' => revealWith H h0 k sid c y') p (.round2 sid cmt))).run y =
          pure (out h0) := fun h0 => by
      change (fun r : (signSpec S).Range (.round2 sid cmt) × G2St H =>
        (r.1, { r.2 with bad := y.bad || r.2.bad })) <$> signWith (baseOf H (hashPlain H))
          (openLazy H) (fun k sid c y' => revealWith H h0 k sid c y') p (.round2 sid cmt) y = _
      rw [signWith_round2_some _ _ _ p sid cmt y k msg ctx n c hk hs]
      rfl
    have ha : ∀ h0, accepted (SignQuery.round2 sid cmt) (out h0).1 = true := fun _ => rfl
    have hL : ∀ h : Hid H, signC H p (.round2 sid cmt) (y, h) >>= K =
        hidDraw H >>= fun h' => K ((out (h sid)).1, ((out (h sid)).2,
          Function.update h sid h')) := fun h => by
      unfold signC
      change ((keepBad (signWith (baseOf H (hashPlain H)) (openLazy H)
        (fun k sid c y' => revealWith H (h sid) k sid c y') p (.round2 sid cmt))).run y >>= _) >>=
          K = _
      erw [hW (h sid), pure_bind, ha, ite_eq_left rfl, bind_assoc]
      simp only [pure_bind]
      rfl
    have hR : (keepBad (signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p
        (.round2 sid cmt))).run y = hidDraw H >>= fun h0 => pure (out h0) := by
      change (fun r : (signSpec S).Range (.round2 sid cmt) × G2St H =>
        (r.1, { r.2 with bad := y.bad || r.2.bad })) <$> signWith (baseOf H (hashPlain H))
          (openLazy H) (revealLazy H) p (.round2 sid cmt) y = _
      rw [signWith_round2_some _ _ _ p sid cmt y k msg ctx n c hk hs, revealLazy_eq, bind_assoc]
      erw [map_bind]
      refine bind_congr fun h0 => ?_
      rfl
    simp only [hL]
    rw [hR, bind_assoc]
    simp only [pure_bind]
    rw [drawAll_resample (hidDraw H) sid]
    simp only [Function.update_self, Function.update_idem]
    rw [prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun h0 _ => ?_
    exact (drawAll_resample (hidDraw H) sid fun h => K ((out h0).1, ((out h0).2, h))).symm

/-- **A query of the adversary from a family drawn afresh** is the query against the signer
of G2 followed by a family drawn afresh. -/
theorem mainC_ker (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (K : (IdealSpec S).Range t × ((SimTrack S × G2St H) × Hid H) → ProbComp Prop) :
    prEvent ((drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h =>
        (mainC H p t).run (s, h) >>= K) =
      prEvent ((simRunImpl (simG H p) t).run s >>= fun w =>
        (drawAll (hidDraw H) : ProbComp (Hid H)) >>= fun h => K (w.1, (w.2, h))) := by
  rcases t with t | q
  · rw [sim2_run_inl, bind_map_left, prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun h _ => ?_
    exact congrArg prEvent (bind_map_left _ _ _)
  · rw [sim2_run_inr, bind_map_left]
    refine Eq.trans ?_ (signC_ker H p q s.2 fun a => K (a.1, ((s.1.after q, a.2.1), a.2.2)))
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun h _ => ?_
    exact congrArg prEvent (bind_map_left _ _ _)

/-- **The game with the draws made early is the game G2** (`Sim/Plan.md`, G2, step 2): every
event of the outcome and of the last state has the same probability in both. -/
theorem g2c_eq_g2 (A : IdealAdversary S) (P : Bool × G2St H → Prop) :
    Pr{let z ← g2cRun H A}[P z] = Pr{let z ← g2Run H A}[P z] := by
  have key : ∀ K : Bool × G2St H → ProbComp Prop,
      prEvent (g2cRun H A >>= K) = prEvent (g2Run H A >>= K) := fun K => by
    unfold g2cRun g2Run
    rw [game2_eq]
    unfold tail2 g2cWith
    rw [bind_assoc, bind_assoc]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun hid _ =>
      congrArg prEvent (bind_assoc _ _ _)) ?_
    refine Eq.trans (prEvent_bind_bind_swap _ _ _) ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
    rw [bind_assoc]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun hid _ =>
      congrArg prEvent (bind_assoc _ _ _)) ?_
    refine Eq.trans (prEvent_bind_bind_swap _ _ _) ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    rw [bind_assoc]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun hid _ =>
      congrArg prEvent (bind_assoc _ _ _)) ?_
    refine Eq.trans (prEvent_bind_bind_swap _ _ _) ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
    rw [bind_assoc]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun hid _ =>
      congrArg prEvent (bind_assoc _ _ _)) ?_
    let V : (S.Msg × S.Ctx × S.Sig) × (SimTrack S × G2St H) → ProbComp Prop := fun y =>
      ((simulateQ (baseOf H (hashPlain H))
          (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
            (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
        (pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2) :
          ProbComp (Bool × G2St H))) >>= K
    refine (ker_run (drawAll (hidDraw H) : ProbComp (Hid H)) (mainC H piece)
      (simRunImpl (simG H piece)) (fun t s K => mainC_ker H piece t s K)
      (A.main z.1.2 (S.partialKey rho piece)
        (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
      (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩)
      (fun y : (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × Hid H) =>
        V (y.1, y.2.1))).trans ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
    exact OracleComp.prEvent_bind_const (drawAll (hidDraw H) : ProbComp (Hid H)) (V y)
  have h := key fun z => pure (P z)
  rwa [bind_pure_comp, bind_pure_comp] at h

end Group101Proof
