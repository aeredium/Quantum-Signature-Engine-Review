import Group101Proof.Sim.G4aFrame
import Group101Proof.Sim.G2Flag

/-!
# The distinguisher of the hop G4, and its world of the masks

`Sim/Plan.md`, section 5, game G4, goals (m2) and (m3). The game G4a with marks, stopped at
the `round2` that reveals the attempt number `i`, makes that query and reads the marks of
the attempt. The marks depend on the masks drawn at that query only through their
commitments. So the distinguisher of the Module-LWE game of the secret randomness can make
the query itself, with the vector it was handed in the place of one commitment:

* `G3St.withK`, `sideStepM_withK`: what G4a adds at a `round2`, and the marks it reads, do
  not read what is kept of round 1;
* `revW`, `marksW`: the state after a `round2` answered with given commitments, and the test
  of the marks read on it;
* `replAt`: a family of vectors with the vector of the slot of a given index replaced;
* `endAt`, `stopEndV`, `stopFromV`: the game stopped, from a given matrix seed, in which the
  commitments of the attempt revealed at the stop are passed through a program `fill` before
  the marks are read;
* `stopEndM_eq`, `stopM_eq`: with nothing done to the commitments it is the game stopped of
  `Sim/G4Stop.lean`;
* `dist4Run`, `maskDist4`: **the distinguisher**. It is a program that only samples: it
  draws an attempt number and the index of a slot, plays the game stopped, and at the stop
  makes the `round2` with the vector it was handed as the commitment of that slot;
* `distWorld4`, `maskMLWE4_true`, `maskMLWE4_false`: the game it plays in each world;
* `implM_run_key`, `endAt_mask`, `stopFromV_mask`: in the world of the masks it plays the
  game stopped itself, because to draw one mask again changes nothing;
* `maskWorld4_sum`, `g4m_marked_le_maskWorld`: the two events with marks against the world
  of the masks of the distinguisher.

No hypothesis is used but the number of attempts and, for the last theorem, a slot.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## What is kept of round 1 is not read by the marks -/

/-- The state with what is kept of round 1 replaced. -/
def G3St.withK (x : G3St H) (K : Kept1 S) : G3St H := { x with g := { x.g with kept := K } }

variable (H)

theorem sideAsk_withK (t : S.ιRO) (x : G3St H) (K : Kept1 S) :
    sideAsk H t (x.withK K) =
      (fun a : S.roSpec.Range t × G3St H => (a.1, a.2.withK K)) <$> sideAsk H t x := by
  rcases h1 : x.g.st.tab t with _ | u
  · rcases h2 : x.g.pend t with _ | u
    · rw [sideAsk_fresh H t x h1 h2, sideAsk_fresh H t (x.withK K) h1 h2, map_bind]
      refine bind_congr fun u => ?_
      rw [map_pure]
      rfl
    · rw [sideAsk_pend H t x u h1 h2, sideAsk_pend H t (x.withK K) u h1 h2, map_pure]
  · rw [sideAsk_tab H t x u h1, sideAsk_tab H t (x.withK K) u h1, map_pure]

variable {H}

theorem G3St.keepAt_withK (x : G3St H) (K : Kept1 S) (t : S.ιRO) (u : S.roSpec.Range t) :
    (x.withK K).keepAt t u = (x.keepAt t u).withK K := by
  unfold G3St.keepAt
  change (if x.heldAt t = true then x.withK K else (x.withK K).putP t u) = _
  split <;> rfl

variable (H)

theorem heldSlot_withK (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (K : Kept1 S) : ∀ (l : List (Slot S)) (y : G3St H) (s : Slot S),
      heldSlot H mu ws seed l (y.withK K) s = heldSlot H mu ws seed l y s
  | [], _, _ => rfl
  | s0 :: l, y, s => by
    change (if s = s0 then (y.withK K).heldAt _ else heldSlot H mu ws seed l
      ((y.withK K).keepAt _ _) s) = (if s = s0 then y.heldAt _ else heldSlot H mu ws seed l
      (y.keepAt _ _) s)
    rw [G3St.keepAt_withK, heldSlot_withK mu ws seed K l]
    rfl

theorem keepSeedsV_withK (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (K : Kept1 S) (y : G3St H) :
    keepSeedsV H mu ws seed (y.withK K) = (keepSeedsV H mu ws seed y).withK K := by
  unfold keepSeedsV
  generalize List.finRange S.slots = l
  induction l generalizing y with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons, List.foldl_cons, G3St.keepAt_withK]
    exact ih _

/-- **What G4a adds at a `round2`, with the marks, does not read what is kept of round 1.** -/
theorem sideStepM_withK (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (x : G3St H) (K : Kept1 S) :
    sideStepM H seed sid o (x.withK K) =
      (fun mm : (Slot S → Bool) × G3St H => (mm.1, mm.2.withK K)) <$>
        sideStepM H seed sid o x := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ x.g.st.key = some k ∧
      x.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStepM_found H seed sid ownW x k msg ctx n cmts fd own z0 ws hk hs hf,
      sideStepM_found H seed sid ownW (x.withK K) k msg ctx n cmts fd own z0 ws hk hs hf,
      sideAsk_withK, bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [map_pure]
    dsimp only
    rw [show heldSlot H (H.muRead k.tr msg ctx a.1) ws seed (List.finRange S.slots)
        (a.2.withK K) = heldSlot H (H.muRead k.tr msg ctx a.1) ws seed (List.finRange S.slots)
        a.2 from funext fun s => heldSlot_withK H _ ws seed K _ a.2 s, keepSeedsV_withK]
  · rw [sideStepM_else H seed sid o x hc, sideStepM_else H seed sid o (x.withK K) hc, map_pure]

/-! ## A `round2` answered with given commitments -/

/-- **The state of G3 after a `round2` answered with the commitments `W`**, for the rest
drawn, with what is kept of round 1 left as it was: the answer made of the first message and
the rest is written at the input of `W`, the two hashes given are noted, and the vectors of
the two other parties are looked up. -/
def revW (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (W : Slot S → S.Rk) (r : H.Rest) : G3St H :=
  { y with
    g := y.g.kb (({ y.g with
        st := writeAt H (H.cmtIn k.tr k.h W) (H.cmtAns k.tr k.h W c r) y.g.st
        bad := y.g.bad || (y.g.st.tab (H.cmtIn k.tr k.h W)).isSome } : G2St H).setSess sid
          (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h c) none W (fun _ => none)⟩))
    seen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) :: y.seen
    found := Function.update y.found sid (lookup H y.g.st k (Function.update cmt k.h c) W) }

/-- The state after a `round2` of G3 is that state, with what the session keeps of round 1
set. -/
theorem revSt_eq_revW (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (hd : (Slot S → S.Mask) × H.Rest) :
    revSt H y k sid cmt msg ctx n c hd =
      (revW H y k sid cmt msg ctx n c (fun s => S.commit k.rho (hd.1 s)) hd.2).withK
        (Function.update y.g.kept sid (some ⟨hd.1, fun s => S.commit k.rho (hd.1 s), c⟩)) :=
  rfl

/-- **The test of the marks of a `round2` answered with the commitments `W`**: the marks of
the slots as G4a reads them on the state after the step, and the mark of the attempt, which
is whether an answer was kept at the input of `W`. -/
def marksW (Q : (Slot S → Bool) → Bool → Bool) (y : G3St H) (k : SimKey S) (sid : B32)
    (cmt : Party → B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (seed : Slot S → H.Seed)
    (W : Slot S → S.Rk) (r : H.Rest) : ProbComp Bool :=
  (fun mm : (Slot S → Bool) × G3St H => Q mm.1 (y.g.pend (H.cmtIn k.tr k.h W)).isSome) <$>
    sideStepM H seed sid (some W)
      ((revW H y k sid cmt msg ctx n c W r).dropP (H.cmtIn k.tr k.h W))

variable {H}

/-- A family of vectors with the vector of the slot of index `j` replaced. -/
def replAt (j : ℕ) (v : S.Rk) (w : Slot S → S.Rk) : Slot S → S.Rk :=
  fun s => if s.val = j then v else w s

variable (H)

/-- **What the game stopped says at the query it stopped at**: at a `round2` of a session
that waits, once the signer was told the key, the seeds, the masks and the rest are drawn,
the commitments of the masks are passed through `fill`, and the test of the marks is read.
At any other query, no. -/
def endAt (Q : (Slot S → Bool) → Bool → Bool)
    (fill : SimKey S → (Slot S → S.Rk) → ProbComp (Slot S → S.Rk)) (x : G3St H) :
    (IdealSpec S).Domain → ProbComp Bool
  | .inr (.round2 sid cmt) =>
    match x.g.st.key, x.g.st.sess sid with
    | some k, some ⟨msg, ctx, n, .committed c⟩ =>
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
          ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r =>
            fill k (fun s => S.commit k.rho (m s)) >>= fun W =>
              marksW H Q x k sid cmt msg ctx n c seed W r
    | _, _ => pure false
  | _ => pure false

theorem endAt_some (Q : (Slot S → Bool) → Bool → Bool)
    (fill : SimKey S → (Slot S → S.Rk) → ProbComp (Slot S → S.Rk)) (x : G3St H) (sid : B32)
    (cmt : Party → B32) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hk : x.g.st.key = some k) (hs : x.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    endAt H Q fill x (Sum.inr (.round2 sid cmt)) =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
          ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r =>
            fill k (fun s => S.commit k.rho (m s)) >>= fun W =>
              marksW H Q x k sid cmt msg ctx n c seed W r := by
  unfold endAt
  dsimp only
  rw [hk, hs]

/-- **What the game stopped says**, with the commitments of the attempt revealed at the stop
passed through `fill`: where the run stopped, `endAt`; where it ended without a stop, no. -/
def stopEndV (Q : (Slot S → Bool) → Bool → Bool)
    (fill : SimKey S → (Slot S → S.Rk) → ProbComp (Slot S → S.Rk))
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G3St H) × G4Aux S)) :
    ProbComp Bool :=
  match y.1 with
  | Sum.inl _ => pure false
  | Sum.inr q => endAt H Q fill y.2.1.2 q.1

/-- **The game G4a with marks stopped at the `round2` that reveals the attempt number `i`,
from a given matrix seed**, with the commitments of that attempt passed through `fill`. -/
def stopFromV (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool)
    (fill : SimKey S → (Slot S → S.Rk) → ProbComp (Slot S → S.Rk)) (A : IdealAdversary S)
    (rho : B32) : ProbComp Bool :=
  (simulateQ (base4a H) (A.choose rho)).run (G3St.init H) >>= fun z =>
    S.dealerPiece >>= fun piece =>
      runUntil (implM H piece) (stopAtM i)
          (A.main z.1.2 (S.partialKey rho piece)
            (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G4Aux.init) >>= fun y =>
      stopEndV H Q fill y

/-! ## With nothing done to the commitments it is the game stopped -/

/-- **Where the run stopped by its rule, the game stopped of `Sim/G4Stop.lean` says what the
game with nothing done to the commitments says.** -/
theorem stopEndM_eq (p : S.Piece) (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool)
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G3St H) × G4Aux S))
    (hstop : ∀ t k, y.1 = Sum.inr ⟨t, k⟩ → stopAtM i t y.2 = true) :
    stopEndM H p i Q y = stopEndV H Q (fun _ W => pure W) y := by
  rcases y with ⟨out | ⟨t, kk⟩, s⟩
  · rfl
  · have hst := hstop t kk rfl
    rcases t with t | q
    · cases hst
    · cases q with
      | start sid msg ctx => cases hst
      | next sid => cases hst
      | round3 sid w0 => cases hst
      | finish sid z => cases hst
      | round2 sid cmt =>
        change (isCommitted (s.1.2.g.st.sess sid) && (s.1.2.g.st.key).isSome &&
          decide (s.2.n = i)) = true at hst
        obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hst
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
        have hn : s.2.n = i := of_decide_eq_true h3
        obtain ⟨msg, ctx, n, c, hs⟩ := (isCommitted_iff _).mp h1
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
        subst hn
        change (fun w : (IdealSpec S).Range (Sum.inr (SignQuery.round2 sid cmt)) ×
            ((SimTrack S × G3St H) × G4Aux S) =>
            Q (w.2.2.seedMark s.2.n) (w.2.2.cmtMark s.2.n)) <$>
            (implM H p (Sum.inr (SignQuery.round2 sid cmt))).run s =
          endAt H Q (fun _ W => pure W) s.1.2 (Sum.inr (SignQuery.round2 sid cmt))
        rw [implM_run_inr, Functor.map_map,
          endAt_some H Q _ s.1.2 sid cmt k msg ctx n c hk hs]
        change (fun w : Option (Slot S → S.Rk) × (G3St H × G4Aux S) =>
            Q (w.2.2.seedMark s.2.n) (w.2.2.cmtMark s.2.n)) <$>
            round2M H p sid cmt s.1.2 s.2 = _
        rw [round2M_some H p sid cmt s.1.2 s.2 k msg ctx n c hk hs]
        unfold hidDraw marksW
        simp only [map_bind, bind_assoc, pure_bind, map_pure]
        refine bind_congr fun seed => bind_congr fun m => bind_congr fun r => ?_
        rw [revSt_eq_revW]
        change (sideStepM H seed sid (some fun s' => S.commit k.rho (m s'))
            (((revW H s.1.2 k sid cmt msg ctx n c (fun s' => S.commit k.rho (m s')) r).dropP
              (H.cmtIn k.tr k.h fun s' => S.commit k.rho (m s'))).withK _) >>= _) = _
        rw [sideStepM_withK, bind_map_left, map_eq_bind_pure_comp]
        refine bind_congr fun mm => ?_
        change pure (Q (Function.update s.2.seedMark s.2.n mm.1 s.2.n)
          (Function.update s.2.cmtMark s.2.n _ s.2.n)) = _
        rw [Function.update_self, Function.update_self]
        rfl

/-- **The game stopped of `Sim/G4Stop.lean` is the game stopped with nothing done to the
commitments.** -/
theorem stopM_eq (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool) (A : IdealAdversary S) :
    Pr{let b ← stopM H i Q A}[b = true] =
      Pr{let b ← (($ᵗ B32 : ProbComp B32) >>= fun rho =>
        stopFromV H i Q (fun _ W => pure W) A rho)}[b = true] := by
  unfold stopM stopFromV
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y hy => ?_
  obtain ⟨-, hstop⟩ := runUntil_inv_stop (implM H piece) (stopAtM i) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) _ _ trivial y hy
  rw [stopEndM_eq H piece i Q y hstop]

/-! ## The distinguisher -/

/-- **What the distinguisher of the hop G4 runs**, from the matrix seed and the vector it is
handed: it draws an attempt number below `qS` and the index of a slot, plays the game G4a
with marks stopped at the `round2` that reveals the attempt of that number, makes that
`round2` with the vector as the commitment of the slot of that index, and says whether the
mark of that slot or the mark of the attempt is set. -/
def dist4Run (A : IdealAdversary S) (qS : ℕ) (rho : B32) (v : S.Rk) : ProbComp Bool :=
  unifIdx (qS - 1) >>= fun i => unifIdx (S.slots - 1) >>= fun j =>
    stopFromV H i.val (markTest j.val) (fun _ W => pure (replAt j.val v W)) A rho

/-- **The distinguisher of the hop G4 for the Module-LWE game of the secret randomness**
(the paper's Game 3, with its intermediary games). It is a program that only samples: every
hash query of the game it plays is answered on the table of that game. It holds no mask for
the vector it was handed, and needs none: the game stops at the `round2` that uses the
vector, and what it says is read off the commitments. Its work is that of one run of the
game, at most. -/
def maskDist4 (A : IdealAdversary S) (qS : ℕ) : B32 → S.Rk → SchemeComp S Bool :=
  fun rho v => liftM (dist4Run H A qS rho v)

/-- The game the distinguisher plays in a world: the matrix seed, the attempt number, the
index of a slot, and the game stopped in which the vector of that slot of the attempt
revealed at the stop is drawn by `src`. -/
def distWorld4 (A : IdealAdversary S) (qS : ℕ) (src : B32 → ProbComp S.Rk) : ProbComp Bool :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho => unifIdx (qS - 1) >>= fun i =>
    unifIdx (S.slots - 1) >>= fun j =>
      stopFromV H i.val (markTest j.val)
        (fun _ W => src rho >>= fun v => pure (replAt j.val v W)) A rho

/-- Away from a `round2` of a session that waits, with the key told, the game stopped says
no. -/
theorem endAt_else (Q : (Slot S → Bool) → Bool → Bool)
    (fill : SimKey S → (Slot S → S.Rk) → ProbComp (Slot S → S.Rk)) (x : G3St H)
    (t : (IdealSpec S).Domain)
    (hne : ¬∃ sid cmt k msg ctx n c, t = Sum.inr (.round2 sid cmt) ∧ x.g.st.key = some k ∧
      x.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    endAt H Q fill x t = pure false := by
  unfold endAt
  split
  · rename_i sid cmt
    split
    · rename_i k msg ctx n c hk hs
      exact absurd ⟨sid, cmt, k, msg, ctx, n, c, rfl, hk, hs⟩ hne
    · rfl
  · rfl

/-- **A vector drawn at the stop may be drawn before it**: what the game says at the query
it stopped at. -/
theorem endAt_lazy (Q : (Slot S → Bool) → Bool → Bool) (X : ProbComp S.Rk)
    (f : S.Rk → (Slot S → S.Rk) → Slot S → S.Rk) (x : G3St H) (t : (IdealSpec S).Domain) :
    prEvent ((fun b => b = true) <$> (X >>= fun v => endAt H Q (fun _ W => pure (f v W)) x t)) =
      prEvent ((fun b => b = true) <$>
        endAt H Q (fun _ W => X >>= fun v => pure (f v W)) x t) := by
  by_cases hc : ∃ sid cmt k msg ctx n c, t = Sum.inr (.round2 sid cmt) ∧ x.g.st.key = some k ∧
      x.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨sid, cmt, k, msg, ctx, n, c, rfl, hk, hs⟩ := hc
    have e := fun fill => endAt_some H Q fill x sid cmt k msg ctx n c hk hs
    simp only [e, map_bind, bind_assoc, pure_bind]
    rw [OracleComp.prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun seed _ => ?_
    rw [OracleComp.prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun m _ => ?_
    rw [OracleComp.prEvent_bind_bind_swap]
  · have e := fun fill => endAt_else H Q fill x t hc
    simp only [e, map_bind, map_pure]
    exact OracleComp.prEvent_bind_const _ _

/-- **A vector drawn at the stop may be drawn before the game and handed in.** -/
theorem stopFromV_lazy (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool) (X : ProbComp S.Rk)
    (f : S.Rk → (Slot S → S.Rk) → Slot S → S.Rk) (A : IdealAdversary S) (rho : B32) :
    Pr{let b ← X >>= fun v => stopFromV H i Q (fun _ W => pure (f v W)) A rho}[b = true] =
      Pr{let b ← stopFromV H i Q (fun _ W => X >>= fun v => pure (f v W)) A rho}[b = true] := by
  unfold stopFromV
  simp only [map_bind]
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  rcases y with ⟨out | q, s⟩
  · change prEvent (X >>= fun _ => (fun b => b = true) <$> (pure false : ProbComp Bool)) =
      prEvent ((fun b => b = true) <$> (pure false : ProbComp Bool))
    exact OracleComp.prEvent_bind_const _ _
  · have h := endAt_lazy H Q X f s.1.2 q.1
    rw [map_bind] at h
    exact h

/-- The game with the vector drawn first and handed to the distinguisher is the game in
which the vector is drawn at the stop. -/
theorem dist4Run_lazy (A : IdealAdversary S) (qS : ℕ) (src : B32 → ProbComp S.Rk) :
    Pr{let b ← (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let v ← src rho
      dist4Run H A qS rho v)}[b = true] = Pr{let b ← distWorld4 H A qS src}[b = true] := by
  unfold distWorld4 dist4Run
  simp only [map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun i _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun j _ => ?_
  have h := stopFromV_lazy H i.val (markTest j.val) (src rho) (fun v W => replAt j.val v W) A rho
  rw [map_bind] at h
  exact h

/-- **In the world of the masks the distinguisher plays the game stopped in which the slot
it drew, of the attempt revealed at the stop, has the commitment of a fresh mask.** -/
theorem maskMLWE4_true (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) true) {true} =
      Pr{let b ← distWorld4 H A qS (fun rho => S.commit rho <$> S.sampleMask)}[b = true] := by
  rw [← dist4Run_lazy, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist4
  simp only [↓reduceIte, run'_lift_bind, run'_lift]

/-- **In the uniform world the distinguisher plays the game stopped in which that slot has
a uniform vector.** -/
theorem maskMLWE4_false (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} =
      Pr{let b ← distWorld4 H A qS (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))}[b = true] := by
  rw [← dist4Run_lazy, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist4
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]

/-! ## The world of the masks is the game stopped -/

variable {H} in
/-- The commitments of masks with the commitment of another mask in the slot of index `j`
are the commitments of the masks with that mask in that slot. -/
theorem replAt_commit {j : ℕ} (hj : j < S.slots) (rho : B32) (mu : S.Mask)
    (m : Slot S → S.Mask) :
    replAt j (S.commit rho mu) (fun s => S.commit rho (m s)) =
      fun s => S.commit rho (Function.update m ⟨j, hj⟩ mu s) := by
  funext s
  unfold replAt
  by_cases h : s.val = j
  · have e : s = ⟨j, hj⟩ := Fin.ext h
    subst e
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne fun e => h (by rw [e])]

variable {H} in
/-- Where no slot has the index `j`, nothing is replaced. -/
theorem replAt_of_not_lt {j : ℕ} (hj : ¬j < S.slots) (v : S.Rk) (w : Slot S → S.Rk) :
    replAt j v w = w := by
  funext s
  unfold replAt
  exact ite_eq_right fun h => hj (by rw [← h]; exact s.isLt)

/-- **At the stop, the commitment of a fresh mask in one slot is the commitment of the mask
of that slot**, when the key the signer was told has the matrix seed of the commitment: to
draw one mask again changes nothing. -/
theorem endAt_mask (Q : (Slot S → Bool) → Bool → Bool) (j : ℕ) (rho : B32) (x : G3St H)
    (hkey : ∀ k, x.g.st.key = some k → k.rho = rho) (t : (IdealSpec S).Domain) :
    prEvent ((fun b => b = true) <$> endAt H Q
        (fun _ W => (S.commit rho <$> S.sampleMask) >>= fun v => pure (replAt j v W)) x t) =
      prEvent ((fun b => b = true) <$> endAt H Q (fun _ W => pure W) x t) := by
  by_cases hc : ∃ sid cmt k msg ctx n c, t = Sum.inr (.round2 sid cmt) ∧ x.g.st.key = some k ∧
      x.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨sid, cmt, k, msg, ctx, n, c, rfl, hk, hs⟩ := hc
    have hr := hkey k hk
    subst hr
    rw [endAt_some H Q _ x sid cmt k msg ctx n c hk hs,
      endAt_some H Q _ x sid cmt k msg ctx n c hk hs]
    simp only [map_bind, bind_assoc, pure_bind, bind_map_left]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun seed _ => ?_
    by_cases hj : j < S.slots
    · refine Eq.trans ?_ (finMapM_resample S.slots (fun _ => S.sampleMask) ⟨j, hj⟩ _).symm
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun m _ => ?_
      rw [OracleComp.prEvent_bind_bind_swap]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun mu _ => ?_
      rw [replAt_commit hj k.rho mu m]
    · simp only [replAt_of_not_lt hj]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun m _ => ?_
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun r _ => ?_
      exact OracleComp.prEvent_bind_const _ _
  · rw [endAt_else H Q _ x t hc, endAt_else H Q _ x t hc]

/-- **The game stopped with the commitment of a fresh mask in one slot of the attempt
revealed at the stop is the game stopped.** The key the signer was told keeps the matrix
seed of the game along the run. -/
theorem stopFromV_mask (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool) (j : ℕ)
    (A : IdealAdversary S) (rho : B32) :
    Pr{let b ← stopFromV H i Q
        (fun _ W => (S.commit rho <$> S.sampleMask) >>= fun v => pure (replAt j v W)) A rho}[
        b = true] =
      Pr{let b ← stopFromV H i Q (fun _ W => pure W) A rho}[b = true] := by
  unfold stopFromV
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y hy => ?_
  obtain ⟨hk, -⟩ := runUntil_inv_stop (implM H piece) (stopAtM i)
    (fun s => ∀ k, s.1.2.g.st.key = some k → k.rho = rho)
    (fun t s hs _ w hw k hk => hs k (by
      rw [← (implM_kl H piece t s w hw).1]
      exact hk)) _ _ (fun k hk => by cases hk; rfl) y hy
  rcases y with ⟨out | q, s⟩
  · rfl
  · exact endAt_mask H Q j rho s.1.2 hk q.1

/-! ## The two events with marks against the world of the masks -/

/-- A game played at a number drawn below `n`: `n` times its probability is the sum of the
games at the numbers below `n`. -/
theorem unifIdx_sum (n : ℕ) (f : ℕ → ProbComp Prop) :
    (n : ℝ≥0∞) * prEvent (unifIdx (n - 1) >>= fun i => f i.val) =
      ∑ i ∈ Finset.range n, prEvent (f i) := by
  cases n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact prEvent_unifIdx_bind n f

/-- **The world of the masks of the distinguisher, summed over the attempts and the
slots** (`Sim/Plan.md`, G4, (m3)): the number of attempts times the number of slots, times
the probability that the game it plays there says `true`, is the sum, over the attempt
numbers below `qS` and the indices below the number of slots, of the probability that the
game G4a with marks stopped at the `round2` that reveals that attempt says that the mark of
that slot or the mark of the attempt is set. -/
theorem maskWorld4_sum (A : IdealAdversary S) (qS : ℕ) :
    ((qS * S.slots : ℕ) : ℝ≥0∞) *
        Pr{let b ← distWorld4 H A qS (fun rho => S.commit rho <$> S.sampleMask)}[b = true] =
      ∑ i ∈ Finset.range qS, ∑ j ∈ Finset.range S.slots,
        Pr{let b ← stopM H i (markTest j) A}[b = true] := by
  have hij : ∀ i j : ℕ, Pr{let b ← stopM H i (markTest j) A}[b = true] =
      prEvent (($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
        stopFromV H i (markTest j) (fun _ W => (S.commit rho <$> S.sampleMask) >>= fun v =>
          pure (replAt j v W)) A rho) := fun i j => by
    rw [stopM_eq, map_bind]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ =>
      (stopFromV_mask H i (markTest j) j A rho).symm
  have key : Pr{let b ← distWorld4 H A qS (fun rho => S.commit rho <$> S.sampleMask)}[b = true] =
      prEvent (unifIdx (qS - 1) >>= fun i => unifIdx (S.slots - 1) >>= fun j =>
        ($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
          stopFromV H i.val (markTest j.val) (fun _ W => (S.commit rho <$> S.sampleMask) >>=
            fun v => pure (replAt j.val v W)) A rho) := by
    unfold distWorld4
    simp only [map_bind]
    rw [OracleComp.prEvent_bind_bind_swap]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun i _ =>
      OracleComp.prEvent_bind_bind_swap _ _ _
  rw [key, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hij i j]
  have hin : ∀ i : ℕ, ∑ j ∈ Finset.range S.slots,
      prEvent (($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
        stopFromV H i (markTest j) (fun _ W => (S.commit rho <$> S.sampleMask) >>= fun v =>
          pure (replAt j v W)) A rho) =
      (S.slots : ℝ≥0∞) * prEvent (unifIdx (S.slots - 1) >>= fun j =>
        ($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
          stopFromV H i (markTest j.val) (fun _ W => (S.commit rho <$> S.sampleMask) >>=
            fun v => pure (replAt j.val v W)) A rho) := fun i =>
    (unifIdx_sum S.slots fun j => ($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (fun b => b = true) <$> stopFromV H i (markTest j)
        (fun _ W => (S.commit rho <$> S.sampleMask) >>= fun v => pure (replAt j v W)) A rho).symm
  rw [Finset.sum_congr rfl fun i _ => hin i, ← Finset.mul_sum,
    ← unifIdx_sum qS fun i => unifIdx (S.slots - 1) >>= fun j =>
      ($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
        stopFromV H i (markTest j.val) (fun _ W => (S.commit rho <$> S.sampleMask) >>=
          fun v => pure (replAt j.val v W)) A rho, Nat.cast_mul]
  ring

/-- **The two events with marks against the world of the masks** (`Sim/Plan.md`, G4, (m1) to
(m3)). For an adversary that starts at most `qS` attempts, in a scheme with a slot: in the
game G4a with marks, a mark of a slot or of an attempt is set with probability at most the
number of attempts times the number of slots, times the probability that the distinguisher
`maskDist4` says `true` in the world of the masks of the Module-LWE game of the secret
randomness. The uniform world is not bounded here. -/
theorem g4m_marked_le_maskWorld (hK : 0 < S.slots) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[z.2.2.SeedMarked ∨ z.2.2.CmtMarked] ≤
      ((qS * S.slots : ℕ) : ℝ≥0∞) *
        (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) true) {true} := by
  rw [maskMLWE4_true, maskWorld4_sum]
  exact g4m_marked_le_stop H hK A hA

end Group101Proof
