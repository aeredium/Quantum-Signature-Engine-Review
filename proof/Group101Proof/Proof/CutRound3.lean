import Group101Proof.Proof.CutRound3Tools

/-!
# The round 3 cut

`Proof/Plan.md`, section 13. From the answer of round 2 of the guessed ceremony both sides
run until its round 3 query. There the last game checks the commitments, asks the table for
the matrix seed and goes on with the answer of the table; the bytes of the answer of round 3
are drawn afterwards, by `pieceK`. The reduction checks, asks, and draws the bytes inside its
answer; it goes on with the matrix seed of the ideal game. So the step of the last game is
regrouped to end after the draw (`r3Mx`, `round3_regroup`), the two steps then have the same
image (`round3_image`), and what follows is `cut4`: where the check passes, the opened
strings are the extracted ones unless a bad event holds (`logW_commitROpens_mem`,
`extractR_of_opened`), so the input asked is the one the table answers with the seed of the
ideal game.

`cut3` is `Cut3Stmt`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- In `Fin 3` the second party after `h` is not the first after it. -/
theorem party_two_ne_one (h : Party) : h + 2 ≠ h + 1 := by
  revert h
  decide

section Step

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ)

/-- The state of the game with the list after the round 3 step, from what the step gave:
the matrix seed and the bytes of the answer, or nothing when a commitment did not open. -/
def r3St (ls : LogState S) (lpks : Party → S.PK) (ctx : B64) (cc R : Party → B32)
    (o : Option (B32 × B32)) (l : HLog S) : LogState S :=
  setCer S { ls with log := l } n
    (match o with
      | some x => .sent3 lpks ctx cc R ⟨x.1, piece0 S, 0, x.2⟩
      | none => .failed) l

/-- The phase after the round 3 step. -/
def r3Phase (lpks : Party → S.PK) (ctx : B64) (cc R : Party → B32) :
    Option (B32 × B32) → Phase S
  | some x => .sent3 lpks ctx cc R x.2
  | none => .failed

/-- **The round 3 step of the last game, ended after the draw of the bytes of the answer**:
the check; when it passes, the matrix seed and the bytes. It returns the seed and the bytes,
the list and the table. -/
def r3Mx (ls : LogState S) (c : WCache S) (ctx : B64) (cc R : Party → B32) :
    ProbComp (Option (B32 × B32) × HLog S × WCache S) :=
  worldRun S ((simulateQ (logW S h) (commitROpens S ctx cc R)).run ls.log) c >>= fun ok =>
    if ok.1.1 = true then
      worldRun S ((simulateQ (logW S h) (hRho S ctx R)).run ok.1.2) ok.2 >>= fun rr =>
        ($ᵗ B32 : ProbComp B32) >>= fun dc => pure (some (rr.1.1, dc), rr.1.2, rr.2)
    else pure (none, ok.1.2, ok.2)

/-- What follows the round 3 step in the last game. -/
def r3F (k' : Option B32 → AdvProg S) (ls : LogState S) (lpks : Party → S.PK) (ctx : B64)
    (cc R : Party → B32) (a : Option (B32 × B32) × HLog S × WCache S) : ProbComp Prop :=
  match a.1 with
  | some x =>
    g5Sent3 S h lpk lsk i n x.1 ctx x.2 (k' (some x.2))
      (r3St S n ls lpks ctx cc R (some x) a.2.1) a.2.2
  | none =>
    (fun a : LogRes S => winIdx S i a) <$>
      pieceK S h (Sum.inr (fun _ => failCont S h lpk lsk n k' ls a.2.1), a.2.2)

/-- The image in the middle of what the round 3 step gave: the answer, and the middle
state. -/
def r3P (ls : LogState S) (lpks : Party → S.PK) (ctx : B64) (cc R : Party → B32)
    (a : Option (B32 × B32) × HLog S × WCache S) : Option B32 × MidState S :=
  (a.1.map Prod.snd,
    ((⟨eraseN S n ls.hon, i + 1, some n, r3Phase S lpks ctx cc R a.1⟩ : RedState S),
      (ls.hon.sign n, a.2.2)))

/-- The image of the round 3 step, from whether the check passed and the table after it:
when it passed, the query for the matrix seed and the bytes of the answer. -/
def r3K (r' : Party → B32) (ls : LogState S) (lpks : Party → S.PK) (ctx : B64)
    (cc R : Party → B32) (y : Bool × WCache S) :
    ProbComp ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round3 n r'))) ×
      MidState S) :=
  if y.1 = true then
    worldRun S (hRho S ctx R) y.2 >>= fun rr =>
      ($ᵗ B32 : ProbComp B32) >>= fun dc =>
        pure ((some dc : Option B32),
          ((⟨eraseN S n ls.hon, i + 1, some n, .sent3 lpks ctx cc R dc⟩ : RedState S),
            (ls.hon.sign n, rr.2)))
  else
    pure ((none : Option B32),
      ((⟨eraseN S n ls.hon, i + 1, some n, .failed⟩ : RedState S), (ls.hon.sign n, y.2)))

/-- **The round 3 step of the last game, regrouped.** -/
theorem round3_regroup (r' : Party → B32) (k' : Option B32 → AdvProg S) (ls : LogState S)
    (c : WCache S) (lpks : Party → S.PK) (ctx : B64) (kk r : B32) (cc : Party → B32)
    (hs : ls.hon.cer n = .sent2 lpks ctx kk r cc) :
    (worldRun S (atRound3 S h lpk lsk n
          ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
            Stopped (World S + honestSpec S) (AdvOut S)), ls)) c >>= fun x =>
        (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) =
      r3Mx S h ls c ctx cc (Function.update r' h r) >>=
        r3F S h lpk lsk i n k' ls lpks ctx cc (Function.update r' h r) := by
  rw [atRound3_sent2 S h lpk lsk n r' k' ls lpks ctx kk r cc hs, worldRun_bind, bind_assoc]
  unfold r3Mx
  rw [bind_assoc]
  refine bind_congr fun ok => ?_
  obtain ⟨⟨b, l1⟩, c1⟩ := ok
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, worldRun_pure, pure_bind]
    rfl
  · simp only [↓reduceIte, worldRun_bind, bind_assoc, worldRun_pure, pure_bind, pieceK_inl]
    rfl

/-- **What the regrouped step leaves**: the list and the table agree; the list and the table
hold what they held; and when the check passed, the opening of each party other than the
honest one stands in the list, and the table answers the input of the matrix seed with the
seed returned. -/
theorem round3_support (ls : LogState S) (c : WCache S) (ctx : B64) (cc R : Party → B32)
    (hLT : LogTab S h ls.log c) :
    ∀ a ∈ support (r3Mx S h ls c ctx cc R),
      LogTab S h a.2.1 a.2.2 ∧ (∀ e ∈ ls.log, e ∈ a.2.1) ∧ c ≤ a.2.2 ∧
        ∀ x, a.1 = some x →
          (∀ j, j ≠ h → (⟨.commitR ctx j (R j), cc j⟩ :
            (q : HashQuery S) × (cerSpec S).Range q) ∈ a.2.1) ∧
          a.2.2 (Sum.inr (.rho ctx R)) = some x.1 := by
  intro a ha
  unfold r3Mx at ha
  obtain ⟨ok, hok, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  have hok1 : ok.1 ∈ support ((simulateQ (logW S h) (commitROpens S ctx cc R)).run ls.log) :=
    mem_support_of_mem_support_simulateQ_run _ _ c hok
  obtain ⟨hm1, hm2⟩ := logW_commitROpens_mem S h ctx cc R ls.log ok.1 hok1
  have hLT1 := logW_run_logTab S h _ ls.log c hLT ok hok
  have hle1 : c ≤ ok.2 := worldRun_le S _ c hok
  by_cases hb : ok.1.1 = true
  · rw [ite_eq_left hb] at ha
    obtain ⟨rr, hrr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
    obtain ⟨dc, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
    rw [support_pure, Set.mem_singleton_iff] at ha
    have hrr1 : rr.1 ∈ support ((simulateQ (logW S h) (hRho S ctx R)).run ok.1.2) :=
      mem_support_of_mem_support_simulateQ_run _ _ ok.2 hrr
    have hm3 := logW_run_mem S h _ ok.1.2 rr.1 hrr1
    have hLT2 := logW_run_logTab S h _ ok.1.2 ok.2 hLT1 rr hrr
    have hle2 : ok.2 ≤ rr.2 := worldRun_le S _ ok.2 hrr
    have htab := worldRun_hRho_logW_support S h ctx R ok.1.2 ok.2 rr hrr
    rw [ha]
    refine ⟨hLT2, fun e he => hm3 e (hm1 e he), le_trans hle1 hle2, fun x hx => ?_⟩
    have hx' : x = (rr.1.1, dc) := (Option.some.inj hx).symm
    rw [hx']
    exact ⟨fun j hj => hm3 _ (hm2 hb j hj), htab⟩
  · rw [ite_eq_right hb] at ha
    rw [support_pure, Set.mem_singleton_iff] at ha
    rw [ha]
    exact ⟨hLT1, hm1, hle1, fun x hx => by cases hx⟩

/-- **The two round 3 steps have the same image in the middle.** -/
theorem round3_image (rho : B32) (r' : Party → B32) (ls : LogState S) (c : WCache S)
    (s : RedState S) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK)
    (ctx : B64) (r : B32) (cc : Party → B32)
    (hcap : capStarts S i s =
      (⟨eraseN S n ls.hon, i + 1, some n, .sent2 lpks ctx r cc⟩ : RedState S))
    (hx1 : SignState.init S = ls.hon.sign n) (hc : c = joinTab S c₁ T) :
    (fun a => ((r3P S i n ls lpks ctx cc (Function.update r' h r) a :
        Option B32 × MidState S) :
        (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round3 n r'))) × MidState S)) <$>
        r3Mx S h ls c ctx cc (Function.update r' h r) =
      (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round3 n r'))) ×
          RedState S) × RedTable S) × S.roSpec.QueryCache =>
        (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (u.1.1.2, u.1.2, u.2))) <$>
        schemeRun S (((red1 S h lpk lsk i rho (Sum.inr (Sum.inl (.round3 n r')))).run s).run T)
          c₁ := by
  have hch : s.chosen = some n := congrArg RedState.chosen hcap
  have hph : s.ph = .sent2 lpks ctx r cc := congrArg RedState.ph hcap
  have hsp : s.special n = true := by
    unfold RedState.special
    rw [hch]
    exact decide_eq_true rfl
  have hst : ∀ ph : Phase S, capStarts S i ({ s with ph := ph } : RedState S) =
      (⟨eraseN S n ls.hon, i + 1, some n, ph⟩ : RedState S) := fun ph => by
    rw [capStarts_ph, hcap]
  have hB := redCer_round3_tracks S (lf := fun _ x => x) h lpk lsk i rho none
    (runOK_chooseS S) n r' s hsp lpks ctx r cc hph T c₁
  refine Eq.trans ?_ (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).symm
  -- the left side: the lists are not read by the image
  unfold r3Mx
  rw [map_bind, map_bind, ← hc]
  refine Eq.trans (bind_congr (g := fun ok =>
    r3K S i n r' ls lpks ctx cc (Function.update r' h r) (ok.1.1, ok.2)) fun ok => ?_) ?_
  · obtain ⟨⟨b, l1⟩, c1⟩ := ok
    cases b
    · simp only [r3K, Bool.false_eq_true, ↓reduceIte, map_pure]
      rfl
    · simp only [r3K, ↓reduceIte, map_bind, map_pure]
      exact worldRun_logW_bind S h (hRho S ctx (Function.update r' h r)) l1 c1
        (fun y => ($ᵗ B32 : ProbComp B32) >>= fun dc =>
          (pure (((some dc : Option B32) :
              (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round3 n r')))),
            ((⟨eraseN S n ls.hon, i + 1, some n,
              .sent3 lpks ctx cc (Function.update r' h r) dc⟩ : RedState S),
              (ls.hon.sign n, y.2))) : ProbComp _))
  · refine (worldRun_logW_bind S h (commitROpens S ctx cc (Function.update r' h r)) ls.log c
      (r3K S i n r' ls lpks ctx cc (Function.update r' h r))).trans ?_
    refine bind_congr fun ok => ?_
    obtain ⟨b, c1⟩ := ok
    cases b
    · simp only [r3K, Bool.false_eq_true, ↓reduceIte, map_pure]
      rw [hst, ← hx1]
      rfl
    · simp only [r3K, ↓reduceIte, map_bind, map_pure]
      refine bind_congr fun rr => bind_congr fun dc => ?_
      rw [hst, ← hx1]
      rfl

/-- **The round 3 cut, at the query.** From states with the same image in the middle at a
round 3 query of the guessed ceremony with round 2 answered: the step of the last game and
what follows it against the answer of the reduction and the rest of the first stage. -/
theorem round3_step_le (rho : B32) (r' : Party → B32) (k' : Option B32 → AdvProg S)
    (ls : LogState S) (c : WCache S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK) (ctx : B64) (kk r : B32)
    (cc : Party → B32) (r1 r2 : B32) (l₂ : HLog S)
    (hmid : logMid S n i (ls, c) =
      redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i (s, T, c₁))
    (hs : ls.hon.cer n = .sent2 lpks ctx kk r cc)
    (hr1 : extractR (logROf S l₂) ctx (h + 1) (cc (h + 1)) = some r1)
    (hr2 : extractR (logROf S l₂) ctx (h + 2) (cc (h + 2)) = some r2)
    (hv1 : (cc (h + 1), l₂) ∈ ls.vals) (hv2 : (cc (h + 2), l₂) ∈ ls.vals)
    (hsub : ∀ e ∈ l₂, e ∈ ls.log)
    (htab : c (Sum.inr (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2)) =
      some rho)
    (hRT : RedTabInv S h T) (hLT : LogTab S h ls.log c) (hG : GuessInv S i n ls) :
    prEvent (worldRun S (atRound3 S h lpk lsk n
          ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
            Stopped (World S + honestSpec S) (AdvOut S)), ls)) c >>= fun x =>
        (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) ≤
      prEvent (schemeRun S (((red1 S h lpk lsk i rho
          (Sum.inr (Sum.inl (.round3 n r')))).run s).run T) c₁ >>= fun u =>
        firstSide S h lpk lsk i rho (k' u.1.1.1) u.1.1.2 u.1.2 u.2) := by
  have hcap : capStarts S i s =
      (⟨eraseN S n ls.hon, i + 1, some n, .sent2 lpks ctx r cc⟩ : RedState S) := by
    have e := (congrArg (fun mm : MidState S => mm.1) hmid).symm
    change capStarts S i s = ⟨eraseN S n ls.hon, i + 1, some n, phaseOf S (ls.hon.cer n)⟩ at e
    rw [hs] at e
    exact e
  have hx1 : SignState.init S = ls.hon.sign n :=
    (congrArg (fun mm : MidState S => mm.2.1) hmid).symm
  have hc : c = joinTab S c₁ T := congrArg (fun mm : MidState S => mm.2.2) hmid
  rw [round3_regroup S h lpk lsk i n r' k' ls c lpks ctx kk r cc hs]
  refine prEvent_bind_le_of_proj _ _ _ _
    (round3_image S h lpk lsk i n rho r' ls c s T c₁ lpks ctx r cc hcap hx1 hc)
    (fun a => LogTab S h a.2.1 a.2.2 ∧ (∀ e ∈ ls.log, e ∈ a.2.1) ∧ c ≤ a.2.2 ∧
      ∀ x, a.1 = some x →
        (∀ j, j ≠ h → (⟨.commitR ctx j (Function.update r' h r j), cc j⟩ :
          (q : HashQuery S) × (cerSpec S).Range q) ∈ a.2.1) ∧
        a.2.2 (Sum.inr (.rho ctx (Function.update r' h r))) = some x.1)
    (fun u => RedTabInv S h u.1.2)
    (round3_support S h ls c ctx cc (Function.update r' h r) hLT)
    (fun u hu => ?_) _ _ (fun a b ha hb hab => ?_)
  · have hu1 : u.1 ∈ support (((red1 S h lpk lsk i rho
        (Sum.inr (Sum.inl (.round3 n r')))).run s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact redImpl_keeps S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i rho none _ s T hRT
      u.1 hu1
  · obtain ⟨o, l, c''⟩ := a
    obtain ⟨⟨⟨ans', s''⟩, T''⟩, c₁''⟩ := b
    obtain ⟨hI1, hI2, hI3, hI4⟩ := ha
    rcases o with _ | ⟨rho', dc⟩
    · -- a commitment did not open
      exact le_of_eq_of_le (failCont_zero S h lpk lsk i n k' ls l c'' hG) zero_le
    · have hGl : GuessInv S i n ({ ls with log := l } : LogState S) := hG
      have hGst : GuessInv S i n
          (r3St S n ls lpks ctx cc (Function.update r' h r) (some (rho', dc)) l) :=
        guessInv_setCer S i n _ _ l hGl (fun _ => by
          change cerLive S (ls.hon.cer n) = true
          rw [hs]
          rfl)
      change prEvent (g5Sent3 S h lpk lsk i n rho' ctx dc (k' (some dc))
          (r3St S n ls lpks ctx cc (Function.update r' h r) (some (rho', dc)) l) c'') ≤
        prEvent (firstSide S h lpk lsk i rho (k' ans') s'' T'' c₁'')
      by_cases hbad : LogBad S
          (r3St S n ls lpks ctx cc (Function.update r' h r) (some (rho', dc)) l)
      · exact le_of_eq_of_le (g5Sent3_zero S h lpk lsk i n rho' ctx dc _ _ c'' hGst hbad)
          zero_le
      have hnc : ¬ LogCollision S l := fun hh => hbad (Or.inl hh)
      have hno : ¬ LogOpened S ls.vals l := fun hh => hbad (Or.inr hh)
      obtain ⟨hopen, htab'⟩ := hI4 (rho', dc) rfl
      -- the opened strings are the extracted ones
      have e1 : Function.update r' h r (h + 1) = r1 :=
        Option.some.inj ((extractR_of_opened S l₂ l ls.vals ctx (h + 1) (cc (h + 1)) _
          (fun e he => hI2 e (hsub e he)) hv1 (hopen (h + 1) (party_succ_ne h).1) hnc
          hno).symm.trans hr1)
      have e2 : Function.update r' h r (h + 2) = r2 :=
        Option.some.inj ((extractR_of_opened S l₂ l ls.vals ctx (h + 2) (cc (h + 2)) _
          (fun e he => hI2 e (hsub e he)) hv2 (hopen (h + 2) (party_succ_ne h).2) hnc
          hno).symm.trans hr2)
      have hR : Function.update r' h r =
          fun j => if j = h then r else if j = h + 1 then r1 else r2 := by
        funext j
        by_cases hj : j = h
        · rw [ite_eq_left hj, hj]
          exact Function.update_self _ _ _
        · rw [ite_eq_right hj]
          rcases party_ne_cases h j hj with e | e
          · rw [e, ite_eq_left rfl]
            exact e1
          · rw [e, ite_eq_right (party_two_ne_one h)]
            exact e2
      have hrho : rho' = rho := by
        have t1 : c'' (Sum.inr (.rho ctx (Function.update r' h r))) = some rho := by
          rw [hR]
          exact hI3 htab
        exact Option.some.inj (htab'.symm.trans t1)
      subst hrho
      have hans : (some dc : Option B32) = ans' := congrArg Prod.fst hab
      subst hans
      have hmid'' : logMid S n i
          (r3St S n ls lpks ctx cc (Function.update r' h r) (some (rho', dc)) l, c'') =
          redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
            (s'', T'', c₁'') :=
        (logMid_setCer S n i _ _ l c'').trans (congrArg Prod.snd hab)
      exact cut4 S h lpk lsk i n rho' (k' (some dc)) _ c'' s'' T'' c₁'' lpks ctx cc
        (Function.update r' h r) (piece0 S) 0 dc hmid'' (Function.update_self _ _ _) hb hI1
        hGst

end Step

section Cut

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ)

/-- In the phase after round 2 the round 3 queries are the cut. -/
theorem midLive_sent2 (lpks : Party → S.PK) (ctx : B64) (r : B32) (c : Party → B32)
    (t : (World S + honestSpec S).Domain)
    (hl : midLive S n t (.sent2 lpks ctx r c) = true) : isRound3 S n t = true := by
  rcases t with w | q | sq
  · cases hl
  · cases q <;> exact hl
  · cases hl

/-- A ceremony in which round 2 was answered refuses every query but round 3. -/
theorem cerStep_sent2_fail (lpks : Party → S.PK) (ctx : B64) (kk r : B32) (cc : Party → B32)
    (q : CerQuery S) (hq : q.handle = n) (hsc : ¬ isRound3 S n (.inr (.inl q)) = true) :
    cerStep S h lpk lsk q (.sent2 lpks ctx kk r cc) = pure (q.refuse, .failed) := by
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round3 =>
    have hm : m = n := hq
    subst hm
    exact absurd (isRound3_self S m r'') hsc
  all_goals rfl

/-- **The round 3 cut.** -/
theorem cut3 : Cut3Stmt S h lpk lsk i n := by
  intro rho oa ls c s T c₁ lpks ctx kk r cc r1 r2 l₂ heq hcer hr1 hr2 hv1 hv2 hsub htab hRT
    hLT hG
  have hJ : MidInv S n i false (.sent2 lpks ctx r cc) (logMid S n i (ls, c)) := by
    refine ⟨rfl, rfl, ?_, Or.inl ?_, ?_, fun _ => ?_⟩
    · exact Function.update_self _ _ _
    · change phaseOf S (ls.hon.cer n) = _
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer n)).isEarly = false
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer n)).isDone = false
      rw [hcer]
      rfl
  have hkey0 : ∀ cx k, ls.hon.cer n = .done cx k →
      k = idealKey S h rho (fun _ => 0) (piece0 S) := by
    intro cx k hk
    rw [hcer] at hk
    cases hk
  have hsr : ∀ (t : (World S + honestSpec S).Domain) (r0 : RedState S),
      midLive S n t (.sent2 lpks ctx r cc) = true →
        (isRound3 S n t || redStop S t r0) = true := by
    intro t r0 hl
    rw [midLive_sent2 S n lpks ctx r cc t hl]
    rfl
  have hL := log_runUntil_mid S h lpk lsk n i (idealKey S h rho (fun _ => 0) (piece0 S)) false
    (.sent2 lpks ctx r cc) (fun t r0 => isRound3 S n t || redStop S t r0) hsr oa ls c hJ hkey0
  -- on the states the stage reaches, the rule of the last game is the rule so widened
  have hrule : runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t) oa ls =
      runUntil (logImpl S h lpk lsk)
        (fun t ls => isRound3 S n t || redStop S t (logMid S n i (ls, ∅)).1) oa ls :=
    runUntil_congr_inv (logImpl S h lpk lsk) _ _
      (fun ls : LogState S => ls.hon.cer n = .sent2 lpks ctx kk r cc ∨ ls.hon.cer n = .failed)
      (fun t ls hI => by
        rw [redStop_logMid_false S n i t ls (by rcases hI with e | e <;> rw [e] <;> rfl),
          Bool.or_false])
      (fun t ls hI hst w hw => log_step_cer_stay S h lpk lsk n _ (isRound3 S n)
        (fun q hq hsc => cerStep_sent2_fail S h lpk lsk n lpks ctx kk r cc q hq hsc) t ls hst hI
        w hw) oa ls (Or.inl hcer)
  have hR := red_runUntil_mid S (runOK_chooseS S)
    (fwd := fun q => (pure q.refuse : SchemeComp S _)) (h := h)
    (lpk := lpk) (lsk := lsk) (i := i) (rho := rho) (th := none) (n := n)
    (key := idealKey S h rho (fun _ => 0) (piece0 S)) false
    (.sent2 lpks ctx r cc) (fun h0 => absurd h0 Bool.false_ne_true)
    (fun t r0 => isRound3 S n t || redStop S t r0) hsr oa s T c₁ (heq ▸ hJ)
  unfold g5Sent2
  rw [worldRun_bind, bind_assoc, hrule, firstSide_cut S h lpk lsk i rho
    (fun t s => isRound3 S n t || redStop S t (capStarts S i s))
    (fun t s hst => by rw [redStop_capStarts, hst]; exact Bool.or_true _) oa s T c₁]
  refine prEvent_bind_le_of_proj _ _
    (fun z : (LogStop S) × WCache S => (z.1.1, logMid S n i (z.1.2, z.2)))
    (fun u : Stop1 S =>
      (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
        (u.1.1.2, u.1.2, u.2)))
    (hL.trans ((congrArg (runUntil (midImpl S h lpk lsk n
        (idealKey S h rho (fun _ => 0) (piece0 S)))
      (fun t (m : MidState S) => isRound3 S n t || redStop S t m.1) oa) heq).trans hR.symm))
    (fun z => GuessInv S i n z.1.2 ∧
      (z.1.2.hon.cer n = .sent2 lpks ctx kk r cc ∨ z.1.2.hon.cer n = .failed) ∧
      LogTab S h z.1.2.log z.2 ∧ LogLe S ls z.1.2 ∧ c ≤ z.2 ∧
      ∀ (t : (World S + honestSpec S).Domain)
        (k : (World S + honestSpec S).Range t → AdvProg S),
        z.1.1 = Sum.inr ⟨t, k⟩ → isRound3 S n t = true)
    (fun u => RedTabInv S h u.1.2) (fun z hz => ?_) (fun u hu => ?_) _ _
    (fun a b ha hb hab => ?_)
  · have hz0 : z.1 ∈ support (runUntil (logImpl S h lpk lsk)
        (fun t ls => isRound3 S n t || redStop S t (logMid S n i (ls, ∅)).1) oa ls) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hz
    have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t)
        oa ls) := by
      rw [hrule]
      exact hz0
    exact ⟨log_runUntil_guessInv S h lpk lsk i n _ oa ls hG z.1 hz1,
      cut_round3_state S h lpk lsk n lpks ctx kk r cc oa ls hcer z.1 hz1,
      log_runUntil_logTab S h lpk lsk _ oa ls c hLT z hz,
      log_runUntil_le S h lpk lsk _ oa ls z.1 hz1,
      worldRun_le S _ c hz,
      fun t k he => runUntil_stopped (logImpl S h lpk lsk) (fun t _ => isRound3 S n t) oa ls
        z.1 hz1 t k he⟩
  · have hu1 : u.1 ∈ support ((runUntil (red1 S h lpk lsk i rho)
        (fun t s => isRound3 S n t || redStop S t (capStarts S i s)) oa s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact red_runUntil_redTabInv S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i rho none
      _ oa s T hRT u.1 hu1
  · obtain ⟨⟨st, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨st', s'⟩, T'⟩, c₁'⟩ := b
    obtain ⟨hG', hcer', hLT', hle', hcle', hstop'⟩ := ha
    have hst : st = st' := congrArg Prod.fst hab
    have hmid : logMid S n i (ls', c') =
        redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (s', T', c₁') := congrArg Prod.snd hab
    subst hst
    have hGk : ∀ kh : B32, GuessInv S i n (mapLog S n (setPrivate S kh) ls') := fun kh =>
      guessInv_mapLog S i n n _ (setPrivate_rank S kh) ls' hG'
    change prEvent (worldRun S (atRound3 S h lpk lsk n (st, ls')) c' >>= fun x =>
        (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) ≤ _
    rcases st with out | ⟨t, k⟩
    · -- the run ended before round 3: the ceremony holds no key
      rw [g5r3_none S h lpk lsk i n _ c' rfl]
      refine le_of_eq_of_le (prEvent_bind_zero _ _ fun kh _ =>
        logRest_ended_zero S h lpk lsk i n out _ _ (hGk kh) ?_) zero_le
      intro cctx key' hd
      rw [mapLog_cer_self] at hd
      rcases hcer' with e | e <;>
      · rw [e] at hd
        cases hd
    · have ht := hstop' t k rfl
      rcases hcer' with hc2 | hcf
      swap
      · rw [g5r3_none S h lpk lsk i n _ c' (round3View_failed S n _ hcf)]
        refine le_of_eq_of_le (prEvent_bind_zero _ _ fun kh _ =>
          logRest_zero S h lpk lsk i n _ _ (hGk kh) (Or.inl ?_)) zero_le
        change (mapLog S n (setPrivate S kh) ls').hon.cer n = _
        rw [mapLog_cer_self, hcf]
        rfl
      rcases t with w | q | sq
      · cases ht
      swap
      · cases ht
      rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, d⟩ | ⟨m, tt, sg⟩
      case start => cases ht
      case round2 => cases ht
      case round4 => cases ht
      case round5 => cases ht
      have hm : m = n := of_decide_eq_true ht
      subst hm
      rw [firstRest_inr S h lpk lsk i rho _ k s' T' c₁' rfl]
      exact round3_step_le S h lpk lsk i m rho rq k ls' c' s' T' c₁' lpks ctx kk r cc r1 r2 l₂
        hmid hc2 hr1 hr2 (hle'.2 _ hv1) (hle'.2 _ hv2) (fun e he => hle'.1 e (hsub e he))
        (hcle' htab) hb hLT' hG'

end Cut

end Group101Proof
