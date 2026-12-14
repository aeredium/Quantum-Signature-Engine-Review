import Group101Proof.Proof.CutRound2Tools

/-!
# The round 2 cut

`Proof/Plan.md`, section 13. From the answer of the guessed start query both sides run until
the round 2 query of the guessed ceremony. On the side of the ideal game the matrix seed was
drawn before everything; the reduction's run until this query does not read it
(`red_runUntil_rho`), so its draw is moved here. At the query the last game draws the honest
string, writes its commitment, reads the two other strings from the list and, when both are
found, draws the matrix seed and writes it; the reduction draws the string and makes the same
two writes with the seed of the ideal game, reading the strings from its own list
(`redCer_round2_run`). The two extractions agree outside a collision (`extractR_agree`). With
the seed drawn first on both sides the two steps have the same image (`round2_step_le`), and
what follows is `cut3`. Where a string is not found, nothing is written on either side and
the last game cannot be won (`g5Sent2_zero_noextract`).

`cut2` is `Cut2Stmt`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- In the phase after the guessed start query the round 2 queries are the cut. -/
theorem midLive_sent1 (n : ℕ) (lpks : Party → S.PK) (ctx : B64) (c : B32)
    (t : (World S + honestSpec S).Domain)
    (hl : midLive S n t (.sent1 lpks ctx c) = true) : isRound2 S n t = true := by
  rcases t with w | q | sq
  · cases hl
  · cases q <;> exact hl
  · cases hl

/-- A ceremony in which round 1 is sent refuses every query but round 2 and round 3 with a
fault; round 3 as well, and the run stops there. -/
theorem cerStep_sent1_fail (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (lpks : Party → S.PK) (ctx : B64) (kk r0 c0 : B32) (q : CerQuery S) (hq : q.handle = n)
    (hsc : ¬ stop23 S n (.inr (.inl q)) = true) :
    cerStep S h lpk lsk q (.sent1 lpks ctx kk r0 c0) = pure (q.refuse, .failed) := by
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round2 =>
    have hm : m = n := hq
    subst hm
    exact absurd (by simp [stop23, isRound2]) hsc
  all_goals rfl

/-- The input the reduction's choice gives is not written to the list. -/
theorem rhoPick_unlogged (h : Party) (d : StrData S) (z : LogStop S) (r : B32)
    (X : (S.roSpec + cerSpec S).Domain) (hX : rhoPick S h d z r = some X) :
    ∃ q : HashQuery S, X = Sum.inr q ∧ logged S h q = false := by
  unfold rhoPick at hX
  split at hX
  · split at hX
    · cases hX
      exact ⟨_, rfl, rfl⟩
    · cases hX
  · cases hX

section Cut

variable (h : Party) (i : ℕ)

/-- At the round 2 cut, a stopped run from which the rest of the game is never won from any
table that agrees with the list is not won, whether or not the matrix seed is written. -/
theorem rhoE_zero (d : StrData S) (z : LogStop S) (r : B32) (T : WCache S)
    (hLT : LogTab S h z.2.log T)
    (hz : ∀ T' : WCache S, LogTab S h z.2.log T' →
      prEvent ((fun a : LogRes S => winIdx S i a) <$>
        strE S h (Sum.inl d) (some z) r T') = 0) :
    prEvent ((fun a : LogRes S => winIdx S i a) <$>
      rhoE S h (rhoPick S h) d (some z) r T) = 0 := by
  rcases hp : rhoPick S h d z r with _ | X
  · simp only [rhoE, hp]
    exact hz T hLT
  · obtain ⟨q, rfl, hq⟩ := rhoPick_unlogged S h d z r X hp
    simp only [rhoE, hp, map_bind]
    exact prEvent_bind_zero _ _ fun y _ =>
      hz _ (logTab_cacheQuery_unlogged S h z.2.log T hLT q y hq)

/-- **The round 2 cut, at the query, for a seed drawn on both sides.** -/
theorem round2_step_le (rho : B32) (d : StrData S) (c' : Party → B32)
    (k : Option B32 → AdvProg S) (ls : LogState S) (c : WCache S) (s : RedState S)
    (T : RedTable S) (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK) (kk r0 c0 r1 r2 : B32)
    (hmid : logMid S d.n i (ls, c) =
      redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i (s, T, c₁))
    (hs : ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0)
    (he1 : extractR (logROf S ls.log) d.ctx (h + 1) (c' (h + 1)) = some r1)
    (he2 : extractR (logROf S ls.log) d.ctx (h + 2) (c' (h + 2)) = some r2)
    (hnc : ¬ LogCollision S ls.log) (hRT : RedTabInv S h T) (hLT : LogTab S h ls.log c)
    (hG : GuessInv S i d.n ls) :
    prEvent (($ᵗ B32 : ProbComp B32) >>= fun r =>
        g5Sent2 S h d.lpk d.lsk i d.n (k (some r)) (r2St S h d.n ls lpks d.ctx kk r c0 c')
          ((c.cacheQuery (commitRInput S h d.ctx r) c0).cacheQuery
            (Sum.inr (.rho d.ctx fun j => if j = h then r else if j = h + 1 then r1 else r2))
            rho)) ≤
      prEvent (schemeRun S (((red1 S h d.lpk d.lsk i rho
          (Sum.inr (Sum.inl (.round2 d.n c')))).run s).run T) c₁ >>= fun u =>
        firstSide S h d.lpk d.lsk i rho (k u.1.1.1) u.1.1.2 u.1.2 u.2) := by
  have hcap : capStarts S i s =
      (⟨eraseN S d.n ls.hon, i + 1, some d.n, .sent1 lpks d.ctx c0⟩ : RedState S) := by
    have e := (congrArg (fun mm : MidState S => mm.1) hmid).symm
    change capStarts S i s = ⟨eraseN S d.n ls.hon, i + 1, some d.n,
      phaseOf S (ls.hon.cer d.n)⟩ at e
    rw [hs] at e
    exact e
  have hch : s.chosen = some d.n := congrArg RedState.chosen hcap
  have hph : s.ph = .sent1 lpks d.ctx c0 := congrArg RedState.ph hcap
  have hx1 : SignState.init S = ls.hon.sign d.n :=
    (congrArg (fun mm : MidState S => mm.2.1) hmid).symm
  have hc : c = joinTab S c₁ T := congrArg (fun mm : MidState S => mm.2.2) hmid
  have hsp : s.special d.n = true := by
    unfold RedState.special
    rw [hch]
    exact decide_eq_true rfl
  have hst : ∀ ph : Phase S, capStarts S i ({ s with ph := ph } : RedState S) =
      (⟨eraseN S d.n ls.hon, i + 1, some d.n, ph⟩ : RedState S) := fun ph => by
    rw [capStarts_ph, hcap]
  have hLT' : LogTab S h ls.log (joinTab S c₁ T) := hc ▸ hLT
  have hx : extractR T.logR d.ctx (h + 1) (c' (h + 1)) = some r1 :=
    (extractR_agree S h T c₁ ls.log hRT hLT' hnc d.ctx (h + 1) (c' (h + 1))
      (party_succ_ne h).1).trans he1
  have hx2 : extractR T.logR d.ctx (h + 2) (c' (h + 2)) = some r2 :=
    (extractR_agree S h T c₁ ls.log hRT hLT' hnc d.ctx (h + 2) (c' (h + 2))
      (party_succ_ne h).2).trans he2
  have hT : ∀ r : B32, round2Tab S h T.logR d.ctx c' c0 r rho (joinTab S c₁ T) =
      (c.cacheQuery (commitRInput S h d.ctx r) c0).cacheQuery
        (Sum.inr (.rho d.ctx fun j => if j = h then r else if j = h + 1 then r1 else r2))
        rho := by
    intro r
    unfold round2Tab
    rw [hx, hx2, ← hc]
    rfl
  have hB := redCer_round2_run S (lf := fun _ x => x) h d.lpk d.lsk i rho none
    (runOK_chooseS S) d.n c' s hsp lpks d.ctx c0 hph T c₁
  refine prEvent_bind_le_of_proj _ _
    (fun r : B32 =>
      (((some r : Option B32) :
          (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round2 d.n c')))),
        ((⟨eraseN S d.n ls.hon, i + 1, some d.n,
          .sent2 lpks d.ctx r (Function.update c' h c0)⟩ : RedState S),
          (ls.hon.sign d.n,
            (c.cacheQuery (commitRInput S h d.ctx r) c0).cacheQuery
              (Sum.inr (.rho d.ctx fun j =>
                if j = h then r else if j = h + 1 then r1 else r2)) rho))))
    (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round2 d.n c'))) ×
        RedState S) × RedTable S) × S.roSpec.QueryCache =>
      (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
        (u.1.1.2, u.1.2, u.2)))
    ?_ (fun _ => True) (fun u => RedTabInv S h u.1.2) (fun _ _ => trivial) (fun u hu => ?_)
    _ _ (fun a b _ hb hab => ?_)
  · refine Eq.trans ?_
      (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).symm
    rw [map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun r => ?_
    refine Eq.trans ?_ (map_pure _ _).symm
    refine congrArg (fun z : RedState S × (SignState S × WCache S) =>
      (pure (((some r : Option B32) :
        (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round2 d.n c')))), z) :
          ProbComp _)) ?_
    rw [hst, hT, ← hx1]
  · have hu1 : u.1 ∈ support (((red1 S h d.lpk d.lsk i rho
        (Sum.inr (Sum.inl (.round2 d.n c')))).run s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact redImpl_keeps S (fun _ x => x) (fun q => pure q.refuse) h d.lpk d.lsk i rho none _ s
      T hRT u.1 hu1
  · obtain ⟨⟨⟨ans', s''⟩, T''⟩, c₁''⟩ := b
    have hans : (some a : Option B32) = ans' := congrArg Prod.fst hab
    subst hans
    have hmid'' : logMid S d.n i (r2St S h d.n ls lpks d.ctx kk a c0 c',
          (c.cacheQuery (commitRInput S h d.ctx a) c0).cacheQuery
            (Sum.inr (.rho d.ctx fun j => if j = h then a else if j = h + 1 then r1 else r2))
            rho) =
        redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (s'', T'', c₁'') :=
      (logMid_setCer S d.n i ls _ ls.log _).trans (congrArg Prod.snd hab)
    have hG'' : GuessInv S i d.n (r2St S h d.n ls lpks d.ctx kk a c0 c') :=
      guessInv_setCer S i d.n ls
        (.sent2 lpks d.ctx kk a (Function.update c' h c0)) ls.log hG (fun _ => by
          rw [hs]
          rfl)
    have hLT'' : LogTab S h ls.log
        ((c.cacheQuery (commitRInput S h d.ctx a) c0).cacheQuery
          (Sum.inr (.rho d.ctx fun j => if j = h then a else if j = h + 1 then r1 else r2))
          rho) :=
      logTab_cacheQuery_unlogged S h ls.log _
        (logTab_cacheQuery_unlogged S h ls.log c hLT (.commitR d.ctx h a) c0
          (by simp [logged]))
        (.rho d.ctx fun j => if j = h then a else if j = h + 1 then r1 else r2) rho rfl
    refine cut3 S h d.lpk d.lsk i d.n rho (k (some a)) _ _ s'' T'' c₁'' lpks d.ctx kk a
      (Function.update c' h c0) r1 r2 ls.log hmid'' (Function.update_self _ _ _) ?_ ?_ ?_ ?_
      (fun e he => he) (QueryCache.cacheQuery_self _ _ _) hb hLT'' hG''
    · rw [Function.update_of_ne (party_succ_ne h).1]
      exact he1
    · rw [Function.update_of_ne (party_succ_ne h).2]
      exact he2
    · rw [Function.update_of_ne (party_succ_ne h).1]
      exact List.mem_cons_self
    · rw [Function.update_of_ne (party_succ_ne h).2]
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The round 2 cut.** -/
theorem cut2 : Cut2Stmt S h i := by
  intro d c0 oa ls c s T c₁ lpks kk r0 heq hcer hRT hLT hG
  have hJ : MidInv S d.n i false (.sent1 lpks d.ctx c0) (logMid S d.n i (ls, c)) := by
    refine ⟨rfl, rfl, ?_, Or.inl ?_, ?_, fun _ => ?_⟩
    · exact Function.update_self _ _ _
    · change phaseOf S (ls.hon.cer d.n) = _
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer d.n)).isEarly = false
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer d.n)).isDone = false
      rw [hcer]
      rfl
  have hkey0 : ∀ cx k, ls.hon.cer d.n = .done cx k →
      k = idealKey S h default (fun _ => 0) (piece0 S) := by
    intro cx k hk
    rw [hcer] at hk
    cases hk
  have hsr : ∀ (t : (World S + honestSpec S).Domain) (r : RedState S),
      midLive S d.n t (.sent1 lpks d.ctx c0) = true →
        ((stop23 S d.n t || readsRho S t r) || redStop S t r) = true := by
    intro t r hl
    unfold stop23
    rw [midLive_sent1 S d.n lpks d.ctx c0 t hl]
    rfl
  have hL := log_runUntil_mid S h d.lpk d.lsk d.n i
    (idealKey S h default (fun _ => 0) (piece0 S)) false (.sent1 lpks d.ctx c0)
    (fun t r => (stop23 S d.n t || readsRho S t r) || redStop S t r) hsr oa ls c hJ hkey0
  have hrule : runUntil (logImpl S h d.lpk d.lsk) (fun t _ => stop23 S d.n t) oa ls =
      runUntil (logImpl S h d.lpk d.lsk)
        (fun t ls => (stop23 S d.n t || readsRho S t (logMid S d.n i (ls, ∅)).1) ||
          redStop S t (logMid S d.n i (ls, ∅)).1) oa ls :=
    runUntil_congr_inv (logImpl S h d.lpk d.lsk) _ _
      (fun ls : LogState S =>
        ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0 ∨ ls.hon.cer d.n = .failed)
      (fun t ls hI => (rule2_log S d.n i t ls
        (by rcases hI with e | e <;> rw [e] <;> rfl)
        (by
          intro a b c dd hh
          rcases hI with e | e <;>
          · rw [e] at hh
            cases hh)).symm)
      (fun t ls hI hst w hw => log_step_cer_stay S h d.lpk d.lsk d.n _ (stop23 S d.n)
        (fun q hq hsc => cerStep_sent1_fail S h d.lpk d.lsk d.n lpks d.ctx kk r0 c0 q hq hsc)
        t ls hst hI w hw) oa ls (Or.inl hcer)
  have hR := red_runUntil_mid S (runOK_chooseS S)
    (fwd := fun q => (pure q.refuse : SchemeComp S _)) (h := h)
    (lpk := d.lpk) (lsk := d.lsk) (i := i) (rho := default) (th := none) (n := d.n)
    (key := idealKey S h default (fun _ => 0) (piece0 S)) false
    (.sent1 lpks d.ctx c0) (fun h0 => absurd h0 Bool.false_ne_true)
    (fun t r => (stop23 S d.n t || readsRho S t r) || redStop S t r) hsr oa s T c₁ (heq ▸ hJ)
  -- the side of the ideal game: the seed is not read before the stop
  have hred : ∀ rho : B32, firstSide S h d.lpk d.lsk i rho oa s T c₁ =
      schemeRun S ((runUntil (red1 S h d.lpk d.lsk i default)
          (fun t s => (stop23 S d.n t || readsRho S t (capStarts S i s)) ||
            redStop S t (capStarts S i s)) oa s).run T) c₁ >>=
        firstRest S h d.lpk d.lsk i rho := by
    intro rho
    rw [firstSide_cut S h d.lpk d.lsk i rho
      (fun t s => (stop23 S d.n t || readsRho S t (capStarts S i s)) ||
        redStop S t (capStarts S i s))
      (fun t s hst => by rw [redStop_capStarts, hst]; exact Bool.or_true _) oa s T c₁,
      red_runUntil_rho S (fun _ x => x) (fun q => pure q.refuse) h d.lpk d.lsk i none rho
        default _ (fun t s hr => by
          rw [readsRho_capStarts, hr, Bool.or_true, Bool.true_or]) oa s]
  simp only [hred]
  refine le_of_le_of_eq ?_ (prEvent_bind_bind_swap
    (schemeRun S ((runUntil (red1 S h d.lpk d.lsk i default)
      (fun t s => (stop23 S d.n t || readsRho S t (capStarts S i s)) ||
        redStop S t (capStarts S i s)) oa s).run T) c₁)
    ($ᵗ B32 : ProbComp B32) (fun z rho => firstRest S h d.lpk d.lsk i rho z))
  unfold g5Sent1
  rw [hrule]
  refine prEvent_bind_le_of_proj _ _
    (fun z : (LogStop S) × WCache S => (z.1.1, logMid S d.n i (z.1.2, z.2)))
    (fun u : Stop1 S =>
      (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
        (u.1.1.2, u.1.2, u.2)))
    (hL.trans ((congrArg (runUntil (midImpl S h d.lpk d.lsk d.n
        (idealKey S h default (fun _ => 0) (piece0 S)))
      (fun t (m : MidState S) => (stop23 S d.n t || readsRho S t m.1) || redStop S t m.1) oa)
      heq).trans hR.symm))
    (fun z => GuessInv S i d.n z.1.2 ∧
      (z.1.2.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0 ∨ z.1.2.hon.cer d.n = .failed) ∧
      LogTab S h z.1.2.log z.2 ∧
      ∀ (t : (World S + honestSpec S).Domain)
        (k : (World S + honestSpec S).Range t → AdvProg S),
        z.1.1 = Sum.inr ⟨t, k⟩ → stop23 S d.n t = true)
    (fun u => RedTabInv S h u.1.2) (fun z hz => ?_) (fun u hu => ?_) _ _
    (fun a b ha hb hab => ?_)
  · have hz0 : z.1 ∈ support (runUntil (logImpl S h d.lpk d.lsk)
        (fun t ls => (stop23 S d.n t || readsRho S t (logMid S d.n i (ls, ∅)).1) ||
          redStop S t (logMid S d.n i (ls, ∅)).1) oa ls) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hz
    have hz1 : z.1 ∈ support (runUntil (logImpl S h d.lpk d.lsk) (fun t _ => stop23 S d.n t)
        oa ls) := by
      rw [hrule]
      exact hz0
    exact ⟨log_runUntil_guessInv S h d.lpk d.lsk i d.n _ oa ls hG z.1 hz1,
      cut_round2_state S h d.lpk d.lsk d.n lpks d.ctx kk r0 c0 oa ls hcer z.1 hz1,
      log_runUntil_logTab S h d.lpk d.lsk _ oa ls c hLT z hz,
      fun t k he => runUntil_stopped (logImpl S h d.lpk d.lsk) (fun t _ => stop23 S d.n t)
        oa ls z.1 hz1 t k he⟩
  · have hu1 : u.1 ∈ support ((runUntil (red1 S h d.lpk d.lsk i default)
        (fun t s => (stop23 S d.n t || readsRho S t (capStarts S i s)) ||
          redStop S t (capStarts S i s)) oa s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact red_runUntil_redTabInv S (fun _ x => x) (fun q => pure q.refuse) h d.lpk d.lsk i
      default none _ oa s T hRT u.1 hu1
  · obtain ⟨⟨st, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨st', s'⟩, T'⟩, c₁'⟩ := b
    obtain ⟨hG', hcer', hLT', hstop'⟩ := ha
    have hst : st = st' := congrArg Prod.fst hab
    have hmid : logMid S d.n i (ls', c') =
        redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (s', T', c₁') := congrArg Prod.snd hab
    subst hst
    have hLTw : ∀ r : B32, LogTab S h ls'.log (c'.cacheQuery (commitRInput S h d.ctx r) c0) :=
      fun r => logTab_cacheQuery_unlogged S h ls'.log c' hLT' (.commitR d.ctx h r) c0
        (by simp [logged])
    have hcerE : (∃ lpks ctx kk r0 c0, ls'.hon.cer d.n = .sent1 lpks ctx kk r0 c0) ∨
        ls'.hon.cer d.n = .failed := by
      rcases hcer' with e | e
      · exact Or.inl ⟨_, _, _, _, _, e⟩
      · exact Or.inr e
    change prEvent (($ᵗ B32 : ProbComp B32) >>= fun r =>
        (fun a : LogRes S => winIdx S i a) <$>
          rhoE S h (rhoPick S h) d (some (st, ls')) r
            (c'.cacheQuery (commitRInput S h d.ctx r) c0)) ≤ _
    rcases st with out | ⟨t, k⟩
    · -- the run ended before round 2: the ceremony holds no key
      refine le_of_eq_of_le (prEvent_bind_zero _ _ fun r _ =>
        rhoE_zero S h i d _ r _ (hLTw r) fun T' _ =>
          strE_zero_ended S h i d out ls' r T' hG' ?_) zero_le
      intro cctx key' hd
      rcases hcer' with e | e <;>
      · rw [e] at hd
        cases hd
    · have ht : stop23 S d.n t = true := hstop' t k rfl
      rcases t with w | q | sq
      · cases ht
      swap
      · cases ht
      rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, dq⟩ | ⟨m, tt, sg⟩
      case start => cases ht
      case round4 => cases ht
      case round5 => cases ht
      case round3 =>
        have hm : m = d.n := by simpa [stop23, isRound2, isRound3] using ht
        subst hm
        exact le_of_eq_of_le (prEvent_bind_zero _ _ fun r _ =>
          rhoE_zero S h i d _ r _ (hLTw r) fun T' _ =>
            strE_zero_round3 S h i d rq k ls' r T' hG' hcerE) zero_le
      have hm : m = d.n := by simpa [stop23, isRound2, isRound3] using ht
      subst hm
      rcases hcer' with hc1 | hcf
      swap
      · exact le_of_eq_of_le (prEvent_bind_zero _ _ fun r _ =>
          rhoE_zero S h i d _ r _ (hLTw r) fun T' hT' =>
            strE_zero S h i d _ r T' hG' hT' (Or.inl hcf)) zero_le
      by_cases hbad : LogBad S ls'
      · exact le_of_eq_of_le (prEvent_bind_zero _ _ fun r _ =>
          rhoE_zero S h i d _ r _ (hLTw r) fun T' hT' =>
            strE_zero S h i d _ r T' hG' hT' (Or.inr hbad)) zero_le
      have hnc : ¬ LogCollision S ls'.log := fun hh => hbad (Or.inl hh)
      have hG2 : ∀ r : B32, GuessInv S i d.n (r2St S h d.n ls' lpks d.ctx kk r c0 cq) :=
        fun r => guessInv_setCer S i d.n ls'
          (.sent2 lpks d.ctx kk r (Function.update cq h c0)) ls'.log hG' (fun _ => by
            rw [hc1]
            rfl)
      have hnoex : ∀ (j : Party), j ≠ h →
          extractR (logROf S ls'.log) d.ctx j (cq j) = none →
          prEvent (($ᵗ B32 : ProbComp B32) >>= fun r =>
            (fun a : LogRes S => winIdx S i a) <$>
              rhoE S h (rhoPick S h) d
                (some ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n cq)), k⟩ :
                  Stopped (World S + honestSpec S) (AdvOut S)), ls')) r
                (c'.cacheQuery (commitRInput S h d.ctx r) c0)) = 0 := by
        intro j hj hnone
        have hor : extractR (logROf S ls'.log) d.ctx (h + 1) (cq (h + 1)) = none ∨
            extractR (logROf S ls'.log) d.ctx (h + 2) (cq (h + 2)) = none := by
          rcases party_ne_cases h j hj with e | e
          · exact Or.inl (e ▸ hnone)
          · exact Or.inr (e ▸ hnone)
        refine prEvent_bind_zero _ _ fun r _ => ?_
        rw [g5_round2_none S h i d cq k ls' r _ lpks kk r0 c0 hc1 hor]
        refine g5Sent2_zero_noextract S h d.lpk d.lsk i d.n _ _ _ lpks d.ctx kk r
          (Function.update cq h c0) ls'.log j hj (hG2 r) (hLTw r) (Function.update_self _ _ _)
          ?_ (fun e he => he) ?_
        · rw [Function.update_of_ne hj]
          rcases party_ne_cases h j hj with e | e
          · rw [e]
            exact List.mem_cons_self
          · rw [e]
            exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [Function.update_of_ne hj]
          exact hnone
      rcases he1 : extractR (logROf S ls'.log) d.ctx (h + 1) (cq (h + 1)) with _ | r1
      · exact le_of_eq_of_le (hnoex (h + 1) (party_succ_ne h).1 he1) zero_le
      rcases he2 : extractR (logROf S ls'.log) d.ctx (h + 2) (cq (h + 2)) with _ | r2
      · exact le_of_eq_of_le (hnoex (h + 2) (party_succ_ne h).2 he2) zero_le
      -- both strings are found: the seed is drawn and written on both sides
      refine le_of_eq_of_le (congrArg prEvent (bind_congr fun r =>
        g5_round2_some S h i d cq k ls' r _ lpks kk r0 c0 r1 r2 hc1 he1 he2)) ?_
      rw [prEvent_bind_bind_swap]
      refine prEvent_bind_mono_of_support _ _ _ fun rho _ => ?_
      rw [firstRest_inr S h d.lpk d.lsk i rho _ k s' T' c₁' rfl]
      exact round2_step_le S h i rho d cq k ls' c' s' T' c₁' lpks kk r0 c0 r1 r2 hmid hc1 he1
        he2 hnc hb hLT' hG'

end Cut

end Group101Proof
