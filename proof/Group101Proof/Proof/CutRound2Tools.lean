import Group101Proof.Proof.CutRound3

/-!
# Tools for the round 2 cut

`Proof/Plan.md`, section 13.

* `readsRho_capStarts`, `rule2_log`: the rule of the stage before round 2, widened to hold
  the answers that read the matrix seed and the rule of the first stage, is on the image of
  the game with the list the rule of the last game, where the guessed ceremony has round 1
  sent or is at a fault.
* `g5r3_zero`, `g5Sent2_zero`, `g5Sent2_zero_noextract`: from the answer of round 2, the
  runs that cannot be won: a fault, a bad event, or a commitment for which the list of that
  moment gave no string (then a check of round 3 that passes makes a bad event).
* `log_runOn_guessInv`, `log_runOn_logTab`, `log_runOn_failed`, `logImpl_step_fail`,
  `round3View_not_sent2`: what a run that is taken up again keeps.
* `strE_zero`, `strE_zero_ended`, `strE_zero_round3`: at the round 2 cut, the runs that
  cannot be won.
* `r2St`, `strE_round2`, `g5_round2_some`, `g5_round2_none`: the rest of the last game from
  a round 2 query of the guessed ceremony with round 1 sent, by whether both strings were
  found in the list.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- Whether an answer reads the matrix seed does not depend on the count. -/
theorem readsRho_capStarts (i : ℕ) (t : (World S + honestSpec S).Domain) (s : RedState S) :
    readsRho S t (capStarts S i s) = readsRho S t s := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> rfl
  · rfl

/-- **The widened rule of the stage before round 2, on the image of the game with the
list**, where round 3 and round 4 of the guessed ceremony are not answered. -/
theorem rule2_log (n i : ℕ) (t : (World S + honestSpec S).Domain) (ls : LogState S)
    (hns3 : (phaseOf S (ls.hon.cer n)).isSent3 = false)
    (hns4 : ∀ a b c d, phaseOf S (ls.hon.cer n) ≠ .sent4 a b c d) :
    ((stop23 S n t || readsRho S t (logMid S n i (ls, ∅)).1) ||
      redStop S t (logMid S n i (ls, ∅)).1) = stop23 S n t := by
  rw [redStop_logMid_false S n i t ls hns3, Bool.or_false]
  rcases t with w | q | sq
  · rfl
  · rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, dq⟩ | ⟨m, tt, sg⟩
    case round2 =>
      by_cases hm : m = n
      · have e : stop23 S n (Sum.inr (Sum.inl (.round2 m cq))) = true := by
          subst hm
          simp [stop23, isRound2]
        rw [e]
        rfl
      · have h2 : decide ((some n : Option ℕ) = some m) = false :=
          decide_eq_false fun e => hm (Option.some.inj e).symm
        change (stop23 S n (Sum.inr (Sum.inl (.round2 m cq))) ||
          (decide ((some n : Option ℕ) = some m) && _)) = _
        rw [h2, Bool.false_and, Bool.or_false]
    case round5 =>
      have hgen : ∀ ph : Phase S, (∀ a b c d, ph ≠ .sent4 a b c d) →
          readsRho S (Sum.inr (Sum.inl (.round5 m tt sg)))
            (⟨eraseN S n ls.hon, i + 1, some n, ph⟩ : RedState S) = false := by
        intro ph hph
        cases ph
        case sent4 a b c d => exact absurd rfl (hph a b c d)
        all_goals simp [readsRho]
      change (stop23 S n (Sum.inr (Sum.inl (.round5 m tt sg))) ||
        readsRho S (Sum.inr (Sum.inl (.round5 m tt sg)))
          (⟨eraseN S n ls.hon, i + 1, some n, phaseOf S (ls.hon.cer n)⟩ : RedState S)) = _
      rw [hgen _ hns4, Bool.or_false]
    all_goals exact Bool.or_false _
  · rfl

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- **At a round 3 point, a fault or a bad event leaves no win.** -/
theorem g5r3_zero (n : ℕ) (z : LogStop S) (c : WCache S) (hG : GuessInv S i n z.2)
    (hLT : LogTab S h z.2.log c) (hno : z.2.hon.cer n = .failed ∨ LogBad S z.2) :
    prEvent (worldRun S (atRound3 S h lpk lsk n z) c >>= fun x =>
      (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) = 0 := by
  rcases hv : round3View S n z with _ | v
  · rw [g5r3_none S h lpk lsk i n z c hv]
    refine prEvent_bind_zero _ _ fun kh _ => logRest_zero S h lpk lsk i n _ _
      (guessInv_mapLog S i n n _ (setPrivate_rank S kh) _ hG) ?_
    rcases hno with hf | hb
    · left
      change (mapLog S n (setPrivate S kh) z.2).hon.cer n = _
      rw [mapLog_cer_self, hf]
      rfl
    · exact Or.inr (logBad_mono S (logLe_mapLog S n _ z.2).1 hb)
  · obtain ⟨hz, hs⟩ := round3View_some S hv
    obtain ⟨st, ls⟩ := z
    have hz' : st = Sum.inr ⟨Sum.inr (Sum.inl (.round3 n v.r')), v.k'⟩ := hz
    have hs' : ls.hon.cer n = .sent2 v.lpks v.ctx v.kOld v.rOwn v.c := hs
    have hG' : GuessInv S i n ls := hG
    have hLT' : LogTab S h ls.log c := hLT
    subst hz'
    have hb : LogBad S ls := by
      rcases hno with hf | hb
      · have hf' : ls.hon.cer n = .failed := hf
        rw [hs'] at hf'
        cases hf'
      · exact hb
    rw [round3_regroup S h lpk lsk i n v.r' v.k' ls c v.lpks v.ctx v.kOld v.rOwn v.c hs']
    refine prEvent_bind_zero _ _ fun a ha => ?_
    obtain ⟨-, hsub, -, -⟩ := round3_support S h ls c v.ctx v.c _ hLT' a ha
    obtain ⟨o, l, c''⟩ := a
    rcases o with _ | x
    · exact failCont_zero S h lpk lsk i n v.k' ls l c'' hG'
    · have hGl : GuessInv S i n ({ ls with log := l } : LogState S) := hG'
      have hGst := guessInv_setCer S i n ({ ls with log := l } : LogState S)
        (.sent3 v.lpks v.ctx v.c (Function.update v.r' h v.rOwn) ⟨x.1, piece0 S, 0, x.2⟩) l hGl
        (fun _ => by
          change cerLive S (ls.hon.cer n) = true
          rw [hs']
          rfl)
      exact g5Sent3_zero S h lpk lsk i n x.1 v.ctx x.2 _ _ c'' hGst
        (logBad_mono S ⟨hsub, fun _ he => he⟩ hb)

/-- **From the answer of round 2, a fault or a bad event leaves no win.** -/
theorem g5Sent2_zero (n : ℕ) (oa : AdvProg S) (ls : LogState S) (c : WCache S)
    (hG : GuessInv S i n ls) (hLT : LogTab S h ls.log c)
    (hno : ls.hon.cer n = .failed ∨ LogBad S ls) :
    prEvent (g5Sent2 S h lpk lsk i n oa ls c) = 0 := by
  unfold g5Sent2
  rw [worldRun_bind, bind_assoc]
  refine prEvent_bind_zero _ _ fun z hz => ?_
  have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t)
      oa ls) := mem_support_of_mem_support_simulateQ_run _ _ c hz
  refine g5r3_zero S h lpk lsk i n z.1 z.2
    (log_runUntil_guessInv S h lpk lsk i n _ oa ls hG z.1 hz1)
    (log_runUntil_logTab S h lpk lsk _ oa ls c hLT z hz) ?_
  rcases hno with hf | hb
  · left
    exact (log_runUntil_cer_stay S h lpk lsk n .failed (isRound3 S n)
      (fun q _ _ => cerStep_failed S h lpk lsk q) oa ls (Or.inl hf) z.1 hz1).elim id id
  · exact Or.inr (log_runUntil_bad S h lpk lsk _ oa ls hb z.1 hz1)

/-- **From the answer of round 2, a commitment for which the list of that moment gave no
string leaves no win**: a check of round 3 that passes puts an opening into the list, and
then a bad event holds. -/
theorem g5Sent2_zero_noextract (n : ℕ) (oa : AdvProg S) (ls : LogState S) (c : WCache S)
    (lpks : Party → S.PK) (ctx : B64) (kk r : B32) (cc : Party → B32) (l₂ : HLog S)
    (j : Party) (hj : j ≠ h) (hG : GuessInv S i n ls) (hLT : LogTab S h ls.log c)
    (hs : ls.hon.cer n = .sent2 lpks ctx kk r cc) (hval : (cc j, l₂) ∈ ls.vals)
    (hl₂ : ∀ e ∈ l₂, e ∈ ls.log) (hnone : extractR (logROf S l₂) ctx j (cc j) = none) :
    prEvent (g5Sent2 S h lpk lsk i n oa ls c) = 0 := by
  unfold g5Sent2
  rw [worldRun_bind, bind_assoc]
  refine prEvent_bind_zero _ _ fun z hz => ?_
  have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t)
      oa ls) := mem_support_of_mem_support_simulateQ_run _ _ c hz
  have hGz := log_runUntil_guessInv S h lpk lsk i n _ oa ls hG z.1 hz1
  have hLTz := log_runUntil_logTab S h lpk lsk _ oa ls c hLT z hz
  have hle := log_runUntil_le S h lpk lsk _ oa ls z.1 hz1
  have hcer := cut_round3_state S h lpk lsk n lpks ctx kk r cc oa ls hs z.1 hz1
  have hstop := runUntil_stopped (logImpl S h lpk lsk) (fun t _ => isRound3 S n t) oa ls
    z.1 hz1
  obtain ⟨⟨st, ls'⟩, c'⟩ := z
  have hGz' : GuessInv S i n ls' := hGz
  have hLTz' : LogTab S h ls'.log c' := hLTz
  have hle' : LogLe S ls ls' := hle
  have hcer' : ls'.hon.cer n = .sent2 lpks ctx kk r cc ∨ ls'.hon.cer n = .failed := hcer
  change prEvent (worldRun S (atRound3 S h lpk lsk n (st, ls')) c' >>= fun x =>
    (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) = 0
  rcases hcer' with hc2 | hcf
  swap
  · exact g5r3_zero S h lpk lsk i n (st, ls') c' hGz' hLTz' (Or.inl hcf)
  rcases st with out | ⟨t, k⟩
  · rw [g5r3_none S h lpk lsk i n _ c' rfl]
    refine prEvent_bind_zero _ _ fun kh _ => logRest_ended_zero S h lpk lsk i n out _ _
      (guessInv_mapLog S i n n _ (setPrivate_rank S kh) ls' hGz') ?_
    intro cctx key' hd
    rw [mapLog_cer_self, hc2] at hd
    cases hd
  · have ht : isRound3 S n t = true := hstop t k rfl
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
    rw [round3_regroup S h lpk lsk i m rq k ls' c' lpks ctx kk r cc hc2]
    refine prEvent_bind_zero _ _ fun a ha => ?_
    obtain ⟨-, hsub', -, hI4⟩ := round3_support S h ls' c' ctx cc _ hLTz' a ha
    obtain ⟨o, l, c''⟩ := a
    rcases o with _ | x
    · exact failCont_zero S h lpk lsk i m k ls' l c'' hGz'
    · have hGl : GuessInv S i m ({ ls' with log := l } : LogState S) := hGz'
      have hGst := guessInv_setCer S i m ({ ls' with log := l } : LogState S)
        (.sent3 lpks ctx cc (Function.update rq h r) ⟨x.1, piece0 S, 0, x.2⟩) l hGl
        (fun _ => by
          change cerLive S (ls'.hon.cer m) = true
          rw [hc2]
          rfl)
      refine g5Sent3_zero S h lpk lsk i m x.1 ctx x.2 _ _ c'' hGst ?_
      by_contra hnb
      have hnc : ¬ LogCollision S l := fun hh => hnb (Or.inl hh)
      have hno : ¬ LogOpened S ls'.vals l := fun hh => hnb (Or.inr hh)
      have hex := extractR_of_opened S l₂ l ls'.vals ctx j (cc j) _
        (fun e he => hsub' e (hle'.1 e (hl₂ e he))) (hle'.2 _ hval) ((hI4 x rfl).1 j hj) hnc hno
      rw [hnone] at hex
      cases hex

/-! ## What a run that is taken up again keeps -/

/-- A run taken up again keeps the guess. -/
theorem log_runOn_guessInv (n : ℕ)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) (z : LogStop S)
    (hG : GuessInv S i n z.2) :
    ∀ y ∈ support (runOn (logImpl S h lpk lsk) stop z), GuessInv S i n y.2 := by
  obtain ⟨st, s⟩ := z
  rcases st with a | ⟨t, k⟩
  · intro y hy
    change y ∈ support (pure (Sum.inl a, s) : OracleComp (World S) _) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hG
  · exact log_runUntil_guessInv S h lpk lsk i n stop _ s hG

/-- A run taken up again, with the table, keeps the agreement of the list and the table. -/
theorem log_runOn_logTab (stop : (World S + honestSpec S).Domain → LogState S → Bool)
    (z : LogStop S) (c : WCache S) (hT : LogTab S h z.2.log c) :
    ∀ y ∈ support (worldRun S (runOn (logImpl S h lpk lsk) stop z) c),
      LogTab S h y.1.2.log y.2 := by
  obtain ⟨st, s⟩ := z
  rcases st with a | ⟨t, k⟩
  · intro y hy
    change y ∈ support (pure ((Sum.inl a, s), c) : ProbComp _) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hT
  · exact log_runUntil_logTab S h lpk lsk stop _ s c hT

/-- A run taken up again leaves a ceremony at a fault at a fault. -/
theorem log_runOn_failed (n : ℕ) (sc : (World S + honestSpec S).Domain → Bool) (z : LogStop S)
    (hf : z.2.hon.cer n = .failed) :
    ∀ y ∈ support (runOn (logImpl S h lpk lsk) (fun t _ => sc t) z),
      y.2.hon.cer n = .failed := by
  obtain ⟨st, s⟩ := z
  rcases st with a | ⟨t, k⟩
  · intro y hy
    change y ∈ support (pure (Sum.inl a, s) : OracleComp (World S) _) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hf
  · intro y hy
    exact (log_runUntil_cer_stay S h lpk lsk n .failed sc
      (fun q _ _ => cerStep_failed S h lpk lsk q) _ s (Or.inl hf) y hy).elim id id

/-- **A ceremony query that the honest party refuses with a fault leaves the ceremony at a
fault**, in the game with the list. -/
theorem logImpl_step_fail (n : ℕ) (q : CerQuery S) (s : LogState S) (hq : q.handle = n)
    (hf : cerStep S h lpk lsk q (s.hon.cer n) = pure (q.refuse, .failed)) :
    ∀ w ∈ support ((logImpl S h lpk lsk (Sum.inr (Sum.inl q))).run s),
      w.2.hon.cer n = .failed := by
  intro w hw
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  change (logAfter S h _ s y.1.2 y.2).hon.cer n = _
  rw [logAfter_hon]
  have hy1 : y.1 ∈ support ((realImpl S h lpk lsk (Sum.inr (Sum.inl q))).run s.hon) :=
    mem_support_of_mem_support_simulateQ_run _ _ s.log hy
  rw [realImpl_apply_cer] at hy1
  obtain ⟨ac, hac, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
  erw [support_pure, Set.mem_singleton_iff] at hy1
  rw [hy1]
  subst hq
  change Function.update s.hon.cer q.handle ac.2 q.handle = .failed
  rw [Function.update_self]
  rw [hf, support_pure, Set.mem_singleton_iff] at hac
  rw [hac]

/-- A stopped run in which round 2 of the ceremony `n` is not answered is no round 3 query
with round 2 answered. -/
theorem round3View_not_sent2 (n : ℕ) (z : LogStop S)
    (hns : ∀ a b c d e, z.2.hon.cer n ≠ .sent2 a b c d e) : round3View S n z = none := by
  unfold round3View
  split
  · rename_i hc
    exact absurd hc (hns _ _ _ _ _)
  · rfl

/-! ## The round 2 cut: the runs that cannot be won -/

/-- **At the round 2 cut, a fault or a bad event leaves no win.** -/
theorem strE_zero (d : StrData S) (z : LogStop S) (r : B32) (T : WCache S)
    (hG : GuessInv S i d.n z.2) (hLT : LogTab S h z.2.log T)
    (hno : z.2.hon.cer d.n = .failed ∨ LogBad S z.2) :
    prEvent ((fun a : LogRes S => winIdx S i a) <$>
      strE S h (Sum.inl d) (some z) r T) = 0 := by
  simp only [strE, map_bind, worldRun_bind, bind_assoc]
  refine prEvent_bind_zero _ _ fun z2 hz2 => ?_
  have hz21 : z2.1 ∈ support (runOn (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
      (z.1, mapLog S d.n (setString S r) z.2)) :=
    mem_support_of_mem_support_simulateQ_run _ _ T hz2
  have hGm : GuessInv S i d.n (mapLog S d.n (setString S r) z.2) :=
    guessInv_mapLog S i d.n d.n _ (setString_rank S r) _ hG
  refine g5r3_zero S h d.lpk d.lsk i d.n z2.1 z2.2
    (log_runOn_guessInv S h d.lpk d.lsk i d.n _ (z.1, mapLog S d.n (setString S r) z.2) hGm
      z2.1 hz21)
    (log_runOn_logTab S h d.lpk d.lsk _ (z.1, mapLog S d.n (setString S r) z.2) T hLT z2 hz2)
    ?_
  rcases hno with hf | hb
  · left
    refine log_runOn_failed S h d.lpk d.lsk d.n (isRound3 S d.n)
      (z.1, mapLog S d.n (setString S r) z.2) ?_ z2.1 hz21
    change (mapLog S d.n (setString S r) z.2).hon.cer d.n = _
    rw [mapLog_cer_self, hf]
    rfl
  · exact Or.inr (logBad_mono S
      (logLe_trans S _ _ _ (logLe_mapLog S d.n _ z.2).1
        (log_runOn_le S h d.lpk d.lsk _ (z.1, mapLog S d.n (setString S r) z.2) z2.1 hz21)) hb)

/-- **A run that ended before the round 2 query is not won.** -/
theorem strE_zero_ended (d : StrData S) (out : AdvOut S) (ls : LogState S) (r : B32)
    (T : WCache S) (hG : GuessInv S i d.n ls)
    (hnd : ∀ cctx key, ls.hon.cer d.n ≠ .done cctx key) :
    prEvent ((fun a : LogRes S => winIdx S i a) <$>
      strE S h (Sum.inl d)
        (some ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls)) r T) = 0 := by
  simp only [strE, map_bind, runOn, pure_bind]
  rw [g5r3_none S h d.lpk d.lsk i d.n _ T rfl]
  refine prEvent_bind_zero _ _ fun kh _ => logRest_ended_zero S h d.lpk d.lsk i d.n out _ _
    (guessInv_mapLog S i d.n d.n _ (setPrivate_rank S kh) _
      (guessInv_mapLog S i d.n d.n _ (setString_rank S r) _ hG)) ?_
  intro cctx key' hd
  rw [mapLog_cer_self, mapLog_cer_self] at hd
  refine hnd cctx key' ?_
  rcases hc : ls.hon.cer d.n with _ | _ | _ | _ | _ | _ | _ <;> rw [hc] at hd <;> first
    | exact hd
    | cases hd

/-- **A round 3 query of the guessed ceremony before its round 2 query is not won.** -/
theorem strE_zero_round3 (d : StrData S) (r' : Party → B32) (k : Option B32 → AdvProg S)
    (ls : LogState S) (r : B32) (T : WCache S) (hG : GuessInv S i d.n ls)
    (hcer : (∃ lpks ctx kk r0 c0, ls.hon.cer d.n = .sent1 lpks ctx kk r0 c0) ∨
      ls.hon.cer d.n = .failed) :
    prEvent ((fun a : LogRes S => winIdx S i a) <$>
      strE S h (Sum.inl d)
        (some ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 d.n r')), k⟩ :
          Stopped (World S + honestSpec S) (AdvOut S)), ls)) r T) = 0 := by
  have e : runOn (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
      ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 d.n r')), k⟩ :
        Stopped (World S + honestSpec S) (AdvOut S)), mapLog S d.n (setString S r) ls) =
      pure ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 d.n r')), k⟩ :
        Stopped (World S + honestSpec S) (AdvOut S)), mapLog S d.n (setString S r) ls) :=
    (runUntil_query_bind (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
      (Sum.inr (Sum.inl (.round3 d.n r'))) k _).trans (ite_eq_left (isRound3_self S d.n r'))
  simp only [strE, map_bind]
  rw [e, pure_bind]
  have hGm : GuessInv S i d.n (mapLog S d.n (setString S r) ls) :=
    guessInv_mapLog S i d.n d.n _ (setString_rank S r) _ hG
  have hcm : (∃ lpks ctx kk r0 c0, (mapLog S d.n (setString S r) ls).hon.cer d.n =
      .sent1 lpks ctx kk r0 c0) ∨ (mapLog S d.n (setString S r) ls).hon.cer d.n = .failed := by
    rw [mapLog_cer_self]
    rcases hcer with ⟨lpks, ctx, kk, r0, c0, e1⟩ | e1
    · exact Or.inl ⟨lpks, ctx, kk, r, c0, by rw [e1]; rfl⟩
    · exact Or.inr (by rw [e1]; rfl)
  rw [g5r3_none S h d.lpk d.lsk i d.n _ T (round3View_not_sent2 S d.n _ (by
    intro a b c dd e he
    rcases hcm with ⟨lpks, ctx, kk, r0, c0, e1⟩ | e1 <;>
    · rw [e1] at he
      cases he))]
  refine prEvent_bind_zero _ _ fun kh _ => ?_
  refine Eq.trans (congrArg prEvent (logRest_inr S h d.lpk d.lsk i
    (Sum.inr (Sum.inl (.round3 d.n r'))) k
    (mapLog S d.n (setPrivate S kh) (mapLog S d.n (setString S r) ls)) T)) ?_
  refine prEvent_bind_zero _ _ fun w hw => ?_
  have hw1 : w.1 ∈ support ((logImpl S h d.lpk d.lsk
      (Sum.inr (Sum.inl (.round3 d.n r')))).run
      (mapLog S d.n (setPrivate S kh) (mapLog S d.n (setString S r) ls))) :=
    mem_support_of_mem_support_simulateQ_run _ _ T hw
  have hGk : GuessInv S i d.n
      (mapLog S d.n (setPrivate S kh) (mapLog S d.n (setString S r) ls)) :=
    guessInv_mapLog S i d.n d.n _ (setPrivate_rank S kh) _ hGm
  refine logSide_zero S h d.lpk d.lsk i d.n _ _ _
    ((logImpl_step_guess S h d.lpk d.lsk _ _ w.1 hw1).2 i d.n hGk) (Or.inl ?_)
  refine logImpl_step_fail S h d.lpk d.lsk d.n (.round3 d.n r') _ rfl ?_ w.1 hw1
  rw [mapLog_cer_self]
  rcases hcm with ⟨lpks, ctx, kk, r0, c0, e1⟩ | e1 <;>
  · rw [e1]
    rfl

/-! ## The round 2 cut: the rest of the last game from the query -/

/-- The state of the game with the list after the round 2 answer of the guessed ceremony. -/
def r2St (n : ℕ) (ls : LogState S) (lpks : Party → S.PK) (ctx : B64) (kk r c0 : B32)
    (c' : Party → B32) : LogState S :=
  ⟨⟨Function.update ls.hon.cer n (.sent2 lpks ctx kk r (Function.update c' h c0)),
      ls.hon.sign⟩,
    ls.sr, ls.log, (c' (h + 1), ls.log) :: (c' (h + 2), ls.log) :: ls.vals⟩

/-- **The rest of the last game from a round 2 query of the guessed ceremony with round 1
sent, once the string is put into the state**: the answer, and the rest from the answer of
round 2. -/
theorem strE_round2 (d : StrData S) (c' : Party → B32) (k : Option B32 → AdvProg S)
    (ls : LogState S) (r : B32) (T : WCache S) (lpks : Party → S.PK) (kk r0 c0 : B32)
    (hs : ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0) :
    (fun a : LogRes S => winIdx S i a) <$>
        strE S h (Sum.inl d)
          (some ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
            Stopped (World S + honestSpec S) (AdvOut S)), ls)) r T =
      g5Sent2 S h d.lpk d.lsk i d.n (k (some r))
        (r2St S h d.n ls lpks d.ctx kk r c0 c') T := by
  have hs' : (mapLog S d.n (setString S r) ls).hon.cer d.n = .sent1 lpks d.ctx kk r c0 := by
    rw [mapLog_cer_self, hs]
    rfl
  have hupd : Function.update (mapLog S d.n (setString S r) ls).hon.cer d.n
        (.sent2 lpks d.ctx kk r (Function.update c' h c0)) =
      Function.update ls.hon.cer d.n (.sent2 lpks d.ctx kk r (Function.update c' h c0)) :=
    Function.update_idem _ _ _
  have e2 : (logImpl S h d.lpk d.lsk (Sum.inr (Sum.inl (.round2 d.n c')))).run
        (mapLog S d.n (setString S r) ls) =
      pure ((some r : Option B32), r2St S h d.n ls lpks d.ctx kk r c0 c') :=
    (logImpl_round2_sent1 S h d.lpk d.lsk d.n c' _ lpks d.ctx kk r c0 hs').trans
      (congrArg (fun f => (pure ((some r : Option B32),
        (⟨⟨f, ls.hon.sign⟩, ls.sr, ls.log,
          (c' (h + 1), ls.log) :: (c' (h + 2), ls.log) :: ls.vals⟩ : LogState S)) :
            OracleComp (World S) (Option B32 × LogState S))) hupd)
  have e : runOn (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
      ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
        Stopped (World S + honestSpec S) (AdvOut S)), mapLog S d.n (setString S r) ls) =
      runUntil (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t) (k (some r))
        (r2St S h d.n ls lpks d.ctx kk r c0 c') :=
    (runUntil_query_bind (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
      (Sum.inr (Sum.inl (.round2 d.n c'))) k _).trans
      ((ite_eq_right Bool.false_ne_true).trans
        ((congrArg (· >>= fun w => runUntil (logImpl S h d.lpk d.lsk)
          (fun t _ => isRound3 S d.n t) (k w.1) w.2) e2).trans (pure_bind _ _)))
  simp only [strE, map_bind]
  rw [e]
  unfold g5Sent2
  rfl

/-- The commitments of a round 2 query at which the run stopped, with round 1 sent. -/
theorem round2View_sent1 (n : ℕ) (c' : Party → B32) (k : Option B32 → AdvProg S)
    (ls : LogState S) (lpks : Party → S.PK) (ctx : B64) (kk r0 c0 : B32)
    (hs : ls.hon.cer n = .sent1 lpks ctx kk r0 c0) :
    round2View S n ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 n c')), k⟩ :
      Stopped (World S + honestSpec S) (AdvOut S)), ls) = some c' := by
  unfold round2View
  simp only [hs, ite_true]

/-- **At a round 2 query with both strings found in the list**: the matrix seed is drawn and
written, and the rest runs from the answer of round 2. -/
theorem g5_round2_some (d : StrData S) (c' : Party → B32) (k : Option B32 → AdvProg S)
    (ls : LogState S) (r : B32) (T : WCache S) (lpks : Party → S.PK) (kk r0 c0 r1 r2 : B32)
    (hs : ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0)
    (he1 : extractR (logROf S ls.log) d.ctx (h + 1) (c' (h + 1)) = some r1)
    (he2 : extractR (logROf S ls.log) d.ctx (h + 2) (c' (h + 2)) = some r2) :
    (fun a : LogRes S => winIdx S i a) <$>
        rhoE S h (rhoPick S h) d
          (some ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
            Stopped (World S + honestSpec S) (AdvOut S)), ls)) r T =
      ($ᵗ B32 : ProbComp B32) >>= fun y =>
        g5Sent2 S h d.lpk d.lsk i d.n (k (some r)) (r2St S h d.n ls lpks d.ctx kk r c0 c')
          (T.cacheQuery
            (Sum.inr (.rho d.ctx fun j => if j = h then r else if j = h + 1 then r1 else r2))
            y) := by
  have hp : rhoPick S h d ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
      Stopped (World S + honestSpec S) (AdvOut S)), ls) r =
      some (Sum.inr (.rho d.ctx fun j => if j = h then r else if j = h + 1 then r1 else r2)) := by
    unfold rhoPick
    rw [round2View_sent1 S d.n c' k ls lpks d.ctx kk r0 c0 hs]
    simp only [he1, he2]
  simp only [rhoE, hp, map_bind]
  refine bind_congr fun y => ?_
  exact strE_round2 S h i d c' k ls r _ lpks kk r0 c0 hs

/-- **At a round 2 query with a string not found in the list**: nothing is written, and the
rest runs from the answer of round 2. -/
theorem g5_round2_none (d : StrData S) (c' : Party → B32) (k : Option B32 → AdvProg S)
    (ls : LogState S) (r : B32) (T : WCache S) (lpks : Party → S.PK) (kk r0 c0 : B32)
    (hs : ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0)
    (he : extractR (logROf S ls.log) d.ctx (h + 1) (c' (h + 1)) = none ∨
      extractR (logROf S ls.log) d.ctx (h + 2) (c' (h + 2)) = none) :
    (fun a : LogRes S => winIdx S i a) <$>
        rhoE S h (rhoPick S h) d
          (some ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
            Stopped (World S + honestSpec S) (AdvOut S)), ls)) r T =
      g5Sent2 S h d.lpk d.lsk i d.n (k (some r)) (r2St S h d.n ls lpks d.ctx kk r c0 c') T := by
  have hp : rhoPick S h d ((Sum.inr ⟨Sum.inr (Sum.inl (.round2 d.n c')), k⟩ :
      Stopped (World S + honestSpec S) (AdvOut S)), ls) r = none := by
    unfold rhoPick
    rw [round2View_sent1 S d.n c' k ls lpks d.ctx kk r0 c0 hs]
    dsimp only
    rcases he with he | he
    · rw [he]
    · rw [he]
      rcases extractR (logROf S ls.log) d.ctx (h + 1) (c' (h + 1)) with _ | r1 <;> rfl
  simp only [rhoE, hp]
  exact strE_round2 S h i d c' k ls r T lpks kk r0 c0 hs

end Sides

end Group101Proof
