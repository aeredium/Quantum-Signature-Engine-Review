import Group101Proof.Proof.CutStatements

/-!
# Tools for the cuts: a side cut at a query, and the runs that cannot be won

`Proof/Plan.md`, section 13. Each stage of the comparison is one use of
`prEvent_bind_le_of_proj`: the two sides are cut at the same query, the run equations give the
common image of what comes before, and what follows is compared at the cut.

* `logRest`, `logSide_cut`, `logRest_inr`, `logRest_eq`: the side of the last game, cut by any
  rule; what follows a stop at a query is the answer and the side again.
* `mainRest`, `mainSide_cut`, `mainRest_inr`: the same for the reduction's second stage.
* `isForgery_done`, `logEnd_win_names`: a win with the guessed number names the guessed
  ceremony, which then holds a key, and no bad event holds.
* `logRest_zero`, `logRest_ended_zero`, `logSide_zero`: from a cut at which the guessed
  ceremony is at a fault, or a bad event holds, or the run has ended before the ceremony
  holds a key, the side of the last game has probability zero.
* `isRound5`: the rule of the last cut.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The round 5 queries of the ceremony with the handle `n`. -/
def isRound5 (n : ℕ) : (World S + honestSpec S).Domain → Bool
  | .inr (.inl (.round5 m _ _)) => decide (m = n)
  | _ => false

theorem isRound5_self (n : ℕ) (t : Party → S.Rk) (sg : Party → S.Sig) :
    isRound5 S n (Sum.inr (Sum.inl (.round5 n t sg))) = true := by
  simp [isRound5]

/-- A party other than `h` is the next or the one after. -/
theorem party_ne_cases (h j : Party) (hj : j ≠ h) : j = h + 1 ∨ j = h + 2 := by
  revert h j
  decide

theorem party_succ_ne (h : Party) : h + 1 ≠ h ∧ h + 2 ≠ h := by
  revert h
  decide

/-- **A forgery names a ceremony that holds a key.** -/
theorem isForgery_done (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig)
    {b : Bool} (hb : b ∈ support (isForgery S st n msg ctx sig)) (htrue : b = true) :
    ∃ cctx key, st.cer n = .done cctx key := by
  unfold isForgery at hb
  split at hb
  · rename_i cctx key hc
    exact ⟨cctx, key, hc⟩
  · rw [support_pure, Set.mem_singleton_iff] at hb
    rw [hb] at htrue
    cases htrue

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

include lpk lsk in
/-- **A win with the guessed number, read at the end of the game**: the adversary named the
guessed ceremony, that ceremony holds a key, and no bad event held when the run ended. -/
theorem logEnd_win_names (n : ℕ) (out : AdvOut S) (ls : LogState S)
    (hG : GuessInv S i n ls) :
    ∀ a ∈ support (logEnd S h (out, ls)), winIdx S i a →
      out.1 = n ∧ (∃ cctx key, ls.hon.cer n = .done cctx key) ∧ ¬ LogBad S ls := by
  intro a ha hwin
  have htail : logTail S h lpk lsk
      ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls) =
      logEnd S h (out, ls) := pure_bind _ _
  have hname := logTail_guess S h lpk lsk i n
    ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls) hG a (htail ▸ ha)
    hwin.1.1 hwin.2
  have hl := logEnd_win_live S h (out, ls) a ha
  have hn : out.1 = n := hl.1.symm.trans hname
  refine ⟨hn, ?_, fun hb =>
    resWin_not_bad S hwin.1 (logBad_mono S (logEnd_le S h (out, ls) a ha) hb)⟩
  unfold logEnd at ha
  obtain ⟨w, hw, ha'⟩ := (mem_support_bind_iff _ _ _).mp ha
  rw [support_pure, Set.mem_singleton_iff] at ha'
  have hb : w.1 = true := by
    have := hwin.1.1
    rw [ha'] at this
    exact this
  have hd := isForgery_done S _ _ _ _ _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hw) hb
  rw [← hn]
  exact hd

/-- **What follows a cut on the side of the last game**: the run is taken up again and
ended, and the game is won with the guessed number. -/
def logRest (z : LogStop S × WCache S) : ProbComp Prop :=
  worldRun S (resume (logImpl S h lpk lsk) z.1) z.2 >>= fun y =>
    (fun w : LogRes S × WCache S => winIdx S i w.1) <$> worldRun S (logEnd S h y.1) y.2

/-- **The side of the last game, cut by any rule.** -/
theorem logSide_cut (stop : (World S + honestSpec S).Domain → LogState S → Bool)
    (oa : AdvProg S) (ls : LogState S) (c : WCache S) :
    logSide S h lpk lsk i oa ls c =
      worldRun S (runUntil (logImpl S h lpk lsk) stop oa ls) c >>= logRest S h lpk lsk i := by
  unfold logSide logRest
  rw [log_cut S h lpk lsk stop oa ls, worldRun_bind, bind_assoc]

/-- What follows a cut is the rest of the game from the stopped run. -/
theorem logRest_eq (z : LogStop S) (c : WCache S) :
    logRest S h lpk lsk i (z, c) =
      (fun w : LogRes S × WCache S => winIdx S i w.1) <$>
        worldRun S (logTail S h lpk lsk z) c := by
  unfold logRest logTail
  rw [worldRun_bind, map_bind]

/-- **What follows a stop at a query**: the query is answered, and the side goes on with
what the adversary does with the answer. -/
theorem logRest_inr (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (ls : LogState S) (c : WCache S) :
    logRest S h lpk lsk i
        (((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), ls), c) =
      worldRun S ((logImpl S h lpk lsk t).run ls) c >>= fun w =>
        logSide S h lpk lsk i (k w.1.1) w.1.2 w.2 := by
  unfold logRest logSide
  change worldRun S ((simulateQ (logImpl S h lpk lsk)
    ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
      k)).run ls) c >>= _ = _
  rw [simulateQ_run_query_bind, worldRun_bind, bind_assoc]

/-- **A cut at which the guessed ceremony is at a fault, or a bad event holds, is not
won.** -/
theorem logRest_zero (n : ℕ) (z : LogStop S) (c : WCache S) (hG : GuessInv S i n z.2)
    (hno : z.2.hon.cer n = .failed ∨ LogBad S z.2) :
    prEvent (logRest S h lpk lsk i (z, c)) = 0 := by
  rw [logRest_eq]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hwin => ?_
  have hw1 : w.1 ∈ support (logTail S h lpk lsk z) :=
    mem_support_of_mem_support_simulateQ_run _ _ c hw
  rcases hno with hf | hb
  · exact logTail_failed S h lpk lsk n z hf w.1 hw1
      ⟨hwin.1.1, logTail_guess S h lpk lsk i n z hG w.1 hw1 hwin.1.1 hwin.2⟩
  · exact logTail_bad S h lpk lsk z hb w.1 hw1 hwin.1

/-- **A run that ended while the guessed ceremony held no key is not won.** -/
theorem logRest_ended_zero (n : ℕ) (out : AdvOut S) (ls : LogState S) (c : WCache S)
    (hG : GuessInv S i n ls) (hnd : ∀ cctx key, ls.hon.cer n ≠ .done cctx key) :
    prEvent (logRest S h lpk lsk i
      (((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls), c)) = 0 := by
  rw [logRest_eq]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hwin => ?_
  have hw1 : w.1 ∈ support (logTail S h lpk lsk
      ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls)) :=
    mem_support_of_mem_support_simulateQ_run _ _ c hw
  have htail : logTail S h lpk lsk
      ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls) =
      logEnd S h (out, ls) := pure_bind _ _
  obtain ⟨-, ⟨cctx, key, hd⟩, -⟩ :=
    logEnd_win_names S h lpk lsk i n out ls hG w.1 (htail ▸ hw1) hwin
  exact hnd cctx key hd

/-- **A state in which the guessed ceremony is at a fault, or a bad event holds, is not
won from.** -/
theorem logSide_zero (n : ℕ) (oa : AdvProg S) (ls : LogState S) (c : WCache S)
    (hG : GuessInv S i n ls) (hno : ls.hon.cer n = .failed ∨ LogBad S ls) :
    prEvent (logSide S h lpk lsk i oa ls c) = 0 := by
  rw [logSide_cut S h lpk lsk i (fun _ _ => false) oa ls c]
  refine le_antisymm ?_ zero_le
  refine le_of_le_of_eq (prEvent_bind_mono_of_support _ _ (fun _ => pure False) fun z hz => ?_) ?_
  · have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun _ _ => false) oa ls) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hz
    have hGz := log_runUntil_guessInv S h lpk lsk i n (fun _ _ => false) oa ls hG z.1 hz1
    have hle := log_runUntil_le S h lpk lsk (fun _ _ => false) oa ls z.1 hz1
    have hnoz : z.1.2.hon.cer n = .failed ∨ LogBad S z.1.2 := by
      rcases hno with hf | hb
      · left
        rw [runUntil_never] at hz1
        rw [support_map] at hz1
        obtain ⟨y, hy, hyz⟩ := hz1
        rw [← hyz]
        exact log_run_failed S h lpk lsk n oa ls hf y hy
      · exact Or.inr (logBad_mono S hle hb)
    obtain ⟨z1, c'⟩ := z
    rw [logRest_zero S h lpk lsk i n z1 c' hGz hnoz]
    exact zero_le
  · rw [bind_pure_comp]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hf => hf

/-- **What follows a cut on the side of the ideal game, in the second stage.** -/
def mainRest (key : SigningKey S) (rho : B32) (th : Option S.Rk)
    (u : ((Stopped (World S + honestSpec S) (AdvOut S) × RedState S) × RedTable S) ×
      (SignState S × S.roSpec.QueryCache)) : ProbComp Prop :=
  mainRun S h key _ ((resume (red2 S h lpk lsk i rho th) u.1.1).run u.1.2) u.2 >>=
    idealEnd S key

/-- **The side of the ideal game in the second stage, cut by any rule.** -/
theorem mainSide_cut (key : SigningKey S) (rho : B32) (th : Option S.Rk)
    (stop : (World S + honestSpec S).Domain → RedState S → Bool) (oa : AdvProg S)
    (s : RedState S) (T : RedTable S) (x : SignState S × S.roSpec.QueryCache) :
    mainSide S h lpk lsk i key rho th oa s T x =
      mainRun S h key _ ((runUntil (red2 S h lpk lsk i rho th) stop oa s).run T) x >>=
        mainRest S h lpk lsk i key rho th := by
  unfold mainSide mainRest
  rw [← runUntil_resume (red2 S h lpk lsk i rho th) stop oa s, StateT.run_bind,
    (runOK_main S h key).bind_run, bind_assoc]

/-- **What follows a stop at a query, in the second stage.** -/
theorem mainRest_inr (key : SigningKey S) (rho : B32) (th : Option S.Rk)
    (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : RedState S) (T : RedTable S)
    (x : SignState S × S.roSpec.QueryCache) :
    mainRest S h lpk lsk i key rho th
        ((((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s), T), x) =
      mainRun S h key _ (((red2 S h lpk lsk i rho th t).run s).run T) x >>= fun u =>
        mainSide S h lpk lsk i key rho th (k u.1.1.1) u.1.1.2 u.1.2 u.2 := by
  unfold mainRest mainSide
  change mainRun S h key _ (((simulateQ (red2 S h lpk lsk i rho th)
    ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
      k)).run s).run T) x >>= _ = _
  rw [simulateQ_run_query_bind, StateT.run_bind, (runOK_main S h key).bind_run, bind_assoc]

end Sides

end Group101Proof
