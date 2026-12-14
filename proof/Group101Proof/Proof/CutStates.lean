import Group101Proof.Proof.StepAgainst

/-!
# Where the guessed ceremony stands at a cut, and a guessed number that no ceremony has

`Proof/Plan.md`, sections 10.2 and 11. Two of the claims that section 10 left as readings.

* At each cut of the last game the guessed ceremony is in the state the reduction expects, or
  at a fault. `runUntil_inv` is the general statement (an invariant kept by every step that
  is not a stop holds where the run stops), `log_runUntil_cer_stay` its use for one ceremony,
  and `cut_round2_state`, `cut_round3_state`, `cut_round4_state` the three cuts.
* The start query of the guessed number opens no ceremony, or never comes. Then no ceremony
  is given that number, and the rest of the game is never won with it:
  `missed_start_no_win`. On the way: `runUntil_stopped` (a run stops only where the rule says
  so), `logImpl_step_starts` (the count after a step), `logTail_ended_no_win`,
  `start_refused_guessInv`, `logTail_missed`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}

/-- **An invariant kept by every step that is not a stop holds where the run stops.** -/
theorem runUntil_inv (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (stop : ι → σ → Bool) (I : σ → Prop)
    (hstep : ∀ t s, I s → ¬ stop t s = true → ∀ w ∈ support ((impl t).run s), I w.2)
    (oa : OracleComp spec α) (s : σ) (hs : I s) :
    ∀ z ∈ support (runUntil impl stop oa s), I z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind t k ih =>
    intro z hz
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hs
    · rw [ite_eq_right hst] at hz
      obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih w.1 w.2 (hstep t s hs hst w hw) z hz

/-- **A run stops only where the rule says so.** -/
theorem runUntil_stopped (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (stop : ι → σ → Bool) (oa : OracleComp spec α) (s : σ) :
    ∀ z ∈ support (runUntil impl stop oa s),
      ∀ (t : ι) (k : spec.Range t → OracleComp spec α), z.1 = Sum.inr ⟨t, k⟩ →
        stop t z.2 = true := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz t k he
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at he
    cases he
  | query_bind t k ih =>
    intro z hz t' k' he
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at he ⊢
      cases he
      exact hst
    · rw [ite_eq_right hst] at hz
      obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih w.1 w.2 z hz t' k' he

end Generic

variable (S : Scheme)

/-! ## The guessed ceremony at a cut -/

/-- **A ceremony that every query but the stop puts at a fault is, at the stop, where it was
or at a fault.** `cs₀` is a state of the ceremony `n` from which the honest party refuses
every query of that ceremony at which the run does not stop. -/
theorem log_runUntil_cer_stay (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (cs₀ : CerState S) (sc : (World S + honestSpec S).Domain → Bool)
    (hfail : ∀ q : CerQuery S, q.handle = n → ¬ sc (.inr (.inl q)) = true →
      cerStep S h lpk lsk q cs₀ = pure (q.refuse, .failed))
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : s.hon.cer n = cs₀ ∨ s.hon.cer n = .failed) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa s),
      z.2.hon.cer n = cs₀ ∨ z.2.hon.cer n = .failed := by
  refine runUntil_inv (logImpl S h lpk lsk) (fun t _ => sc t)
    (fun s : LogState S => s.hon.cer n = cs₀ ∨ s.hon.cer n = .failed)
    (fun t s hI hst w hw => ?_) oa s hs
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  change (logAfter S h t s y.1.2 y.2).hon.cer n = cs₀ ∨ (logAfter S h t s y.1.2 y.2).hon.cer n = _
  rw [logAfter_hon]
  have hy1 : y.1 ∈ support ((realImpl S h lpk lsk t).run s.hon) :=
    mem_support_of_mem_support_simulateQ_run _ _ s.log hy
  rcases t with w' | q | ⟨n', q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run s.hon =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, s.hon) := rfl
    rw [e] at hy1
    obtain ⟨u, -, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    rw [support_pure, Set.mem_singleton_iff] at hy1
    rw [hy1]
    exact hI
  · rw [realImpl_apply_cer] at hy1
    obtain ⟨ac, hac, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    erw [support_pure, Set.mem_singleton_iff] at hy1
    rw [hy1]
    change Function.update s.hon.cer q.handle ac.2 n = cs₀ ∨
      Function.update s.hon.cer q.handle ac.2 n = .failed
    by_cases hq : q.handle = n
    · subst hq
      rw [Function.update_self]
      rcases hI with h0 | hf
      · rw [h0, hfail q rfl hst, support_pure, Set.mem_singleton_iff] at hac
        rw [hac]
        exact Or.inr rfl
      · rw [hf, cerStep_failed, support_pure, Set.mem_singleton_iff] at hac
        rw [hac]
        exact Or.inr rfl
    · have hn : n ≠ q.handle := fun e => hq e.symm
      rw [Function.update_of_ne hn]
      exact hI
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n', q)))).run s.hon =
        signStep S h n' q s.hon := rfl
    rw [e] at hy1
    rw [signStep_cer S h n' q s.hon hy1]
    exact hI

/-- **At the round 2 cut** (the first round 2 or round 3 query of the guessed ceremony after
its start query) the ceremony has round 1 sent, with what it held, or is at a fault. -/
theorem cut_round2_state (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (lpks : Party → S.PK) (ctx : B64) (k r c : B32) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : s.hon.cer n = .sent1 lpks ctx k r c) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => stop23 S n t) oa s),
      z.2.hon.cer n = .sent1 lpks ctx k r c ∨ z.2.hon.cer n = .failed := by
  refine log_runUntil_cer_stay S h lpk lsk n _ (stop23 S n) (fun q hq hsc => ?_) oa s (Or.inl hs)
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round2 =>
    have hm : m = n := hq
    subst hm
    exact absurd (by simp [stop23, isRound2]) hsc
  case round3 =>
    have hm : m = n := hq
    subst hm
    exact absurd (by simp [stop23, isRound3]) hsc
  all_goals rfl

/-- **At the round 3 cut** the ceremony has round 2 answered, with what it held, or is at a
fault. -/
theorem cut_round3_state (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (lpks : Party → S.PK) (ctx : B64) (k r : B32) (c : Party → B32) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : s.hon.cer n = .sent2 lpks ctx k r c) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t) oa s),
      z.2.hon.cer n = .sent2 lpks ctx k r c ∨ z.2.hon.cer n = .failed := by
  refine log_runUntil_cer_stay S h lpk lsk n _ (isRound3 S n) (fun q hq hsc => ?_) oa s
    (Or.inl hs)
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round3 =>
    have hm : m = n := hq
    subst hm
    exact absurd (isRound3_self S m r'') hsc
  all_goals rfl

/-- **At the round 4 cut** the ceremony has round 3 answered, with what it held, or is at a
fault. -/
theorem cut_round4_state (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32) (o : Round3Out S) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : s.hon.cer n = .sent3 lpks ctx c r o) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound4 S n t) oa s),
      z.2.hon.cer n = .sent3 lpks ctx c r o ∨ z.2.hon.cer n = .failed := by
  refine log_runUntil_cer_stay S h lpk lsk n _ (isRound4 S n) (fun q hq hsc => ?_) oa s
    (Or.inl hs)
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round4 =>
    have hm : m = n := hq
    subst hm
    exact absurd (isRound4_self S m d) hsc
  all_goals rfl

/-! ## A guessed number that no ceremony has -/

/-- **The count of the start queries after a step**: one more after a start query, whatever
its ceremony, and the same after every other query. -/
theorem logImpl_step_starts (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s),
      w.2.sr.starts = s.sr.starts + if isCeremonyStart S t = true then 1 else 0 := by
  intro w hw
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  rcases t with w' | q | sq
  · rfl
  · exact startAdd_starts S s.sr q _
  · rfl

/-- **A run that ended before the start query of number `i`** is not won with that number:
the ceremony a forgery names has a number below the count, and the count is at most `i`. -/
theorem logTail_ended_no_win (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (out : AdvOut S)
    (s : LogState S) (hR : RecInv S s) (hs : s.sr.starts ≤ i) :
    ∀ a ∈ support (logTail S h lpk lsk
        ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), s)),
      ¬ (a.1 = true ∧ resIdx S a = i) := by
  intro a ha
  have ha' : a ∈ support (logEnd S h (out, s)) := by
    unfold logTail at ha
    change a ∈ support ((pure (out, s) : OracleComp (World S) _) >>= logEnd S h) at ha
    rwa [pure_bind] at ha
  have hl := logEnd_win_live S h (out, s) a ha'
  unfold logEnd at ha'
  obtain ⟨w, -, ha'⟩ := (mem_support_bind_iff _ _ _).mp ha'
  rw [support_pure, Set.mem_singleton_iff] at ha'
  rintro ⟨htrue, hidx⟩
  obtain ⟨j, hj, hlt⟩ := hR _ (hl.2.2 htrue)
  rw [ha'] at hidx
  change (s.sr.idx out.1).getD 0 = i at hidx
  rw [hj] at hidx
  have hji : j = i := hidx
  omega

/-- **A start query of the guessed number that opens no ceremony** leaves no ceremony with
that number: afterwards the number belongs to every handle alone, that is, to none. -/
theorem start_refused_guessInv (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s : LogState S) (hR : RecInv S s)
    (hun : cerUnopened S (s.hon.cer n) = false) (m' : ℕ) :
    ∀ w ∈ support ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s),
      GuessInv S s.sr.starts m' w.2 := by
  intro w hw
  have hRw := (logImpl_step_guess S h lpk lsk _ s w hw).1 hR
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  have hy1 : y.1 ∈ support ((realImpl S h lpk lsk
      (Sum.inr (Sum.inl (.start n cid group lpks)))).run s.hon) :=
    mem_support_of_mem_support_simulateQ_run _ _ s.log hy
  rw [realImpl_apply_cer] at hy1
  obtain ⟨ac, hac, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
  erw [support_pure, Set.mem_singleton_iff] at hy1
  have hsr : w.2.sr = ⟨s.sr.idx, s.sr.starts + 1⟩ := by
    rw [hw]
    change startAdd S s.sr (.start n cid group lpks) (s.hon.cer n) = _
    unfold startAdd
    rw [hun]
    rfl
  have hcer : w.2.hon.cer = Function.update s.hon.cer n ac.2 := by
    rw [hw]
    change (logAfter S h _ s y.1.2 y.2).hon.cer = _
    rw [logAfter_hon, hy1]
    rfl
  refine ⟨by rw [hsr]; exact Nat.lt_succ_self _, hRw, fun m hm hidx => ?_⟩
  exfalso
  rw [hsr] at hidx
  have hlive : cerLive S (s.hon.cer m) = true := by
    rw [hcer] at hm
    by_cases hmn : m = n
    · subst hmn
      rw [Function.update_self] at hm
      rcases cerStep_live S h lpk lsk _ _ ac hac hm with hold | ⟨-, hun'⟩
      · exact hold
      · have hun'' : cerUnopened S (s.hon.cer m) = true := hun'
        rw [hun] at hun''
        cases hun''
    · rwa [Function.update_of_ne hmn] at hm
  obtain ⟨j, hj, hlt⟩ := hR m hlive
  have hidx' : s.sr.idx m = some s.sr.starts := hidx
  rw [hj] at hidx'
  have hji : j = s.sr.starts := Option.some.inj hidx'
  omega

/-- **A number that belongs to two handles alone belongs to no ceremony**, and the rest of
the game is not won with it. -/
theorem logTail_missed (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (z : LogStop S)
    (h0 : GuessInv S i 0 z.2) (h1 : GuessInv S i 1 z.2) :
    ∀ a ∈ support (logTail S h lpk lsk z), ¬ (a.1 = true ∧ resIdx S a = i) := by
  rintro a ha ⟨ht, hi⟩
  have e0 := logTail_guess S h lpk lsk i 0 z h0 a ha ht hi
  have e1 := logTail_guess S h lpk lsk i 1 z h1 a ha ht hi
  omega

/-- **The start query of the guessed number opens no ceremony, or never comes.** The game
with the list is run from a state in which every ceremony has its number and the count is at
most `i`, until the start query of number `i`. If the run does not stop at a start query of
a ceremony that is not started (it ended, or the query names a ceremony that is started or at
a fault), the rest of the game never ends with a forgery whose ceremony has the number `i`. -/
theorem missed_start_no_win (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (oa : AdvProg S)
    (s : LogState S) (hR : RecInv S s) (hs : s.sr.starts ≤ i) :
    ∀ z0 ∈ support (runUntil (logImpl S h lpk lsk) (stopStart S i) oa s),
      startView S z0 = none →
        ∀ a ∈ support (logTail S h lpk lsk z0), ¬ (a.1 = true ∧ resIdx S a = i) := by
  intro z0 hz0 hv a ha
  have hR0 := log_runUntil_recInv S h lpk lsk (stopStart S i) oa s hR z0 hz0
  have hle : z0.2.sr.starts ≤ i := by
    refine runUntil_inv (logImpl S h lpk lsk) (stopStart S i)
      (fun s : LogState S => s.sr.starts ≤ i) (fun t s hI hst w hw => ?_) oa s hs z0 hz0
    rw [logImpl_step_starts S h lpk lsk t s w hw]
    split_ifs with hstart
    · rcases t with w' | q | sq
      · cases hstart
      · rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
        case start =>
          have hne : ¬ s.sr.starts = i := fun e => hst (by simp [stopStart, e])
          omega
        all_goals cases hstart
      · cases hstart
    · exact hI
  have hstop := runUntil_stopped (logImpl S h lpk lsk) (stopStart S i) oa s z0 hz0
  obtain ⟨st, s0⟩ := z0
  rcases st with out | ⟨t, k⟩
  · exact logTail_ended_no_win S h lpk lsk i out s0 hR0 hle a ha
  · have hst := hstop t k rfl
    rcases t with w' | q | sq
    · cases hst
    · rcases q with ⟨n, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
      case start =>
        have hsi : s0.sr.starts = i := by simpa [stopStart] using hst
        have hun : cerUnopened S (s0.hon.cer n) = false := by
          rcases hu : cerUnopened S (s0.hon.cer n) with _ | _
          · rfl
          · simp [startView, hu] at hv
        rw [logTail_cut S h lpk lsk (fun _ _ => false)] at ha
        obtain ⟨w, hw, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        obtain ⟨z', hz', ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        have hG : ∀ m', GuessInv S i m' z'.2 := fun m' =>
          log_runUntil_guessInv S h lpk lsk i m' _ _ w.2
            (hsi ▸ start_refused_guessInv S h lpk lsk n cid group lpks' s0 hR0 hun m' w hw)
            z' hz'
        exact logTail_missed S h lpk lsk i z' (hG 0) (hG 1) a ha
      all_goals cases hst
    · cases hst

end Group101Proof
