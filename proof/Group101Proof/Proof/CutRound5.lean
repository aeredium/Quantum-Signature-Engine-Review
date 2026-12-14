import Group101Proof.Proof.CutTools

/-!
# The round 5 cut

`Proof/Plan.md`, section 13. From the answer of round 4 of the guessed ceremony both sides
run until its round 5 query (the two run equations), answer it, and go on to the end
(`tail_le`). The answer is the honest party's round 5 on the one table on both sides: the
last game reads the matrix seed, the partial public key and the transcript the ceremony
holds, the reduction the matrix seed of the ideal game and its phase (`log_round5_step`,
`red_round5_step`). Where round 5 passes, the vectors given are the extracted ones unless a
bad event holds (`logImpl_round5_sent4`, `extractT_of_opened`), so the key the ceremony then
holds is the key of the ideal game.

`cut5` is `Cut5Stmt`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- Where a ceremony stands after round 5, from what round 5 returned. -/
def after5 (tr : Transcript) (o : Round3Out S) : Option S.PK → CerState S
  | some pk => .done tr.ctx ⟨o.rho, S.trOf pk, pk, o.piece⟩
  | none => .failed

/-- The phase of the guessed ceremony after round 5, from what round 5 returned. -/
def phase5 : Option S.PK → Phase S
  | some _ => .done
  | none => .failed

theorem phaseOf_after5 (tr : Transcript) (o : Round3Out S) (r : Option S.PK) :
    phaseOf S (after5 S tr o r) = phase5 S r := by
  cases r <;> rfl

/-- A key that round 5 returns is the key of the seed and the summed vectors. -/
theorem round5_some_eq (lpk : Party → S.PK) (tr : Transcript) (rho : B32) (t : Party → S.Rk)
    (s : Party → S.Sig) :
    ∀ r ∈ support (round5 S lpk tr rho t s), ∀ pk, r = some pk →
      pk = S.publicKey rho (t 0 + t 1 + t 2) := by
  intro r hr pk hpk
  unfold round5 at hr
  obtain ⟨ok, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  split_ifs at hr
  · rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr] at hpk
    exact (Option.some.inj hpk).symm
  · rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr] at hpk
    cases hpk

section Step

variable (h : Party) (lpk : S.PK) (lsk : S.LSK)

/-- **The honest party's answer to a round 5 query of a ceremony in which round 4 was
answered**: round 5 with what the ceremony holds, then the answer and the state. -/
theorem realImpl_round5_sent4 (n : ℕ) (t : Party → S.Rk) (sg : Party → S.Sig)
    (st : HonestState S) (lpks : Party → S.PK) (tr : Transcript) (o : Round3Out S)
    (sOwn : S.Sig) (hs : st.cer n = .sent4 lpks tr o sOwn) :
    (realImpl S h lpk lsk (Sum.inr (Sum.inl (.round5 n t sg)))).run st =
      round5 S lpks tr o.rho (Function.update t h o.t) (Function.update sg h sOwn) >>= fun r =>
        pure (r, (⟨Function.update st.cer n (after5 S tr o r), st.sign⟩ : HonestState S)) := by
  rw [realImpl_apply_cer]
  simp only [CerQuery.handle]
  rw [hs]
  simp only [cerStep]
  refine (bind_assoc _ _ _).trans (bind_congr fun r => ?_)
  cases r <;> exact pure_bind _ _

/-- **The round 5 step of the game with the list, mapped onto the middle state.** -/
theorem log_round5_step (n i : ℕ) (t : Party → S.Rk) (sg : Party → S.Sig) (ls : LogState S)
    (c : WCache S) (lpks : Party → S.PK) (tr : Transcript) (o : Round3Out S) (sOwn : S.Sig)
    (hs : ls.hon.cer n = .sent4 lpks tr o sOwn) :
    (fun w : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg))) ×
          LogState S) × WCache S => (w.1.1, logMid S n i (w.1.2, w.2))) <$>
        worldRun S ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.round5 n t sg)))).run ls) c =
      (fun w : Option S.PK × WCache S =>
          ((w.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg)))),
            ((⟨eraseN S n ls.hon, i + 1, some n, phase5 S w.1⟩ : RedState S),
              (ls.hon.sign n, w.2)))) <$>
        worldRun S (round5 S lpks tr o.rho (Function.update t h o.t)
          (Function.update sg h sOwn)) c := by
  have h1 := map_of_eq_map
    (logImpl_step_hon S h lpk lsk (Sum.inr (Sum.inl (.round5 n t sg))) ls c)
    (fun u : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg))) ×
        HonestState S) × WCache S => (u.1.1, honMid S n i (u.1.2, u.2)))
  refine h1.trans ?_
  rw [realImpl_round5_sent4 S h lpk lsk n t sg ls.hon lpks tr o sOwn hs]
  refine (worldRun_bind_pure_map S _ _ _ c).trans ?_
  refine congrArg (fun f => f <$> worldRun S (round5 S lpks tr o.rho (Function.update t h o.t)
    (Function.update sg h sOwn)) c) (funext fun w => ?_)
  refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
    ((w.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg)))), r)) ?_
  unfold honMid eraseN
  simp only [Function.update_self, Function.update_idem, phaseOf_after5]

/-- **What the round 5 step of the game with the list leaves**: the ceremony is at a fault,
or it holds the key of the seed and the summed vectors, and the vector of each party other
than the honest one stands in the list with the commitment of the transcript. -/
theorem logImpl_round5_sent4 (n : ℕ) (t : Party → S.Rk) (sg : Party → S.Sig)
    (s : LogState S) (lpks : Party → S.PK) (tr : Transcript) (o : Round3Out S) (sOwn : S.Sig)
    (hs : s.hon.cer n = .sent4 lpks tr o sOwn) :
    ∀ w ∈ support ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.round5 n t sg)))).run s),
      w.2.hon.cer n = .failed ∨
        (w.2.hon.cer n = .done tr.ctx ⟨o.rho,
            S.trOf (S.publicKey o.rho (Function.update t h o.t 0 + Function.update t h o.t 1 +
              Function.update t h o.t 2)),
            S.publicKey o.rho (Function.update t h o.t 0 + Function.update t h o.t 1 +
              Function.update t h o.t 2), o.piece⟩ ∧
          ∀ j, j ≠ h → (⟨.commitT tr.ctx j (Function.update t h o.t j), tr.d j⟩ :
            (q : HashQuery S) × (cerSpec S).Range q) ∈ w.2.log) := by
  intro w hw
  rw [logImpl_apply, realImpl_round5_sent4 S h lpk lsk n t sg s.hon lpks tr o sOwn hs] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  erw [logW_run_bind] at hy
  obtain ⟨y5, hy5, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  change y ∈ support (pure (_, y5.2) : OracleComp (World S) _) at hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  have hmem := logW_round5_mem S h lpks tr o.rho (Function.update t h o.t)
    (Function.update sg h sOwn) s.log y5 hy5
  have hy51 : y5.1 ∈ support (round5 S lpks tr o.rho (Function.update t h o.t)
      (Function.update sg h sOwn)) := mem_support_of_mem_support_simulateQ_run _ _ s.log hy5
  have hcer : w.2.hon.cer n = after5 S tr o y5.1 := by
    rw [hw, hy]
    change (logAfter S h _ s _ _).hon.cer n = _
    rw [logAfter_hon]
    exact Function.update_self _ _ _
  have hlog : w.2.log = y5.2 := by
    rw [hw, hy]
    exact logAfter_log S h _ s _ _
  rcases hr : y5.1 with _ | pk
  · left
    rw [hcer, hr]
    rfl
  · right
    have hpk := round5_some_eq S lpks tr o.rho _ _ y5.1 hy51 pk hr
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcer, hr, hpk]
      rfl
    · rw [hlog]
      exact hmem.2 (by rw [hr]; rfl) j hj

/-- **The round 5 answer of the reduction's second stage, mapped onto the middle state.** -/
theorem red_round5_step (key : SigningKey S) (i : ℕ) (rho : B32) (th : Option S.Rk) (n : ℕ)
    (t : Party → S.Rk) (sg : Party → S.Sig) (s : RedState S) (T : RedTable S)
    (x : SignState S × S.roSpec.QueryCache) (lpks : Party → S.PK) (tr : Transcript)
    (tOwn : S.Rk) (sOwn : S.Sig) (hch : s.chosen = some n)
    (hph : s.ph = .sent4 lpks tr tOwn sOwn) :
    (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg))) ×
          RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
        (u.1.1.1, redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (u.1.1.2, u.1.2, u.2))) <$>
        mainRun S h key _ (((red2 S h lpk lsk i rho th
          (Sum.inr (Sum.inl (.round5 n t sg)))).run s).run T) x =
      (fun w : Option S.PK × WCache S =>
          ((w.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 n t sg)))),
            (capStarts S i ({ s with ph := phase5 S w.1 } : RedState S), (x.1, w.2)))) <$>
        worldRun S (round5 S lpks tr rho (Function.update t h tOwn)
          (Function.update sg h sOwn)) (joinTab S x.2 T) := by
  have hsp : s.special n = true := by
    unfold RedState.special
    rw [hch]
    exact decide_eq_true rfl
  have hB := redCer_round5_tracks S (lf := fun _ y => liftM y) h lpk lsk i rho th
    (runOK_main S h key) n t sg s hsp lpks tr tOwn sOwn hph T x
  refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
  refine (Functor.map_map _ _ _).trans ?_
  refine congrArg (fun f => f <$> worldRun S (round5 S lpks tr rho (Function.update t h tOwn)
    (Function.update sg h sOwn)) (joinTab S x.2 T)) (funext fun w => ?_)
  obtain ⟨r, c⟩ := w
  cases r <;> rfl

end Step

section Cut

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ)

/-- In the phase after round 4 the round 5 queries are the cut. -/
theorem midLive_sent4 (lpks : Party → S.PK) (tr : Transcript) (tOwn : S.Rk) (sOwn : S.Sig)
    (t : (World S + honestSpec S).Domain)
    (hl : midLive S n t (.sent4 lpks tr tOwn sOwn) = true) : isRound5 S n t = true := by
  rcases t with w | q | sq
  · cases hl
  · cases q <;> exact hl
  · cases hl

/-- A ceremony in which round 4 was answered refuses every query but round 5. -/
theorem cerStep_sent4_fail (lpks : Party → S.PK) (tr : Transcript) (o : Round3Out S)
    (sOwn : S.Sig) (q : CerQuery S) (hq : q.handle = n)
    (hsc : ¬ isRound5 S n (.inr (.inl q)) = true) :
    cerStep S h lpk lsk q (.sent4 lpks tr o sOwn) = pure (q.refuse, .failed) := by
  rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, sg⟩
  case round5 =>
    have hm : m = n := hq
    subst hm
    exact absurd (isRound5_self S m t sg) hsc
  all_goals rfl

/-- **The round 5 cut.** -/
theorem cut5 : Cut5Stmt S h lpk lsk i n := by
  intro rho th key oa ls c s T x lpks tr o sOwn tx l₄ heq hcer hrho hkey htx hvals hsub hG
  have hJ : MidInv S n i false (.sent4 lpks tr o.t sOwn) (logMid S n i (ls, c)) := by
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
  have hkey0 : ∀ ctx k, ls.hon.cer n = .done ctx k → k = key := by
    intro ctx k hk
    rw [hcer] at hk
    cases hk
  have hL := log_runUntil_mid S h lpk lsk n i key false (.sent4 lpks tr o.t sOwn)
    (fun t _ => isRound5 S n t) (fun t _ hl => midLive_sent4 S n lpks tr o.t sOwn t hl)
    oa ls c hJ hkey0
  have hR := red_runUntil_mid S (runOK_main S h key) (fwd := fun q =>
      (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _)) (h := h)
    (lpk := lpk) (lsk := lsk) (i := i) (rho := rho) (th := th) (n := n) (key := key) false
    (.sent4 lpks tr o.t sOwn) (fun h0 => absurd h0 Bool.false_ne_true)
    (fun t _ => isRound5 S n t) (fun t _ hl => midLive_sent4 S n lpks tr o.t sOwn t hl)
    oa s T x (heq ▸ hJ)
  rw [logSide_cut S h lpk lsk i (fun t _ => isRound5 S n t),
    mainSide_cut S h lpk lsk i key rho th (fun t _ => isRound5 S n t)]
  refine prEvent_bind_le_of_proj _ _
    (fun z : (LogStop S) × WCache S => (z.1.1, logMid S n i (z.1.2, z.2)))
    (fun u : ((Stopped (World S + honestSpec S) (AdvOut S) × RedState S) × RedTable S) ×
        (SignState S × S.roSpec.QueryCache) =>
      (u.1.1.1, redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
        (u.1.1.2, u.1.2, u.2)))
    (hL.trans ((congrArg (runUntil (midImpl S h lpk lsk n key)
      (fun t (m : MidState S) => isRound5 S n t) oa) heq).trans hR.symm))
    (fun z => GuessInv S i n z.1.2 ∧
      (z.1.2.hon.cer n = .sent4 lpks tr o sOwn ∨ z.1.2.hon.cer n = .failed) ∧
      LogLe S ls z.1.2 ∧
      ∀ (t : (World S + honestSpec S).Domain)
        (k : (World S + honestSpec S).Range t → AdvProg S),
        z.1.1 = Sum.inr ⟨t, k⟩ → isRound5 S n t = true)
    (fun _ => True) (fun z hz => ?_) (fun _ _ => trivial) _ _ (fun a b ha _ hab => ?_)
  · have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound5 S n t)
        oa ls) := mem_support_of_mem_support_simulateQ_run _ _ c hz
    exact ⟨log_runUntil_guessInv S h lpk lsk i n _ oa ls hG z.1 hz1,
      log_runUntil_cer_stay S h lpk lsk n _ (isRound5 S n)
        (fun q hq hsc => cerStep_sent4_fail S h lpk lsk n lpks tr o sOwn q hq hsc) oa ls
        (Or.inl hcer) z.1 hz1,
      log_runUntil_le S h lpk lsk _ oa ls z.1 hz1,
      fun t k he => runUntil_stopped (logImpl S h lpk lsk) (fun t _ => isRound5 S n t) oa ls
        z.1 hz1 t k he⟩
  · obtain ⟨⟨st, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨st', s'⟩, T'⟩, x'⟩ := b
    obtain ⟨hG', hcer', hle', hstop'⟩ := ha
    have hst : st = st' := congrArg Prod.fst hab
    have hmid : logMid S n i (ls', c') =
        redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (s', T', x') := congrArg Prod.snd hab
    subst hst
    rcases st with out | ⟨t, k⟩
    · -- the run ended before round 5: the ceremony holds no key
      refine le_of_eq_of_le (logRest_ended_zero S h lpk lsk i n out ls' c' hG' ?_) zero_le
      intro cctx key' hd
      rcases hcer' with e | e <;>
      · rw [e] at hd
        cases hd
    · have ht := hstop' t k rfl
      rcases hcer' with hc4 | hcf
      swap
      · exact le_of_eq_of_le (logRest_zero S h lpk lsk i n _ c' hG' (Or.inl hcf)) zero_le
      rcases t with w | q | sq
      · cases ht
      swap
      · cases ht
      rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, dq⟩ | ⟨m, tt, sg⟩
      case start => cases ht
      case round2 => cases ht
      case round3 => cases ht
      case round4 => cases ht
      have hm : m = n := of_decide_eq_true ht
      subst hm
      -- the facts the image gives
      have hcap : capStarts S i s' =
          (⟨eraseN S m ls'.hon, i + 1, some m, .sent4 lpks tr o.t sOwn⟩ : RedState S) := by
        have e := (congrArg (fun mm : MidState S => mm.1) hmid).symm
        change capStarts S i s' = ⟨eraseN S m ls'.hon, i + 1, some m,
          phaseOf S (ls'.hon.cer m)⟩ at e
        rw [hc4] at e
        exact e
      have hch : s'.chosen = some m := congrArg RedState.chosen hcap
      have hph : s'.ph = .sent4 lpks tr o.t sOwn := congrArg RedState.ph hcap
      have hx1 : x'.1 = ls'.hon.sign m :=
        (congrArg (fun mm : MidState S => mm.2.1) hmid).symm
      have hc' : c' = joinTab S x'.2 T' := congrArg (fun mm : MidState S => mm.2.2) hmid
      rw [logRest_inr, mainRest_inr]
      refine prEvent_bind_le_of_proj _ _
        (fun w : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 m tt sg))) ×
            LogState S) × WCache S => (w.1.1, logMid S m i (w.1.2, w.2)))
        (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 m tt sg))) ×
            RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
          (u.1.1.1, redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1)
            (fun x => x.2) i (u.1.1.2, u.1.2, u.2)))
        ?_
        (fun w => GuessInv S i m w.1.2 ∧ LogLe S ls' w.1.2 ∧
          (w.1.2.hon.cer m = .failed ∨
            (w.1.2.hon.cer m = .done tr.ctx ⟨o.rho,
                S.trOf (S.publicKey o.rho (Function.update tt h o.t 0 +
                  Function.update tt h o.t 1 + Function.update tt h o.t 2)),
                S.publicKey o.rho (Function.update tt h o.t 0 +
                  Function.update tt h o.t 1 + Function.update tt h o.t 2), o.piece⟩ ∧
              ∀ j, j ≠ h → (⟨.commitT tr.ctx j (Function.update tt h o.t j), tr.d j⟩ :
                (q : HashQuery S) × (cerSpec S).Range q) ∈ w.1.2.log)))
        (fun _ => True) (fun w hw => ?_) (fun _ _ => trivial) _ _ (fun a b ha _ hab => ?_)
      · -- the two answers have the same image
        refine (log_round5_step S h lpk lsk m i tt sg ls' c' lpks tr o sOwn hc4).trans ?_
        refine Eq.trans ?_ (red_round5_step S h lpk lsk key i rho th m tt sg s' T' x' lpks tr
          o.t sOwn hch hph).symm
        rw [hrho, ← hc']
        refine congrArg (fun f => f <$> worldRun S (round5 S lpks tr rho
          (Function.update tt h o.t) (Function.update sg h sOwn)) c') (funext fun w => ?_)
        refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
          ((w.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round5 m tt sg)))), r)) ?_
        have e2 : capStarts S i ({ s' with ph := phase5 S w.1 } : RedState S) =
            ({ capStarts S i s' with ph := phase5 S w.1 } : RedState S) := rfl
        rw [e2, hcap, hx1]
      · have hw1 : w.1 ∈ support ((logImpl S h lpk lsk
            (Sum.inr (Sum.inl (.round5 m tt sg)))).run ls') :=
          mem_support_of_mem_support_simulateQ_run _ _ c' hw
        exact ⟨(logImpl_step_guess S h lpk lsk _ ls' w.1 hw1).2 i m hG',
          logImpl_step_le S h lpk lsk _ ls' w.1 hw1,
          logImpl_round5_sent4 S h lpk lsk m tt sg ls' lpks tr o sOwn hc4 w.1 hw1⟩
      · obtain ⟨⟨ans, ls''⟩, c''⟩ := a
        obtain ⟨⟨⟨ans', s''⟩, T''⟩, x''⟩ := b
        obtain ⟨hG'', hle'', hcer''⟩ := ha
        have hans : ans = ans' := congrArg Prod.fst hab
        have hmid'' : logMid S m i (ls'', c'') =
            redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
              (s'', T'', x'') := congrArg Prod.snd hab
        subst hans
        change prEvent (logSide S h lpk lsk i (k ans) ls'' c'') ≤
          prEvent (mainSide S h lpk lsk i key rho th (k ans) s'' T'' x'')
        rcases hcer'' with hf | ⟨hd, hopen⟩
        · exact le_of_eq_of_le
            (logSide_zero S h lpk lsk i m (k ans) ls'' c'' hG'' (Or.inl hf)) zero_le
        by_cases hbad : LogBad S ls''
        · exact le_of_eq_of_le
            (logSide_zero S h lpk lsk i m (k ans) ls'' c'' hG'' (Or.inr hbad)) zero_le
        -- the vectors given are the extracted ones
        have hnc : ¬ LogCollision S ls''.log := fun hh => hbad (Or.inl hh)
        have hno : ¬ LogOpened S ls''.vals ls''.log := fun hh => hbad (Or.inr hh)
        have hte : Function.update tx h o.t = Function.update tt h o.t := by
          funext j
          by_cases hj : j = h
          · subst hj
            rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, htx j hj]
            exact extractT_of_opened S l₄ ls''.log ls''.vals tr.ctx j (tr.d j) _
              (fun e he => hle''.1 e (hle'.1 e (hsub e he)))
              (hle''.2 _ (hle'.2 _ (hvals j hj))) (hopen j hj) hnc hno
        have hkey' : ls''.hon.cer m = .done tr.ctx key := by
          rw [hd, hkey, hte, hrho]
        have hJ'' : MidInv S m i true .done (logMid S m i (ls'', c'')) := by
          refine ⟨rfl, rfl, ?_, Or.inl ?_, ?_, fun hh => absurd hh Bool.true_eq_false.mp⟩
          · exact Function.update_self _ _ _
          · change phaseOf S (ls''.hon.cer m) = _
            rw [hkey']
            rfl
          · change (phaseOf S (ls''.hon.cer m)).isEarly = false
            rw [hkey']
            rfl
        exact tail_le S h lpk lsk i rho th m key (k ans) ls'' c'' s'' T'' x'' hmid'' hJ''
          ⟨tr.ctx, hkey'⟩ hG''

end Cut

end Group101Proof
