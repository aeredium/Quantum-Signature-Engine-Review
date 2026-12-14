import Group101Proof.Proof.EndWin

/-!
# After round 5 of the guessed ceremony: the rest of the last game against the ideal game

`Proof/Plan.md`, section 12. This is the last stage of the comparison, carried out in full
with the tools of this part: the two run equations, the statement about an event after a
bind, and the end. From a state of the game with the list and a state of the reduction's
second stage with the same image in the middle, in which the guessed ceremony holds the key
of the ideal game, the rest of the run of the adversary and the check of the forgery are won
with the guessed number no more often than the rest of the reduction's run followed by the
verification of the ideal game accepts on a pair for which no session was started
(`tail_le`).

* `log_run_done`: a key a ceremony holds is kept by every run of the game with the list.
* `runOK_map`: a way of running a stage respects a function applied at the end.
* `log_run_mid`, `red_run_mid`: the two run equations for a run to its end.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The honest party refuses every query of a ceremony that holds a key, and the key stays. -/
theorem cerStep_done (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S) (ctx : B64)
    (key : SigningKey S) :
    cerStep S h lpk lsk q (.done ctx key) = pure (q.refuse, .done ctx key) := by
  cases q <;> rfl

/-- **A key a ceremony holds is kept by every run of the game with the list.** -/
theorem log_run_done (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (ctx : B64)
    (key : SigningKey S) {α : Type} (oa : OracleComp (World S + honestSpec S) α)
    (s : LogState S) (hs : s.hon.cer n = .done ctx key) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s),
      z.2.hon.cer n = .done ctx key := by
  intro z hz
  refine run_keeps_rel (logImpl S h lpk lsk)
    (fun a b : LogState S => a.hon.cer n = .done ctx key → b.hon.cer n = .done ctx key)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx)) (fun t s w hw hs' => ?_) oa s z hz hs
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  change (logAfter S h t s y.1.2 y.2).hon.cer n = .done ctx key
  rw [logAfter_hon]
  refine realImpl_step_keeps S h lpk lsk n (fun cs => cs = .done ctx key)
    (fun q cs _ hJ out hout => ?_) t s.hon hs' y.1
    (mem_support_of_mem_support_simulateQ_run _ _ s.log hy)
  rw [hJ, cerStep_done, support_pure, Set.mem_singleton_iff] at hout
  rw [hout]

section Runner

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X Z : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  {ρ : (α : Type) → m α → X → ProbComp (α × X)} {zOf : X → Z}
  {cacheOf : X → S.roSpec.QueryCache}

/-- **A way of running a stage respects a function applied at the end.** -/
theorem runOK_map (hρ : RunOK S lf ρ zOf cacheOf) {α β : Type} (f : α → β) (a : m α)
    (x : X) : ρ β (f <$> a) x = (fun p : α × X => (f p.1, p.2)) <$> ρ α a x := by
  rw [map_eq_bind_pure_comp, hρ.bind_run, map_eq_bind_pure_comp]
  refine bind_congr fun p => ?_
  exact hρ.pure_run _ _

end Runner

section Tail

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)
  (n : ℕ) (key : SigningKey S)

/-- No query is live once the guessed ceremony is finished. -/
theorem midLive_done (t : (World S + honestSpec S).Domain) :
    midLive S n t (Phase.done : Phase S) = false := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> rfl
  · rfl

/-- **The run of the game with the list to its end, after round 5 of the guessed ceremony,
mapped onto the middle state, is the run of the handler in the middle.** -/
theorem log_run_mid (oa : AdvProg S) (ls : LogState S) (c : WCache S)
    (hJ : MidInv S n i true .done (logMid S n i (ls, c)))
    (hkey : ∀ ctx k, ls.hon.cer n = .done ctx k → k = key) :
    (fun z : (AdvOut S × LogState S) × WCache S =>
        ((Sum.inl z.1.1 : Stopped (World S + honestSpec S) (AdvOut S)),
          logMid S n i (z.1.2, z.2))) <$>
        worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run ls) c =
      runUntil (midImpl S h lpk lsk n key) (fun _ _ => false) oa (logMid S n i (ls, c)) := by
  have L := log_runUntil_mid S h lpk lsk n i key true .done (fun _ _ => false)
    (fun t _ hl => absurd ((midLive_done S n t).symm.trans hl) Bool.false_ne_true) oa ls c hJ
    hkey
  rw [runUntil_never, worldRun_map, Functor.map_map] at L
  exact L

/-- **The run of the reduction's second stage to its end, after round 5 of the guessed
ceremony, mapped onto the middle state, is the run of the handler in the middle.** -/
theorem red_run_mid (oa : AdvProg S) (s : RedState S) (T : RedTable S)
    (x : SignState S × S.roSpec.QueryCache)
    (hJ : MidInv S n i true .done
      (redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i (s, T, x))) :
    (fun y : ((AdvOut S × RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
        ((Sum.inl y.1.1.1 : Stopped (World S + honestSpec S) (AdvOut S)),
          redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
            (y.1.1.2, y.1.2, y.2))) <$>
        mainRun S h key _ (((simulateQ
          (redImpl S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y)
            (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
            h lpk lsk i rho th) oa).run s).run T) x =
      runUntil (midImpl S h lpk lsk n key) (fun _ _ => false) oa
        (redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (s, T, x)) := by
  have R := red_runUntil_mid S (runOK_main S h key) true .done
    (fun _ => fwdOK_main S h key lpk lsk i rho th n) (fun _ _ => false)
    (fun t _ hl => absurd ((midLive_done S n t).symm.trans hl) Bool.false_ne_true) oa s T x hJ
  rw [runUntil_never, StateT.run_map, runOK_map S (runOK_main S h key), Functor.map_map] at R
  exact R

/-- **After round 5 of the guessed ceremony the rest of the last game is won no more often
than the ideal game.** `ls`, `c` are the state and the table of the game with the list, and
`s`, `T`, `x` the state, the table and the runner's state of the reduction's second stage,
with the same image in the middle; the guessed ceremony is finished and holds the key `key`
of the ideal game, and the guessed number belongs to the handle `n` alone. Then the rest of
the run of the adversary and the check of the forgery end with a win whose ceremony has the
guessed number no more often than the rest of the reduction's run, followed by the
verification under `key.pk` with the table of the hash functions of the scheme, accepts on a
pair for which the signing oracle of the ideal game started no session. -/
theorem tail_le (oa : AdvProg S) (ls : LogState S) (c : WCache S) (s : RedState S)
    (T : RedTable S) (x : SignState S × S.roSpec.QueryCache)
    (heq : logMid S n i (ls, c) =
      redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i (s, T, x))
    (hJ : MidInv S n i true .done (logMid S n i (ls, c)))
    (hkey : ∃ cctx, ls.hon.cer n = .done cctx key) (hG : GuessInv S i n ls) :
    prEvent (worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run ls) c >>= fun z =>
        (fun w : LogRes S × WCache S => resWin S w.1 ∧ resIdx S w.1 = i) <$>
          worldRun S (logEnd S h z.1) z.2) ≤
      prEvent (mainRun S h key _ (((simulateQ
          (redImpl S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y)
            (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
            h lpk lsk i rho th) oa).run s).run T) x >>= fun y =>
        (fun v : Bool × S.roSpec.QueryCache =>
            (v.1 && !decide ((y.1.1.1.2.1, y.1.1.1.2.2.1) ∈ y.2.1.signed)) = true) <$>
          schemeRun S (S.mldsa.verify key.pk (y.1.1.1.2.1, y.1.1.1.2.2.1) y.1.1.1.2.2.2)
            y.2.2) := by
  obtain ⟨cctx, hdone⟩ := hkey
  have hkey' : ∀ ctx k, ls.hon.cer n = .done ctx k → k = key := by
    intro ctx k hk
    rw [hdone] at hk
    injection hk with _ e
    exact e.symm
  have hL := log_run_mid S h lpk lsk i n key oa ls c hJ hkey'
  have hR := red_run_mid S h lpk lsk i rho th n key oa s T x (heq ▸ hJ)
  refine prEvent_bind_le_of_proj _ _
    (fun z : (AdvOut S × LogState S) × WCache S =>
      ((Sum.inl z.1.1 : Stopped (World S + honestSpec S) (AdvOut S)),
        logMid S n i (z.1.2, z.2)))
    (fun y : ((AdvOut S × RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
      ((Sum.inl y.1.1.1 : Stopped (World S + honestSpec S) (AdvOut S)),
        redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (y.1.1.2, y.1.2, y.2)))
    (hL.trans ((congrArg (runUntil (midImpl S h lpk lsk n key) (fun _ _ => false) oa)
      heq).trans hR.symm))
    (fun z => GuessInv S i n z.1.2 ∧ z.1.2.hon.cer n = .done cctx key) (fun _ => True)
    (fun z hz => ?_) (fun _ _ => trivial) _ _ (fun a b ha _ hab => ?_)
  · have hz1 : z.1 ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run ls) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hz
    exact ⟨log_run_guessInv S h lpk lsk i n oa ls hG z.1 hz1,
      log_run_done S h lpk lsk n cctx key oa ls hdone z.1 hz1⟩
  · obtain ⟨⟨out, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨out', s'⟩, T'⟩, ⟨ss', c₁'⟩⟩ := b
    obtain ⟨hG', hd'⟩ := ha
    have hout : out = out' := Sum.inl.inj (congrArg Prod.fst hab)
    have hmid : logMid S n i (ls', c') =
        redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (s', T', (ss', c₁')) := congrArg Prod.snd hab
    have hss : ls'.hon.sign n = ss' := congrArg (fun m : MidState S => m.2.1) hmid
    have hc' : c' = joinTab S c₁' T' := congrArg (fun m : MidState S => m.2.2) hmid
    subst hout
    change prEvent ((fun w : LogRes S × WCache S => resWin S w.1 ∧ resIdx S w.1 = i) <$>
        worldRun S (logEnd S h (out, ls')) c') ≤
      prEvent ((fun v : Bool × S.roSpec.QueryCache =>
          (v.1 && !decide ((out.2.1, out.2.2.1) ∈ ss'.signed)) = true) <$>
        schemeRun S (S.mldsa.verify key.pk (out.2.1, out.2.2.1) out.2.2.2) c₁')
    by_cases hn : out.1 = n
    · have hd'' : ls'.hon.cer out.1 = .done cctx key := by
        rw [hn]
        exact hd'
      have hend := logEnd_win_le_verify S h out ls' cctx key hd'' c₁' T'
      rw [hn, hss, ← hc'] at hend
      refine le_trans ?_ hend
      exact prEvent_mono_of_support _ _ _ fun w _ hw => hw.1.1
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hwin => hn ?_)
        zero_le
      have hw1 : w.1 ∈ support (logEnd S h (out, ls')) :=
        mem_support_of_mem_support_simulateQ_run _ _ c' hw
      have htail : logTail S h lpk lsk
          ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls') =
          logEnd S h (out, ls') := pure_bind _ _
      have hname := logTail_guess S h lpk lsk i n
        ((Sum.inl out : Stopped (World S + honestSpec S) (AdvOut S)), ls') hG' w.1
        (htail ▸ hw1) hwin.1.1 hwin.2
      exact ((logEnd_win_live S h (out, ls') w.1 hw1).1).symm.trans hname

end Tail

end Group101Proof
