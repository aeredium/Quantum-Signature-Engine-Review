import Group101Proof.Proof.MidStart

/-!
# The end: a win of the last game is a win of the ideal game, and the two ways of running

`Proof/Plan.md`, sections 11.5 (goal 5, the end) and 12.

* `logEnd_win_le_verify`: where the ceremony the adversary named holds a key, the end of the
  game with the list gives a forgery no more often than the verification of the ideal game
  accepts on a pair for which no session was started. The verification is run with the
  table of the hash functions of the scheme, and that table joined with the reduction's is
  the table of the game. The real condition also excludes the trial pair, and is the
  stronger; the query for the trial message is not seen by the event.
* `runOK_chooseS`: the first stage of the reduction is run by `schemeRun`, with the sessions
  of the middle state held at none. `fwdOK_main`: in the second stage a forwarded signing
  query has the form the run equation asks for. They are the two ways of running to which
  `red_runUntil_mid` is applied.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The first stage is run by `schemeRun`**, with the sessions of the middle state held at
none: the first stage has no signing oracle. -/
theorem runOK_chooseS :
    RunOK S (m := SchemeComp S) (fun _ y => y) (fun _ y c => schemeRun S y c)
      (fun _ => SignState.init S) (fun c => c) where
  pure_run _ _ := rfl
  bind_run a f x := schemeRun_bind S a f x
  draw_run samp x := by
    unfold schemeRun
    rw [roSim.run_liftM]
  inW_run prog T x := by
    rw [← inW_run_table S prog T x, Functor.map_map]

/-- **In the second stage a forwarded signing query has the form the run equation asks
for.** -/
theorem fwdOK_main (h : Party) (key : SigningKey S) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)
    (rho : B32) (th : Option S.Rk) (n : ℕ) :
    FwdOK S (lf := fun _ y => liftM y) (ρ := mainRun S h key) (zOf := fun x => x.1)
      (cacheOf := fun x => x.2)
      (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
      h lpk lsk i rho th n key :=
  fun q s hch hd => redImpl_fwd_tracks S h key lpk lsk i rho th n q s (by simp [hch, hd])

/-- The check of a forgery under a key the ceremony holds, spelled out. -/
theorem isForgery_of_done (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx)
    (sig : S.Sig) (cctx : B64) (key : SigningKey S) (hc : st.cer n = .done cctx key) :
    isForgery S st n msg ctx sig =
      liftS S (S.mldsa.verify key.pk (msg, ctx) sig) >>= fun accepted =>
        trialMessage S cctx key.pk >>= fun trial =>
          pure (accepted && !decide ((msg, ctx) ∈ (st.sign n).signed)
            && !decide ((msg, ctx) = (trial, S.ctxTrial))) := by
  unfold isForgery
  rw [hc]

/-- **The end of the game against the verification of the ideal game.** `out` is what the
adversary returned and `ls` the state the run left. If the ceremony it named holds the key
`key`, then with the table of the game the two tables joined: the end of the game with the
list gives a forgery no more often than the verification under `key.pk`, run with the table
of the hash functions of the scheme, accepts while no session was started on the pair. -/
theorem logEnd_win_le_verify (h : Party) (out : AdvOut S) (ls : LogState S) (cctx : B64)
    (key : SigningKey S) (hc : ls.hon.cer out.1 = .done cctx key) (c₁ : S.roSpec.QueryCache)
    (T : RedTable S) :
    Pr{let w ← worldRun S (logEnd S h (out, ls)) (joinTab S c₁ T)}[w.1.1 = true] ≤
      Pr{let z ← schemeRun S (S.mldsa.verify key.pk (out.2.1, out.2.2.1) out.2.2.2) c₁}[
        (z.1 && !decide ((out.2.1, out.2.2.1) ∈ (ls.hon.sign out.1).signed)) = true] := by
  -- the list is not read by the event
  have e1 : (fun w : LogRes S × WCache S => w.1.1) <$>
        worldRun S (logEnd S h (out, ls)) (joinTab S c₁ T) =
      (fun u : Bool × WCache S => u.1) <$>
        worldRun S (isForgery S ls.hon out.1 out.2.1 out.2.2.1 out.2.2.2) (joinTab S c₁ T) := by
    unfold logEnd
    refine (worldRun_bind_pure_map S _ (fun w : Bool × HLog S =>
      ((w.1, out.1, ({ ls with log := w.2 } : LogState S)) : LogRes S))
      (fun w : LogRes S × WCache S => w.1.1) _).trans ?_
    exact map_of_eq_map (worldRun_logW_fst S h
      (isForgery S ls.hon out.1 out.2.1 out.2.2.1 out.2.2.2) ls.log (joinTab S c₁ T))
      (fun u : Bool × WCache S => u.1)
  have e2 : Pr{let w ← worldRun S (logEnd S h (out, ls)) (joinTab S c₁ T)}[w.1.1 = true] =
      Pr{let u ← (worldRun S (isForgery S ls.hon out.1 out.2.1 out.2.2.1 out.2.2.2)
        (joinTab S c₁ T))}[u.1 = true] := by
    rw [← prEvent_comp_map _ (fun w : LogRes S × WCache S => w.1.1) (fun b => b = true), e1,
      prEvent_comp_map]
  rw [e2, isForgery_of_done S ls.hon out.1 out.2.1 out.2.2.1 out.2.2.2 cctx key hc,
    worldRun_bind]
  -- the verification is the same run on both sides
  have e3 : Pr{let z ← schemeRun S (S.mldsa.verify key.pk (out.2.1, out.2.2.1) out.2.2.2) c₁}[
        (z.1 && !decide ((out.2.1, out.2.2.1) ∈ (ls.hon.sign out.1).signed)) = true] =
      Pr{let y ← (worldRun S (liftS S (S.mldsa.verify key.pk (out.2.1, out.2.2.1) out.2.2.2))
        (joinTab S c₁ T))}[
        (y.1 && !decide ((out.2.1, out.2.2.1) ∈ (ls.hon.sign out.1).signed)) = true] := by
    rw [← liftS_run_table S _ T c₁, prEvent_comp_map]
  rw [e3]
  -- a run in which the verification refuses, or a session was started, is no forgery
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun y _ hy => ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun u hu hut => hy ?_
  have hu1 : u.1 ∈ support (trialMessage S cctx key.pk >>= fun trial =>
      (pure (y.1 && !decide ((out.2.1, out.2.2.1) ∈ (ls.hon.sign out.1).signed)
        && !decide ((out.2.1, out.2.2.1) = (trial, S.ctxTrial))) : OracleComp (World S) Bool)) :=
    mem_support_of_mem_support_simulateQ_run _ _ y.2 hu
  obtain ⟨trial, -, hu1⟩ := (mem_support_bind_iff _ _ _).mp hu1
  rw [support_pure, Set.mem_singleton_iff] at hu1
  rw [hu1] at hut
  have h3 : (y.1 && !decide ((out.2.1, out.2.2.1) ∈ (ls.hon.sign out.1).signed)) = true ∧
      (!decide ((out.2.1, out.2.2.1) = (trial, S.ctxTrial))) = true := by
    simpa only [Bool.and_eq_true] using hut
  exact h3.1

end Group101Proof
