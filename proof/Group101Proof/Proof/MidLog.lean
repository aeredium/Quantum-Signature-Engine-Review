import Group101Proof.Proof.MidRed

/-!
# The run of the game with the list between two cuts is the run of the handler in the middle

`Proof/Plan.md`, section 12. After the start query of the guessed number and away from the
cuts, a step of the game with the list, run with the table and mapped onto the middle state
by `logMid`, is the answer of `midImpl` (`log_step_mid`). So a run of the game with the list
that stops at the cuts, mapped, is the run of `midImpl` that stops (`log_runUntil_mid`).

The step equation is shown for the honest party with the table (`hon_step_mid`), since
`logMid` reads the honest party's state and the table only. It asks that the ceremony `n` is
started (its phase is not `early`), that the query is not live, and that a key the ceremony
`n` holds is the key of the handler.

* `cerStep_refuse_of_not_live`: away from the cuts the honest party refuses every query of
  the ceremony.
* `signStep_of_done`, `signStep_of_not_done`: a signing step, by where the ceremony stands.
* `realImpl_step_cerN`: a step away from the cuts leaves the ceremony `n` where it was, or
  at the state after a refusal.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The honest party's state and the table, mapped onto the middle state. -/
def honMid (n i : ℕ) (y : HonestState S × WCache S) : MidState S :=
  (⟨eraseN S n y.1, i + 1, some n, phaseOf S (y.1.cer n)⟩, (y.1.sign n, y.2))

theorem logMid_eq (n i : ℕ) (y : LogState S × WCache S) :
    logMid S n i y = honMid S n i (y.1.hon, y.2) := rfl

/-- **Away from the cuts the honest party refuses every query of a ceremony that is
started.** -/
theorem cerStep_refuse_of_not_live (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S)
    (cs : CerState S) (hr : 1 ≤ cerRank S cs)
    (hlive : midLive S q.handle (Sum.inr (Sum.inl q)) (phaseOf S cs) = false) :
    cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) := by
  cases cs <;> cases q <;> first
    | rfl
    | (exfalso; simp [cerRank] at hr; done)
    | (exfalso; simp [midLive, phaseOf, CerQuery.handle] at hlive; done)

/-- The phase after a refusal, for a ceremony that is started. -/
theorem phaseOf_afterRefusal (cs : CerState S) (hr : 1 ≤ cerRank S cs) :
    phaseOf S cs.afterRefusal = (phaseOf S cs).afterRefusal := by
  cases cs <;> first
    | rfl
    | (exfalso; simp [cerRank] at hr; done)

/-- The phase of a ceremony is `done` exactly when the ceremony holds a key. -/
theorem phaseOf_isDone (cs : CerState S) :
    (phaseOf S cs).isDone = true ↔ ∃ ctx key, cs = .done ctx key := by
  cases cs <;> simp [phaseOf, Phase.isDone]

/-- A signing step under a key the ceremony holds. -/
theorem signStep_of_done (h : Party) (k : ℕ) (q : SignQuery S) (st : HonestState S)
    (ctx : B64) (key : SigningKey S) (hc : st.cer k = .done ctx key) :
    signStep S h k q st =
      liftS S ((signImpl S h key q).run (st.sign k)) >>= fun x =>
        pure (x.1, ({ cer := st.cer, sign := Function.update st.sign k x.2 } :
          HonestState S)) := by
  unfold signStep
  rw [hc]
  rfl

/-- A signing step under a handle whose ceremony holds no key is refused. -/
theorem signStep_of_not_done (h : Party) (k : ℕ) (q : SignQuery S) (st : HonestState S)
    (hc : ∀ ctx key, st.cer k ≠ .done ctx key) :
    signStep S h k q st = pure (q.refuse, st) := by
  unfold signStep
  split
  · rename_i ctx key hst
    exact absurd hst (hc ctx key)
  · rfl

section Step

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (n i : ℕ) (key : SigningKey S)

theorem eraseN_cer_of_ne (st : HonestState S) {k : ℕ} (hk : ¬ k = n) :
    (eraseN S n st).cer k = st.cer k := Function.update_of_ne hk _ _

theorem eraseN_sign_of_ne (st : HonestState S) {k : ℕ} (hk : ¬ k = n) :
    (eraseN S n st).sign k = st.sign k := Function.update_of_ne hk _ _

/-- **A step away from the cuts leaves the ceremony `n` where it was, or at the state after
a refusal.** -/
theorem realImpl_step_cerN (t : (World S + honestSpec S).Domain) (st : HonestState S)
    (hr : 1 ≤ cerRank S (st.cer n)) (hlive : midLive S n t (phaseOf S (st.cer n)) = false) :
    ∀ w ∈ support ((realImpl S h lpk lsk t).run st),
      w.2.cer n = st.cer n ∨ w.2.cer n = (st.cer n).afterRefusal := by
  intro w hw
  rcases t with w' | q | ⟨k, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run st =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    rw [e] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact Or.inl rfl
  · rw [realImpl_apply_cer] at hw
    obtain ⟨ac, hac, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    erw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    change Function.update st.cer q.handle ac.2 n = st.cer n ∨
      Function.update st.cer q.handle ac.2 n = (st.cer n).afterRefusal
    by_cases hq : q.handle = n
    · subst hq
      rw [Function.update_self]
      rw [cerStep_refuse_of_not_live S h lpk lsk q _ hr hlive, support_pure,
        Set.mem_singleton_iff] at hac
      rw [hac]
      exact Or.inr rfl
    · have hn : n ≠ q.handle := fun e => hq e.symm
      rw [Function.update_of_ne hn]
      exact Or.inl rfl
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (k, q)))).run st = signStep S h k q st :=
      rfl
    rw [e] at hw
    rw [signStep_cer S h k q st hw]
    exact Or.inl rfl

/-- **One step of the honest party with the table, away from the cuts, mapped onto the
middle state, is the answer of the handler in the middle.** -/
theorem hon_step_mid (t : (World S + honestSpec S).Domain) (st : HonestState S)
    (c : WCache S) (hr : 1 ≤ cerRank S (st.cer n))
    (hlive : midLive S n t (phaseOf S (st.cer n)) = false)
    (hkey : ∀ ctx k, st.cer n = .done ctx k → k = key) :
    (fun u : ((World S + honestSpec S).Range t × HonestState S) × WCache S =>
        (u.1.1, honMid S n i (u.1.2, u.2))) <$>
        worldRun S ((realImpl S h lpk lsk t).run st) c =
      (midImpl S h lpk lsk n key t).run (honMid S n i (st, c)) := by
  rcases t with w | q | ⟨k, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w)).run st =
        (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    rw [e]
    exact worldRun_bind_pure_map S (liftM ((World S).query w) : OracleComp (World S) _)
      (fun u => (u, st)) (fun u => (u.1.1, honMid S n i (u.1.2, u.2))) c
  · rw [realImpl_apply_cer]
    by_cases hq : q.handle = n
    · subst hq
      refine Eq.trans ?_ (midImpl_cer_self S h lpk lsk q.handle key q _ rfl).symm
      have e2 : worldRun S (cerStep S h lpk lsk q (st.cer q.handle) >>= fun ac =>
            (pure (ac.1, ({ st with cer := Function.update st.cer q.handle ac.2 } :
              HonestState S)) : OracleComp (World S) (CerQuery.Out S q × HonestState S))) c =
          pure ((q.refuse, (⟨Function.update st.cer q.handle
            ((st.cer q.handle).afterRefusal), st.sign⟩ : HonestState S)), c) := by
        rw [cerStep_refuse_of_not_live S h lpk lsk q _ hr hlive, pure_bind]
        rfl
      refine (congrArg (fun mm => _ <$> mm) e2).trans ?_
      refine (map_pure _ _).trans ?_
      refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
        (pure ((q.refuse : (World S + honestSpec S).Range (Sum.inr (Sum.inl q))), r) :
          ProbComp _)) ?_
      unfold honMid eraseN
      simp only [Function.update_self, Function.update_idem,
        phaseOf_afterRefusal S (st.cer q.handle) hr]
    · refine Eq.trans ?_ (midImpl_cer_other S h lpk lsk n key q _ hq).symm
      have hn : n ≠ q.handle := fun e => hq e.symm
      refine (worldRun_bind_pure_map S (cerStep S h lpk lsk q (st.cer q.handle))
        (fun ac => (ac.1, ({ st with cer := Function.update st.cer q.handle ac.2 } :
          HonestState S))) (fun u => (u.1.1, honMid S n i (u.1.2, u.2))) c).trans ?_
      have hc : (honMid S n i (st, c)).1.hon.cer q.handle = st.cer q.handle :=
        eraseN_cer_of_ne S n st hq
      rw [hc]
      refine congrArg (fun f => f <$> worldRun S (cerStep S h lpk lsk q (st.cer q.handle)) c)
        (funext fun a => ?_)
      refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
        ((a.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl q))), r)) ?_
      unfold honMid eraseN
      simp only [Function.update_of_ne hn, Function.update_comm hn]
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (k, q)))).run st = signStep S h k q st :=
      rfl
    rw [e]
    by_cases hk : k = n
    · subst hk
      by_cases hd : ∃ ctx key', st.cer k = .done ctx key'
      · obtain ⟨ctx, key', hc⟩ := hd
        have hkk : key' = key := hkey ctx key' hc
        subst hkk
        have hdone : (honMid S k i (st, c)).1.ph.isDone = true :=
          (phaseOf_isDone S (st.cer k)).mpr ⟨ctx, key', hc⟩
        refine Eq.trans ?_ (midImpl_sign_done S h lpk lsk k key' q _ hdone).symm
        rw [signStep_of_done S h k q st ctx key' hc]
        refine (worldRun_bind_pure_map S (liftS S ((signImpl S h key' q).run (st.sign k)))
          (fun x => (x.1, ({ cer := st.cer, sign := Function.update st.sign k x.2 } :
            HonestState S))) (fun u => (u.1.1, honMid S k i (u.1.2, u.2))) c).trans ?_
        refine congrArg (fun f => f <$> worldRun S
          (liftS S ((signImpl S h key' q).run (st.sign k))) c) (funext fun a => ?_)
        refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
          ((a.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inr (k, q)))), r)) ?_
        unfold honMid eraseN
        simp only [Function.update_self, Function.update_idem]
      · have hnd : ∀ ctx key', st.cer k ≠ .done ctx key' := fun ctx key' e => hd ⟨ctx, key', e⟩
        have hwait : ¬ (honMid S k i (st, c)).1.ph.isDone = true := fun hh =>
          hd ((phaseOf_isDone S (st.cer k)).mp hh)
        refine Eq.trans ?_ (midImpl_sign_wait S h lpk lsk k key q _ hwait).symm
        rw [signStep_of_not_done S h k q st hnd]
        rfl
    · refine Eq.trans ?_ (midImpl_sign_other S h lpk lsk n key k q _ hk).symm
      have hn : n ≠ k := fun e => hk e.symm
      have hck : (eraseN S n st).cer k = st.cer k := eraseN_cer_of_ne S n st hk
      have hsk : (eraseN S n st).sign k = st.sign k := eraseN_sign_of_ne S n st hk
      change _ = _ <$> worldRun S (signStep S h k q (eraseN S n st)) c
      by_cases hd : ∃ ctx key', st.cer k = .done ctx key'
      · obtain ⟨ctx, key', hc⟩ := hd
        rw [signStep_of_done S h k q st ctx key' hc,
          signStep_of_done S h k q (eraseN S n st) ctx key' (hck.trans hc), hsk]
        refine (worldRun_bind_pure_map S (liftS S ((signImpl S h key' q).run (st.sign k)))
          (fun x => (x.1, ({ cer := st.cer, sign := Function.update st.sign k x.2 } :
            HonestState S))) (fun u => (u.1.1, honMid S n i (u.1.2, u.2))) c).trans ?_
        refine Eq.trans ?_ (worldRun_bind_pure_map S
          (liftS S ((signImpl S h key' q).run (st.sign k)))
          (fun x => (x.1, (⟨(eraseN S n st).cer,
            Function.update (eraseN S n st).sign k x.2⟩ : HonestState S)))
          (fun y : (SignQuery.Out S q × HonestState S) × WCache S =>
            ((y.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inr (k, q)))),
              ((({ (honMid S n i (st, c)).1 with hon := y.1.2 } : RedState S)),
                ((honMid S n i (st, c)).2.1, y.2)))) c).symm
        refine congrArg (fun f => f <$> worldRun S
          (liftS S ((signImpl S h key' q).run (st.sign k))) c) (funext fun a => ?_)
        refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
          ((a.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inr (k, q)))), r)) ?_
        unfold honMid eraseN
        simp only [Function.update_of_ne hn, Function.update_comm hn]
      · have hnd : ∀ ctx key', st.cer k ≠ .done ctx key' := fun ctx key' e => hd ⟨ctx, key', e⟩
        have hnd' : ∀ ctx key', (eraseN S n st).cer k ≠ .done ctx key' := fun ctx key' e =>
          hd ⟨ctx, key', hck.symm.trans e⟩
        rw [signStep_of_not_done S h k q st hnd,
          signStep_of_not_done S h k q (eraseN S n st) hnd']
        rfl

/-- A phase that is not `early` is the phase of a ceremony that is started. -/
theorem rank_of_not_early (cs : CerState S) (he : (phaseOf S cs).isEarly = false) :
    1 ≤ cerRank S cs := by
  cases cs <;> first
    | (simp [cerRank]; done)
    | cases he

/-- A ceremony that holds a key after a refusal held it before. -/
theorem afterRefusal_eq_done {cs : CerState S} {ctx : B64} {k : SigningKey S}
    (he : cs.afterRefusal = .done ctx k) : cs = .done ctx k := by
  cases cs <;> first
    | exact he
    | cases he

/-- **One step of the game with the list and the table, away from the cuts, mapped onto the
middle state, is the answer of the handler in the middle.** -/
theorem log_step_mid (t : (World S + honestSpec S).Domain) (ls : LogState S) (c : WCache S)
    (hr : 1 ≤ cerRank S (ls.hon.cer n))
    (hlive : midLive S n t (phaseOf S (ls.hon.cer n)) = false)
    (hkey : ∀ ctx k, ls.hon.cer n = .done ctx k → k = key) :
    (fun w : (World S + honestSpec S).Range t × (LogState S × WCache S) =>
        (w.1, logMid S n i w.2)) <$> ((tabOf S (logImpl S h lpk lsk)) t).run (ls, c) =
      (midImpl S h lpk lsk n key t).run (logMid S n i (ls, c)) := by
  rw [tabOf_step, Functor.map_map]
  refine Eq.trans ?_ (hon_step_mid S h lpk lsk n i key t ls.hon c hr hlive hkey)
  exact map_of_eq_map (logImpl_step_hon S h lpk lsk t ls c)
    (fun u => (u.1.1, honMid S n i (u.1.2, u.2)))

/-- **The run of the game with the list between two cuts, with the table and mapped onto the
middle state, is the run of the handler in the middle.** `sr` is a rule for stopping on a
state of the reduction that says stop at every query that is live in the phase `ph₀`; a key
the ceremony `n` holds is the key of the handler. -/
theorem log_runUntil_mid (dn : Bool) (ph₀ : Phase S)
    (sr : (World S + honestSpec S).Domain → RedState S → Bool)
    (hsr : ∀ t r, midLive S n t ph₀ = true → sr t r = true) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (ls : LogState S) (c : WCache S)
    (hJ : MidInv S n i dn ph₀ (logMid S n i (ls, c)))
    (hkey : ∀ ctx k, ls.hon.cer n = .done ctx k → k = key) :
    (fun z : (Stopped (World S + honestSpec S) α × LogState S) × WCache S =>
        (z.1.1, logMid S n i (z.1.2, z.2))) <$>
        worldRun S (runUntil (logImpl S h lpk lsk)
          (fun t ls => sr t (logMid S n i (ls, ∅)).1) oa ls) c =
      runUntil (midImpl S h lpk lsk n key) (fun t m => sr t m.1) oa (logMid S n i (ls, c)) := by
  have e := tabOf_runUntil S (logImpl S h lpk lsk)
    (fun t ls => sr t (logMid S n i (ls, ∅)).1) oa ls c
  have hfacts : ∀ (t : (World S + honestSpec S).Domain) (y : LogState S × WCache S),
      MidInv S n i dn ph₀ (logMid S n i y) → ¬ sr t (logMid S n i y).1 = true →
        1 ≤ cerRank S (y.1.hon.cer n) ∧ midLive S n t (phaseOf S (y.1.hon.cer n)) = false := by
    intro t y hJy hst
    refine ⟨rank_of_not_early S _ hJy.2.2.2.2.1, ?_⟩
    rcases hJy.2.2.2.1 with e' | e'
    · rcases hl : midLive S n t ph₀ with _ | _
      · exact (congrArg (midLive S n t) e').trans hl
      · exact absurd (hsr t _ hl) hst
    · exact (congrArg (midLive S n t) e').trans (midLive_afterRefusal S n t ph₀)
  have hstep : ∀ (t : (World S + honestSpec S).Domain) (y : LogState S × WCache S),
      (MidInv S n i dn ph₀ (logMid S n i y) ∧
        ∀ ctx k, y.1.hon.cer n = .done ctx k → k = key) →
      ¬ sr t (logMid S n i y).1 = true →
      (fun w : (World S + honestSpec S).Range t × (LogState S × WCache S) =>
          (w.1, logMid S n i w.2)) <$> ((tabOf S (logImpl S h lpk lsk)) t).run y =
        (midImpl S h lpk lsk n key t).run (logMid S n i y) := by
    intro t y hI hst
    obtain ⟨hr, hl⟩ := hfacts t y hI.1 hst
    exact log_step_mid S h lpk lsk n i key t y.1 y.2 hr hl hI.2
  have key' := runUntil_proj (tabOf S (logImpl S h lpk lsk)) (midImpl S h lpk lsk n key)
    (logMid S n i) (fun t y => sr t (logMid S n i y).1) (fun t m => sr t m.1)
    (fun y => MidInv S n i dn ph₀ (logMid S n i y) ∧
      ∀ ctx k, y.1.hon.cer n = .done ctx k → k = key)
    (fun _ _ _ => rfl) hstep
    (fun t y hI hst w hw => by
      refine ⟨?_, ?_⟩
      · refine midImpl_keeps S h lpk lsk n key i dn ph₀ t _ hI.1 (w.1, logMid S n i w.2) ?_
        rw [← hstep t y hI hst, support_map]
        exact ⟨w, hw, rfl⟩
      · obtain ⟨hr, hl⟩ := hfacts t y hI.1 hst
        obtain ⟨ls', c'⟩ := y
        obtain ⟨yy, hyy, rfl⟩ := tabLog_step_support S h lpk lsk t ls' c' hw
        have h1 : yy.1 ∈ support ((simulateQ (logW S h)
            ((realImpl S h lpk lsk t).run ls'.hon)).run ls'.log) :=
          mem_support_of_mem_support_simulateQ_run _ _ c' hyy
        have h2 : yy.1.1 ∈ support ((realImpl S h lpk lsk t).run ls'.hon) :=
          mem_support_of_mem_support_simulateQ_run _ _ ls'.log h1
        intro ctx k hk
        have hk' : yy.1.1.2.cer n = .done ctx k := by
          have := hk
          change (logAfter S h t ls' yy.1.1.2 yy.1.2).hon.cer n = .done ctx k at this
          rwa [logAfter_hon] at this
        rcases realImpl_step_cerN S h lpk lsk n t ls'.hon hr hl yy.1.1 h2 with e' | e'
        · exact hI.2 ctx k (e'.symm.trans hk')
        · exact hI.2 ctx k (afterRefusal_eq_done S (e'.symm.trans hk')))
    oa (ls, c) ⟨hJ, hkey⟩
  refine Eq.trans ?_ key'
  change _ = _ <$> runUntil (tabOf S (logImpl S h lpk lsk))
    (fun t x => (fun t ls => sr t (logMid S n i (ls, ∅)).1) t x.1) oa (ls, c)
  rw [e, Functor.map_map]

end Step

end Group101Proof
