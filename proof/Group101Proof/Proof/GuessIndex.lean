import Group101Proof.Proof.TableSplit

/-!
# A win with the guessed number names the guessed ceremony

`Proof/Plan.md`, sections 9.4 (part 5a) and 10.2. The last game is won when it ends with a
forgery and the ceremony the adversary named was opened by the start query of the guessed
number `i`. The comparison with the ideal game needs: that ceremony is the one the game
treats apart, with the handle `n` of the start query at which the run was cut.

* `RecInv`: every ceremony that is started and not at a fault has the number of the start
  query that opened it, below the count. `GuessInv i n`: moreover the count is above `i`,
  and the only such ceremony with the number `i` has the handle `n`.
* `logImpl_step_guess`: one step of the game with the list keeps both. `log_run_recInv`,
  `log_runUntil_recInv`, `log_run_guessInv`, `log_runUntil_guessInv`: so does every run.
* `afterStart_guessInv`: the state after the start query of number `i` satisfies
  `GuessInv i n`, when that query opened the ceremony `n`.
* `logTail_guess`: from a stopped run with `GuessInv i n`, a forgery whose ceremony has the
  number `i` names `n`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **Every ceremony the honest party is in has its number**: a ceremony that is started and
not at a fault was given the number of the start query that opened it, below the count. -/
def RecInv (s : LogState S) : Prop :=
  ∀ m, cerLive S (s.hon.cer m) = true → ∃ j, s.sr.idx m = some j ∧ j < s.sr.starts

/-- **The guessed number belongs to the handle `n` alone**: the count of the start queries is
above `i`, every ceremony the honest party is in has its number, and one with the number `i`
has the handle `n`. -/
def GuessInv (i n : ℕ) (s : LogState S) : Prop :=
  i < s.sr.starts ∧ RecInv S s ∧
    ∀ m, cerLive S (s.hon.cer m) = true → s.sr.idx m = some i → m = n

/-- Nothing started: no ceremony needs a number. -/
theorem recInv_init (l : HLog S) : RecInv S (LogState.init S l) := by
  intro m hm
  cases hm

/-- **One ceremony moved on, and the record brought up to date**, keeps both invariants. -/
theorem guess_cer_step (s : LogState S) (q : CerQuery S) (cs' : CerState S)
    (hlive : cerLive S cs' = true →
      cerLive S (s.hon.cer q.handle) = true ∨
        (cerIsStart S q = true ∧ cerUnopened S (s.hon.cer q.handle) = true))
    (s' : LogState S) (hhon : s'.hon.cer = Function.update s.hon.cer q.handle cs')
    (hsr : s'.sr = startAdd S s.sr q (s.hon.cer q.handle)) :
    (RecInv S s → RecInv S s') ∧ ∀ i n, GuessInv S i n s → GuessInv S i n s' := by
  have hstarts : s.sr.starts ≤ s'.sr.starts := by
    rw [hsr]
    unfold startAdd
    split_ifs <;> simp
  have hrec : RecInv S s → RecInv S s' := by
    intro hR m hm
    rw [hhon] at hm
    rw [hsr]
    by_cases hmq : m = q.handle
    · subst hmq
      rw [Function.update_self] at hm
      rcases hlive hm with hold | ⟨hst, hun⟩
      · obtain ⟨j, hj, hlt⟩ := hR _ hold
        unfold startAdd
        split_ifs with h1 h2
        · exact ⟨s.sr.starts, by simp, by simp⟩
        · exact ⟨j, hj, by simp; omega⟩
        · exact ⟨j, hj, hlt⟩
      · unfold startAdd
        rw [ite_eq_left hst, ite_eq_left hun]
        exact ⟨s.sr.starts, by simp, by simp⟩
    · rw [Function.update_of_ne hmq] at hm
      obtain ⟨j, hj, hlt⟩ := hR m hm
      unfold startAdd
      split_ifs with h1 h2
      · exact ⟨j, by simp [Function.update_of_ne hmq, hj], by simp; omega⟩
      · exact ⟨j, hj, by simp; omega⟩
      · exact ⟨j, hj, hlt⟩
  refine ⟨hrec, fun i n hG => ?_⟩
  obtain ⟨hi, hR, huniq⟩ := hG
  refine ⟨lt_of_lt_of_le hi hstarts, hrec hR, fun m hm hidx => ?_⟩
  rw [hhon] at hm
  rw [hsr] at hidx
  by_cases hmq : m = q.handle
  · subst hmq
    rw [Function.update_self] at hm
    rcases hlive hm with hold | ⟨hst, hun⟩
    · refine huniq _ hold ?_
      unfold startAdd at hidx
      split_ifs at hidx with h1 h2
      · simp at hidx
        omega
      · exact hidx
      · exact hidx
    · unfold startAdd at hidx
      rw [ite_eq_left hst, ite_eq_left hun] at hidx
      simp at hidx
      omega
  · rw [Function.update_of_ne hmq] at hm
    refine huniq m hm ?_
    unfold startAdd at hidx
    split_ifs at hidx with h1 h2
    · simpa [Function.update_of_ne hmq] using hidx
    · exact hidx
    · exact hidx

/-- **One step of the game with the list keeps both invariants.** -/
theorem logImpl_step_guess (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s),
      (RecInv S s → RecInv S w.2) ∧ ∀ i n, GuessInv S i n s → GuessInv S i n w.2 := by
  intro w hw
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  have hy1 : y.1 ∈ support ((realImpl S h lpk lsk t).run s.hon) :=
    mem_support_of_mem_support_simulateQ_run _ _ s.log hy
  -- a step that leaves every ceremony and the record as they are
  have same : ∀ s' : LogState S, s'.hon.cer = s.hon.cer → s'.sr = s.sr →
      (RecInv S s → RecInv S s') ∧ ∀ i n, GuessInv S i n s → GuessInv S i n s' := by
    intro s' hc hs
    have hrec : RecInv S s → RecInv S s' := by
      intro hR m hm
      rw [hc] at hm
      rw [hs]
      exact hR m hm
    refine ⟨hrec, fun i n hG => ⟨by rw [hs]; exact hG.1, hrec hG.2.1, fun m hm hidx => ?_⟩⟩
    rw [hc] at hm
    rw [hs] at hidx
    exact hG.2.2 m hm hidx
  rcases t with w' | q | ⟨n', q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run s.hon =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, s.hon) := rfl
    rw [e] at hy1
    obtain ⟨u, -, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    rw [support_pure, Set.mem_singleton_iff] at hy1
    refine same _ ?_ rfl
    change y.1.2.cer = s.hon.cer
    rw [hy1]
  · rw [realImpl_apply_cer] at hy1
    obtain ⟨ac, hac, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    erw [support_pure, Set.mem_singleton_iff] at hy1
    refine guess_cer_step S s q ac.2 (cerStep_live S h lpk lsk q _ ac hac) _ ?_ rfl
    change y.1.2.cer = _
    rw [hy1]
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n', q)))).run s.hon =
        signStep S h n' q s.hon := rfl
    rw [e] at hy1
    refine same _ ?_ rfl
    change y.1.2.cer = s.hon.cer
    exact signStep_cer S h n' q s.hon hy1

/-- **A run of the game with the list keeps the numbers of the ceremonies.** -/
theorem log_run_recInv (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hs : RecInv S s) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s), RecInv S z.2 :=
  fun z hz => run_keeps_rel (logImpl S h lpk lsk) (fun a b : LogState S => RecInv S a → RecInv S b)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx))
    (fun t s w hw => (logImpl_step_guess S h lpk lsk t s w hw).1) oa s z hz hs

/-- **A run that stops keeps the numbers of the ceremonies.** -/
theorem log_runUntil_recInv (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hs : RecInv S s) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) stop oa s), RecInv S z.2 :=
  fun z hz => runUntil_keeps_rel (logImpl S h lpk lsk) stop
    (fun a b : LogState S => RecInv S a → RecInv S b)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx))
    (fun t s w hw => (logImpl_step_guess S h lpk lsk t s w hw).1) oa s z hz hs

/-- **A run of the game with the list keeps the guessed number at its handle.** -/
theorem log_run_guessInv (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hs : GuessInv S i n s) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s), GuessInv S i n z.2 :=
  fun z hz => run_keeps_rel (logImpl S h lpk lsk)
    (fun a b : LogState S => GuessInv S i n a → GuessInv S i n b)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx))
    (fun t s w hw => (logImpl_step_guess S h lpk lsk t s w hw).2 i n) oa s z hz hs

/-- **A run that stops keeps the guessed number at its handle.** -/
theorem log_runUntil_guessInv (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hs : GuessInv S i n s) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) stop oa s), GuessInv S i n z.2 :=
  fun z hz => runUntil_keeps_rel (logImpl S h lpk lsk) stop
    (fun a b : LogState S => GuessInv S i n a → GuessInv S i n b)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx))
    (fun t s w hw => (logImpl_step_guess S h lpk lsk t s w hw).2 i n) oa s z hz hs

/-- A map on the state of one ceremony that keeps how far it has come keeps both
invariants: they read only whether a ceremony is started and not at a fault. -/
theorem cerLive_of_rank {a b : CerState S} (hab : cerRank S a = cerRank S b) :
    cerLive S a = cerLive S b := by
  cases a <;> cases b <;> simp [cerRank] at hab <;> rfl

theorem guessInv_mapLog (i n m₀ : ℕ) (φ : CerState S → CerState S)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs) (s : LogState S)
    (hs : GuessInv S i n s) : GuessInv S i n (mapLog S m₀ φ s) := by
  have hlive : ∀ m, cerLive S ((mapLog S m₀ φ s).hon.cer m) = cerLive S (s.hon.cer m) :=
    fun m => cerLive_of_rank S (mapCer_rank S m₀ φ hrank s.hon m)
  obtain ⟨hi, hR, huniq⟩ := hs
  refine ⟨hi, fun m hm => ?_, fun m hm hidx => ?_⟩
  · rw [hlive] at hm
    exact hR m hm
  · rw [hlive] at hm
    exact huniq m hm hidx

/-- **The state after the start query of number `i`.** If the ceremony `n` was not started,
the count of the start queries was `i` and every ceremony had its number, then after the
start step the guessed number belongs to the handle `n` alone. -/
theorem afterStart_guessInv (h : Party) (lpk : S.PK) (n : ℕ) (cid : B32) (group : S.Group)
    (lpks : Party → S.PK) (s0 : LogState S) (hidle : s0.hon.cer n = CerState.idle)
    (hR : RecInv S s0) (ctx : B64) (k r c : B32) (l : HLog S) :
    GuessInv S s0.sr.starts n (afterStartState S h lpk n cid group lpks s0 ctx k r c l) := by
  have hsr : (afterStartState S h lpk n cid group lpks s0 ctx k r c l).sr =
      ⟨Function.update s0.sr.idx n (some s0.sr.starts), s0.sr.starts + 1⟩ := by
    change startAdd S s0.sr (.start n cid group lpks) (s0.hon.cer n) = _
    rw [hidle]
    rfl
  have hcer : (afterStartState S h lpk n cid group lpks s0 ctx k r c l).hon.cer =
      Function.update s0.hon.cer n (.sent1 (Function.update lpks h lpk) ctx k r c) := by
    unfold afterStartState
    rw [logAfter_hon]
  refine ⟨by rw [hsr]; simp, fun m hm => ?_, fun m hm hidx => ?_⟩
  · rw [hsr]
    rw [hcer] at hm
    by_cases hmn : m = n
    · subst hmn
      exact ⟨s0.sr.starts, by simp, by simp⟩
    · rw [Function.update_of_ne hmn] at hm
      obtain ⟨j, hj, hlt⟩ := hR m hm
      exact ⟨j, by simp [Function.update_of_ne hmn, hj], by simp; omega⟩
  · by_contra hmn
    rw [hcer, Function.update_of_ne hmn] at hm
    rw [hsr] at hidx
    obtain ⟨j, hj, hlt⟩ := hR m hm
    simp [Function.update_of_ne hmn, hj] at hidx
    omega

/-- **A win with the guessed number names the guessed ceremony.** From a stopped run in which
the guessed number `i` belongs to the handle `n` alone, the rest of the game ends with a
forgery whose ceremony has the number `i` only when the adversary named `n`. -/
theorem logTail_guess (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ) (z : LogStop S)
    (hz : GuessInv S i n z.2) :
    ∀ a ∈ support (logTail S h lpk lsk z), a.1 = true → resIdx S a = i → a.2.1 = n := by
  intro a ha htrue hidx
  unfold logTail at ha
  obtain ⟨y, hy, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  have hy' : GuessInv S i n y.2 := by
    obtain ⟨st, s⟩ := z
    rcases st with out | ⟨t, k⟩
    · change y ∈ support (pure (out, s) : OracleComp (World S) _) at hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      exact hz
    · exact log_run_guessInv S h lpk lsk i n _ s hz y hy
  have hlive := (logEnd_win_live S h y a ha).2.2 htrue
  unfold logEnd at ha
  obtain ⟨w, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  rw [support_pure, Set.mem_singleton_iff] at ha
  rw [ha] at hidx ⊢
  change (y.2.sr.idx y.1.1).getD 0 = i at hidx
  change y.1.1 = n
  obtain ⟨j, hj, -⟩ := hy'.2.1 _ hlive
  rw [hj] at hidx
  have hji : j = i := hidx
  rw [hji] at hj
  exact hy'.2.2 _ hlive hj

end Group101Proof
