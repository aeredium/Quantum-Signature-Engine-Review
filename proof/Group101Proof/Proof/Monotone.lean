import Group101Proof.Proof.CeremonyReduced

/-!
# The two bad events stay once they hold

`Proof/Plan.md`, section 10, step 1. The last game is compared with the ideal game outside the
two bad events read on the list (`LogCollision`, `LogOpened`). The comparison is an argument of
the kind "the same until a bad event": a run that leaves the common path does so at a moment at
which a bad event holds, and it must still hold at the end, where the win is read. So the
events must be kept by every step of the game.

* `LogLe s s'`: the list and the recorded commitments of `s` are among those of `s'`.
* `LogBad s`: one of the two events holds in `s`. `logBad_mono`: it is kept along `LogLe`.
* `logImpl_step_le`: one step of the game with the list only adds to the list and to the
  recorded commitments. `log_run_le`, `log_runUntil_le`, `log_resume_le`, `log_runOn_le`,
  `logEnd_le`, `logTail_le`: so does every run, cut or not, and the end of the game.
* `log_run_bad`, `logTail_bad`: a bad event that holds stays to the end.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}

/-- **A relation kept by every step is kept by every run.** -/
theorem run_keeps_rel (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (le : σ → σ → Prop)
    (hrefl : ∀ s, le s s) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s), le s w.2)
    (oa : OracleComp spec α) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), le s z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : OracleComp spec' (α × σ)) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hrefl s
  | query_bind t k ih =>
    intro z hz
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact htrans _ _ _ (hstep t s w hw) (ih w.1 w.2 z hz)

/-- **A relation kept by every step is kept by every run that stops.** -/
theorem runUntil_keeps_rel (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (stop : ι → σ → Bool) (le : σ → σ → Prop)
    (hrefl : ∀ s, le s s) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s), le s w.2)
    (oa : OracleComp spec α) (s : σ) :
    ∀ z ∈ support (runUntil impl stop oa s), le s z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hrefl s
  | query_bind t k ih =>
    intro z hz
    rw [runUntil_query_bind] at hz
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hrefl s
    · rw [ite_eq_right hs] at hz
      obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact htrans _ _ _ (hstep t s w hw) (ih w.1 w.2 z hz)

end Generic

variable (S : Scheme)

/-! ## The two events along a list that grows -/

/-- A collision on a list is a collision on every list that holds its entries. -/
theorem logCollision_mono {l l' : HLog S} (hl : ∀ e ∈ l, e ∈ l') (h : LogCollision S l) :
    LogCollision S l' := by
  obtain ⟨e₁, h₁, e₂, h₂, hne, v, hv₁, hv₂⟩ := h
  exact ⟨e₁, hl e₁ h₁, e₂, hl e₂ h₂, hne, v, hv₁, hv₂⟩

/-- A late opening stays one when the list and the recorded commitments grow. -/
theorem logOpened_mono {vals vals' : List (B32 × HLog S)} {l l' : HLog S}
    (hv : ∀ e ∈ vals, e ∈ vals') (hl : ∀ x ∈ l, x ∈ l') (h : LogOpened S vals l) :
    LogOpened S vals' l' := by
  obtain ⟨e, he, x, hx, hnot, hval⟩ := h
  exact ⟨e, hv e he, x, hl x hx, hnot, hval⟩

/-- **The state only grows**: the list and the recorded commitments of `s` are among those of
`s'`. -/
def LogLe (s s' : LogState S) : Prop :=
  (∀ e ∈ s.log, e ∈ s'.log) ∧ ∀ e ∈ s.vals, e ∈ s'.vals

theorem logLe_refl (s : LogState S) : LogLe S s s := ⟨fun _ h => h, fun _ h => h⟩

theorem logLe_trans (a b c : LogState S) (hab : LogLe S a b) (hbc : LogLe S b c) :
    LogLe S a c :=
  ⟨fun e h => hbc.1 e (hab.1 e h), fun e h => hbc.2 e (hab.2 e h)⟩

/-- **One of the two bad events holds.** -/
def LogBad (s : LogState S) : Prop :=
  LogCollision S s.log ∨ LogOpened S s.vals s.log

/-- **A bad event that holds stays when the state grows.** -/
theorem logBad_mono {s s' : LogState S} (hle : LogLe S s s') (h : LogBad S s) : LogBad S s' := by
  rcases h with h | h
  · exact Or.inl (logCollision_mono S hle.1 h)
  · exact Or.inr (logOpened_mono S hle.2 hle.1 h)

/-- A win is a run in which no bad event holds at the end. -/
theorem resWin_not_bad {a : LogRes S} (h : resWin S a) : ¬ LogBad S a.2.2 := by
  rintro (hb | hb)
  · exact h.2.1 hb
  · exact h.2.2 hb

/-- A map on the state of one ceremony leaves the list and the recorded commitments. -/
theorem logLe_mapLog (n : ℕ) (φ : CerState S → CerState S) (s : LogState S) :
    LogLe S s (mapLog S n φ s) ∧ LogLe S (mapLog S n φ s) s :=
  ⟨⟨fun _ h => h, fun _ h => h⟩, ⟨fun _ h => h, fun _ h => h⟩⟩

/-! ## One step only adds -/

/-- Writing an answer to the list keeps what the list held. -/
theorem logPush_mem (h : Party) (t : (World S).Domain) (u : (World S).Range t) (l : HLog S) :
    ∀ e ∈ l, e ∈ logPush S h t u l := by
  intro e he
  rcases t with n | t | q
  · exact he
  · exact he
  · change e ∈ (if logged S h q = true then
      (⟨q, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) :: l else l)
    split_ifs
    · exact List.mem_cons_of_mem _ he
    · exact he

/-- **A program run with the list keeps what the list held.** -/
theorem logW_run_mem (h : Party) {α : Type} (x : OracleComp (World S) α) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h) x).run l), ∀ e ∈ l, e ∈ w.2 := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a =>
    intro w hw
    change w ∈ support (pure (a, l) : OracleComp (World S) _) at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact fun _ he => he
  | query_bind t k ih =>
    intro w hw e he
    rw [simulateQ_run_query_bind, logW_apply, bind_assoc] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [pure_bind] at hw
    exact ih u _ w hw e (logPush_mem S h t u l e he)

/-- Recording the commitments of a step keeps those recorded before. -/
theorem logVals_mem (h : Party) (l : HLog S) (vals : List (B32 × HLog S)) (q : CerQuery S)
    (a b : ℕ) : ∀ e ∈ vals, e ∈ logVals S h l vals q a b := by
  intro e he
  cases q <;> simp only [logVals] <;> first
    | exact he
    | (split_ifs
       · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
       · exact he)

/-- Bringing the state up to date keeps the recorded commitments. -/
theorem logAfter_vals_mem (h : Party) (t : (World S + honestSpec S).Domain) (s : LogState S)
    (hon' : HonestState S) (l' : HLog S) :
    ∀ e ∈ s.vals, e ∈ (logAfter S h t s hon' l').vals := by
  rcases t with w | q | sq
  · exact fun _ he => he
  · exact logVals_mem S h l' s.vals q _ _
  · exact fun _ he => he

/-- **One step of the game with the list only adds** to the list and to the recorded
commitments. -/
theorem logImpl_step_le (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s), LogLe S s w.2 := by
  intro w hw
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  refine ⟨fun e he => ?_, logAfter_vals_mem S h t s y.1.2 y.2⟩
  change e ∈ (logAfter S h t s y.1.2 y.2).log
  rw [logAfter_log]
  exact logW_run_mem S h _ s.log y hy e he

/-! ## Every run only adds -/

/-- **A run of the game with the list only adds.** -/
theorem log_run_le (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s), LogLe S s z.2 :=
  run_keeps_rel (logImpl S h lpk lsk) (LogLe S) (logLe_refl S) (logLe_trans S)
    (logImpl_step_le S h lpk lsk) oa s

/-- **A run of the game with the list that stops only adds.** -/
theorem log_runUntil_le (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) stop oa s), LogLe S s z.2 :=
  runUntil_keeps_rel (logImpl S h lpk lsk) stop (LogLe S) (logLe_refl S) (logLe_trans S)
    (logImpl_step_le S h lpk lsk) oa s

/-- **A stopped run taken up again only adds.** -/
theorem log_resume_le (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (z : Stopped (World S + honestSpec S) α × LogState S) :
    ∀ y ∈ support (resume (logImpl S h lpk lsk) z), LogLe S z.2 y.2 := by
  obtain ⟨st, s⟩ := z
  rcases st with a | ⟨t, k⟩
  · intro y hy
    change y ∈ support (pure (a, s) : OracleComp (World S) _) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact logLe_refl S s
  · exact log_run_le S h lpk lsk _ s

/-- **A stopped run taken up again until another stop only adds.** -/
theorem log_runOn_le (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (z : Stopped (World S + honestSpec S) α × LogState S) :
    ∀ y ∈ support (runOn (logImpl S h lpk lsk) stop z), LogLe S z.2 y.2 := by
  obtain ⟨st, s⟩ := z
  rcases st with a | ⟨t, k⟩
  · intro y hy
    change y ∈ support (pure (Sum.inl a, s) : OracleComp (World S) _) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact logLe_refl S s
  · exact log_runUntil_le S h lpk lsk stop _ s

/-- **The end of the game only adds.** -/
theorem logEnd_le (h : Party) (z : AdvOut S × LogState S) :
    ∀ a ∈ support (logEnd S h z), LogLe S z.2 a.2.2 := by
  intro a ha
  unfold logEnd at ha
  obtain ⟨w, hw, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  rw [support_pure, Set.mem_singleton_iff] at ha
  rw [ha]
  exact ⟨logW_run_mem S h _ z.2.log w hw, fun _ he => he⟩

/-- **The rest of the game from a stopped run only adds.** -/
theorem logTail_le (h : Party) (lpk : S.PK) (lsk : S.LSK) (z : LogStop S) :
    ∀ a ∈ support (logTail S h lpk lsk z), LogLe S z.2 a.2.2 := by
  intro a ha
  unfold logTail at ha
  obtain ⟨y, hy, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  exact logLe_trans S _ _ _ (log_resume_le S h lpk lsk z y hy) (logEnd_le S h y a ha)

/-! ## A bad event that holds stays to the end -/

/-- **A bad event that holds stays through a run of the game with the list.** -/
theorem log_run_bad (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hb : LogBad S s) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s), LogBad S z.2 :=
  fun z hz => logBad_mono S (log_run_le S h lpk lsk oa s z hz) hb

/-- **A bad event that holds stays through a run that stops.** -/
theorem log_runUntil_bad (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hb : LogBad S s) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) stop oa s), LogBad S z.2 :=
  fun z hz => logBad_mono S (log_runUntil_le S h lpk lsk stop oa s z hz) hb

/-- **A bad event that holds at a cut holds at the end of the game, and the run is not won.** -/
theorem logTail_bad (h : Party) (lpk : S.PK) (lsk : S.LSK) (z : LogStop S)
    (hb : LogBad S z.2) :
    ∀ a ∈ support (logTail S h lpk lsk z), ¬ resWin S a :=
  fun a ha hw => resWin_not_bad S hw (logBad_mono S (logTail_le S h lpk lsk z a ha) hb)

end Group101Proof
