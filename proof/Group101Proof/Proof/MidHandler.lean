import Group101Proof.Proof.RhoFrame

/-!
# The handler in the middle: the reduction read on the one joined table

`Proof/Plan.md`, sections 11.1 and 12. The last game and the ideal game of the reduction are
compared through one handler on a smaller state, onto which each side is mapped by a
function. This file names it.

* `MidState`: a state of the reduction without its lists, the sessions under the key of the
  guessed ceremony, and the one joined table.
* `midImpl`: the answers after the guess and away from the cuts. A query that does not belong
  to the guessed ceremony is answered as the honest party answers it, with the table; a
  ceremony query of the guessed ceremony is refused; a signing query under its key goes to
  `signImpl` on the key of the ideal game once the phase is `done`.
* `midLive`: the queries of the guessed ceremony that are answered other than by a refusal.
  They are the cuts.
* `redMid`, `logMid`: the two maps onto the middle state, with `capStarts`, `eraseN` and
  `phaseOf`.
* `MidInv`, `midImpl_keeps`: what holds of the middle state between two cuts.
* Three general tools: `runUntil_projJ` (a run seen through a map, with the invariant read on
  the image), `runnerOf` and `runnerOf_runUntil` (a stage of the reduction as one handler over
  coins), `tabOf_runUntil` (a run that stops, joined with the table).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'}
  {σ κ α : Type}

/-- **A run that stops, seen through a map on its state, with the invariant read on the
image.** As `runUntil_proj`, for a rule for stopping and an invariant that are functions of
the mapped state; then it is enough that the steps of `core` keep the invariant. -/
theorem runUntil_projJ (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (core : QueryImpl spec (StateT κ (OracleComp spec'))) (p : σ → κ)
    (stopc : ι → κ → Bool) (J : κ → Prop)
    (hstep : ∀ t s, J (p s) → ¬ stopc t (p s) = true →
      (fun w : spec.Range t × σ => (w.1, p w.2)) <$> (impl t).run s = (core t).run (p s))
    (hJ : ∀ t k, J k → ¬ stopc t k = true → ∀ w ∈ support ((core t).run k), J w.2)
    (oa : OracleComp spec α) (s : σ) (hs : J (p s)) :
    (fun z : Stopped spec α × σ => (z.1, p z.2)) <$>
        runUntil impl (fun t s => stopc t (p s)) oa s =
      runUntil core stopc oa (p s) := by
  refine runUntil_proj impl core p (fun t s => stopc t (p s)) stopc (fun s => J (p s))
    (fun _ _ _ => rfl) hstep (fun t s hs hst w hw => ?_) oa s hs
  refine hJ t (p s) hs hst (w.1, p w.2) ?_
  rw [← hstep t s hs hst, support_map]
  exact ⟨w, hw, rfl⟩

end Generic

variable (S : Scheme)

/-! ## A run that stops, joined with the table -/

section Tab

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **A run that stops against the joined handler is the run that stops, then with the
table.** It is `tabOf_run` for `runUntil`. -/
theorem tabOf_runUntil (impl : QueryImpl spec (StateT σ (OracleComp (World S))))
    (stop : ι → σ → Bool) {α : Type} (oa : OracleComp spec α) (st : σ) (c : WCache S) :
    runUntil (tabOf S impl) (fun t x => stop t x.1) oa (st, c) =
      (fun p : (Stopped spec α × σ) × WCache S => (p.1.1, (p.1.2, p.2))) <$>
        worldRun S (runUntil impl stop oa st) c := by
  induction oa using OracleComp.inductionOn generalizing st c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind]
    by_cases hst : stop t st = true
    · rw [ite_eq_left hst, ite_eq_left hst]
      rfl
    · rw [ite_eq_right hst, ite_eq_right hst, tabOf_step, worldRun_bind, bind_map_left,
        map_bind]
      exact bind_congr fun p => ih p.1.1 p.1.2 p.2

end Tab

/-! ## A stage of the reduction as one handler over coins -/

section Runner

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X Z : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  (ρ : (α : Type) → m α → X → ProbComp (α × X)) {zOf : X → Z}
  {cacheOf : X → S.roSpec.QueryCache}
  {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **A handler of the reduction, run down to coins**: the state is the handler's state, the
reduction's table and the state of the runner `ρ`. -/
def runnerOf (impl : QueryImpl spec (StateT σ (StateT (RedTable S) m))) :
    QueryImpl spec (StateT (σ × RedTable S × X) ProbComp) where
  toFun t := fun y =>
    (fun z : ((spec.Range t × σ) × RedTable S) × X => (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
      ρ _ (((impl t).run y.1).run y.2.1) y.2.2

omit [Monad m] [LawfulMonad m] in
/-- One step of that handler. -/
theorem runnerOf_step (impl : QueryImpl spec (StateT σ (StateT (RedTable S) m))) (t : ι)
    (s : σ) (T : RedTable S) (x : X) :
    ((runnerOf S ρ impl) t).run (s, T, x) =
      (fun z : ((spec.Range t × σ) × RedTable S) × X => (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
        ρ _ (((impl t).run s).run T) x := rfl

variable {ρ}

omit [LawfulMonad m] in
/-- **A run of the reduction that stops, run down to coins, is the run of the one handler
that stops.** -/
theorem runnerOf_runUntil (hρ : RunOK S lf ρ zOf cacheOf)
    (impl : QueryImpl spec (StateT σ (StateT (RedTable S) m))) (stop : ι → σ → Bool)
    {α : Type} (oa : OracleComp spec α) (s : σ) (T : RedTable S) (x : X) :
    runUntil (runnerOf S ρ impl) (fun t y => stop t y.1) oa (s, T, x) =
      (fun z : ((Stopped spec α × σ) × RedTable S) × X => (z.1.1.1, (z.1.1.2, z.1.2, z.2))) <$>
        ρ _ ((runUntil impl stop oa s).run T) x := by
  induction oa using OracleComp.inductionOn generalizing s T x with
  | pure a =>
    rw [runUntil_pure, runUntil_pure]
    change _ = _ <$> ρ _ (pure (((Sum.inl a : Stopped spec α), s), T)) x
    rw [hρ.pure_run, map_pure]
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst]
      change _ = _ <$> ρ _ (pure (((Sum.inr ⟨t, k⟩ : Stopped spec α), s), T)) x
      rw [hρ.pure_run, map_pure]
    · rw [ite_eq_right hst, ite_eq_right hst, StateT.run_bind, hρ.bind_run, map_bind,
        runnerOf_step, bind_map_left]
      exact bind_congr fun y => ih y.1.1.1 y.1.1.2 y.1.2 y.2

end Runner

/-! ## The middle state and the handler -/

/-- **The state in the middle**: a state of the reduction (its lists are not in it), the
sessions under the key of the guessed ceremony, and the one joined table. -/
abbrev MidState : Type := RedState S × (SignState S × WCache S)

/-- Whether the guessed start query has not come. -/
def Phase.isEarly : Phase S → Bool
  | .early => true
  | _ => false

/-- **The cuts**: the queries of the ceremony `n` that are answered other than by a refusal
in the phase `ph`. -/
def midLive (n : ℕ) : (World S + honestSpec S).Domain → Phase S → Bool
  | .inr (.inl (.round2 m _)), .sent1 .. => decide (m = n)
  | .inr (.inl (.round3 m _)), .sent2 .. => decide (m = n)
  | .inr (.inl (.round4 m _)), .sent3 .. => decide (m = n)
  | .inr (.inl (.round5 m _ _)), .sent4 .. => decide (m = n)
  | _, _ => false

/-- **The handler in the middle.** `n` is the handle of the guessed ceremony and `key` the
key of the ideal game. -/
def midImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (key : SigningKey S) :
    QueryImpl (World S + honestSpec S) (StateT (MidState S) ProbComp) where
  toFun
    | .inl w => fun m =>
      (fun y : (World S).Range w × WCache S => (y.1, (m.1, (m.2.1, y.2)))) <$>
        worldRun S (liftM ((World S).query w) : OracleComp (World S) _) m.2.2
    | .inr (.inl q) => fun m =>
      if q.handle = n then
        pure (q.refuse, (({ m.1 with ph := m.1.ph.afterRefusal } : RedState S), m.2))
      else
        (fun y : (CerQuery.Out S q × CerState S) × WCache S =>
            (y.1.1, (({ m.1 with hon := { m.1.hon with
              cer := Function.update m.1.hon.cer q.handle y.1.2 } } : RedState S),
              (m.2.1, y.2)))) <$>
          worldRun S (cerStep S h lpk lsk q (m.1.hon.cer q.handle)) m.2.2
    | .inr (.inr (k, q)) => fun m =>
      if k = n then
        if m.1.ph.isDone = true then
          (fun y : (SignQuery.Out S q × SignState S) × WCache S =>
              (y.1.1, (m.1, (y.1.2, y.2)))) <$>
            worldRun S (liftS S ((signImpl S h key q).run m.2.1)) m.2.2
        else pure (q.refuse, m)
      else
        (fun y : (SignQuery.Out S q × HonestState S) × WCache S =>
            (y.1.1, (({ m.1 with hon := y.1.2 } : RedState S), (m.2.1, y.2)))) <$>
          worldRun S (signStep S h k q m.1.hon) m.2.2

section Steps

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (key : SigningKey S)

/-- A query to an oracle of the world, in the middle. -/
theorem midImpl_world (w : (World S).Domain) (m : MidState S) :
    (midImpl S h lpk lsk n key (Sum.inl w)).run m =
      (fun y : (World S).Range w × WCache S => (y.1, (m.1, (m.2.1, y.2)))) <$>
        worldRun S (liftM ((World S).query w) : OracleComp (World S) _) m.2.2 := rfl

/-- A ceremony query of the guessed ceremony, in the middle: a refusal. -/
theorem midImpl_cer_self (q : CerQuery S) (m : MidState S) (hq : q.handle = n) :
    (midImpl S h lpk lsk n key (Sum.inr (Sum.inl q))).run m =
      pure (q.refuse, (({ m.1 with ph := m.1.ph.afterRefusal } : RedState S), m.2)) :=
  ite_eq_left hq

/-- A ceremony query of another ceremony, in the middle: the honest party's step. -/
theorem midImpl_cer_other (q : CerQuery S) (m : MidState S) (hq : ¬ q.handle = n) :
    (midImpl S h lpk lsk n key (Sum.inr (Sum.inl q))).run m =
      (fun y : (CerQuery.Out S q × CerState S) × WCache S =>
          (y.1.1, (({ m.1 with hon := { m.1.hon with
            cer := Function.update m.1.hon.cer q.handle y.1.2 } } : RedState S),
            (m.2.1, y.2)))) <$>
        worldRun S (cerStep S h lpk lsk q (m.1.hon.cer q.handle)) m.2.2 :=
  ite_eq_right hq

/-- A signing query under the key of the guessed ceremony once it is finished, in the
middle: the signing oracle on the key of the ideal game. -/
theorem midImpl_sign_done (q : SignQuery S) (m : MidState S) (hd : m.1.ph.isDone = true) :
    (midImpl S h lpk lsk n key (Sum.inr (Sum.inr (n, q)))).run m =
      (fun y : (SignQuery.Out S q × SignState S) × WCache S =>
          (y.1.1, (m.1, (y.1.2, y.2)))) <$>
        worldRun S (liftS S ((signImpl S h key q).run m.2.1)) m.2.2 :=
  (ite_eq_left rfl).trans (ite_eq_left hd)

/-- A signing query under the key of the guessed ceremony before it is finished, in the
middle: a refusal. -/
theorem midImpl_sign_wait (q : SignQuery S) (m : MidState S) (hd : ¬ m.1.ph.isDone = true) :
    (midImpl S h lpk lsk n key (Sum.inr (Sum.inr (n, q)))).run m = pure (q.refuse, m) :=
  (ite_eq_left rfl).trans (ite_eq_right hd)

/-- A signing query under another key, in the middle: the honest party's step. -/
theorem midImpl_sign_other (k : ℕ) (q : SignQuery S) (m : MidState S) (hk : ¬ k = n) :
    (midImpl S h lpk lsk n key (Sum.inr (Sum.inr (k, q)))).run m =
      (fun y : (SignQuery.Out S q × HonestState S) × WCache S =>
          (y.1.1, (({ m.1 with hon := y.1.2 } : RedState S), (m.2.1, y.2)))) <$>
        worldRun S (signStep S h k q m.1.hon) m.2.2 :=
  ite_eq_right hk

end Steps

/-! ## The two maps onto the middle state -/

/-- The reduction's state with its count of start queries cut off above the guessed number:
after the guess the count is not read. -/
def capStarts (i : ℕ) (s : RedState S) : RedState S := { s with starts := min s.starts (i + 1) }

/-- **The reduction's side, mapped onto the middle state**: its state with the count cut off,
the sessions the runner holds, and the two tables joined. -/
def redMid {X : Type} (zOf : X → SignState S) (cacheOf : X → S.roSpec.QueryCache) (i : ℕ)
    (y : RedState S × RedTable S × X) : MidState S :=
  (capStarts S i y.1, (zOf y.2.2, joinTab S (cacheOf y.2.2) y.2.1))

/-- A state of the honest party's ceremony, read as a phase of the reduction. -/
def phaseOf : CerState S → Phase S
  | .idle => .early
  | .sent1 lpks ctx _ _ c => .sent1 lpks ctx c
  | .sent2 lpks ctx _ r c => .sent2 lpks ctx r c
  | .sent3 lpks ctx c r o => .sent3 lpks ctx c r o.d
  | .sent4 lpks tr o s => .sent4 lpks tr o.t s
  | .done .. => .done
  | .failed => .failed

/-- The honest party's state with the ceremony `n` put aside: not started, and no session
under its key. It is what the reduction holds of the guessed ceremony in the honest party's
own state. -/
def eraseN (n : ℕ) (st : HonestState S) : HonestState S :=
  ⟨Function.update st.cer n .idle, Function.update st.sign n (SignState.init S)⟩

/-- **The side of the game with the list, mapped onto the middle state**: the guessed
ceremony is put aside and read as a phase, and the sessions under its key are the sessions
of the middle state. -/
def logMid (n i : ℕ) (y : LogState S × WCache S) : MidState S :=
  (⟨eraseN S n y.1.hon, i + 1, some n, phaseOf S (y.1.hon.cer n)⟩, (y.1.hon.sign n, y.2))

/-! ## What holds of the middle state between two cuts -/

/-- **The invariant between two cuts.** The count is cut off, the guessed handle is `n`, the
honest party's own state of the ceremony `n` is not started, the phase is `ph₀` or the fault
that follows a refusal, it is not `early`, and, when `dn = false`, it is not `done`. -/
def MidInv (n i : ℕ) (dn : Bool) (ph₀ : Phase S) (m : MidState S) : Prop :=
  m.1.starts = i + 1 ∧ m.1.chosen = some n ∧ m.1.hon.cer n = .idle ∧
    (m.1.ph = ph₀ ∨ m.1.ph = ph₀.afterRefusal) ∧ m.1.ph.isEarly = false ∧
    (dn = false → m.1.ph.isDone = false)

theorem afterRefusal_idem (ph : Phase S) : ph.afterRefusal.afterRefusal = ph.afterRefusal := by
  cases ph <;> rfl

theorem afterRefusal_isDone (ph : Phase S) : ph.afterRefusal.isDone = ph.isDone := by
  cases ph <;> rfl

theorem afterRefusal_isEarly (ph : Phase S) : ph.afterRefusal.isEarly = ph.isEarly := by
  cases ph <;> rfl

/-- After a refusal no query of the guessed ceremony is live, unless the ceremony is
finished or not started, where none is live either. -/
theorem midLive_afterRefusal (n : ℕ) (t : (World S + honestSpec S).Domain) (ph : Phase S) :
    midLive S n t ph.afterRefusal = false := by
  rcases t with w | q | sq
  · cases ph <;> rfl
  · cases q <;> cases ph <;> rfl
  · cases ph <;> rfl

/-- **Every answer of the handler in the middle keeps the invariant.** -/
theorem midImpl_keeps (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (key : SigningKey S)
    (i : ℕ) (dn : Bool) (ph₀ : Phase S) (t : (World S + honestSpec S).Domain)
    (m : MidState S) (hm : MidInv S n i dn ph₀ m) :
    ∀ w ∈ support ((midImpl S h lpk lsk n key t).run m), MidInv S n i dn ph₀ w.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  intro w hw
  rcases t with w' | q | ⟨k, q⟩
  · change w ∈ support (_ <$> worldRun S _ m.2.2) at hw
    rw [support_map] at hw
    obtain ⟨y, -, rfl⟩ := hw
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · by_cases hq : q.handle = n
    · change w ∈ support (if q.handle = n then _ else _) at hw
      rw [ite_eq_left hq, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      refine ⟨h1, h2, h3, ?_, ?_, fun hd => ?_⟩
      · change m.1.ph.afterRefusal = ph₀ ∨ m.1.ph.afterRefusal = ph₀.afterRefusal
        rcases h4 with e | e
        · exact Or.inr (congrArg (Phase.afterRefusal S) e)
        · exact Or.inr ((congrArg (Phase.afterRefusal S) e).trans (afterRefusal_idem S ph₀))
      · exact (afterRefusal_isEarly S m.1.ph).trans h5
      · exact (afterRefusal_isDone S m.1.ph).trans (h6 hd)
    · change w ∈ support (if q.handle = n then _ else _) at hw
      rw [ite_eq_right hq, support_map] at hw
      obtain ⟨y, -, rfl⟩ := hw
      have hn : n ≠ q.handle := fun e => hq e.symm
      refine ⟨h1, h2, ?_, h4, h5, h6⟩
      change Function.update m.1.hon.cer q.handle y.1.2 n = .idle
      rw [Function.update_of_ne hn]
      exact h3
  · by_cases hk : k = n
    · change w ∈ support (if k = n then _ else _) at hw
      rw [ite_eq_left hk] at hw
      by_cases hd : m.1.ph.isDone = true
      · rw [ite_eq_left hd, support_map] at hw
        obtain ⟨y, -, rfl⟩ := hw
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      · rw [ite_eq_right hd, support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    · change w ∈ support (if k = n then _ else _) at hw
      rw [ite_eq_right hk, support_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      have hy1 : y.1 ∈ support (signStep S h k q m.1.hon) :=
        mem_support_of_mem_support_simulateQ_run _ _ m.2.2 hy
      refine ⟨h1, h2, ?_, h4, h5, h6⟩
      change y.1.2.cer n = .idle
      rw [signStep_cer S h k q m.1.hon hy1]
      exact h3

end Group101Proof
