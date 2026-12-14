import Group101Proof.Proof.MidLog

/-!
# Before the guess: both sides are the honest party with the table and a count

`Proof/Plan.md`, section 12. Until the start query of the guessed number, the reduction
answers every query as the honest party does and counts the start queries, and so does the
game with the list. The handler in the middle for this first part is `preImpl`: the honest
party with the one joined table, on a state of the reduction. `preStop i` is the rule of the
first cut: a start query asked when `i` start queries were asked before.

* `red_runUntil_pre`: the reduction's run until that cut, run down to coins and mapped by
  `redPre` (the two tables joined, the lists forgotten), is the run of `preImpl`.
* `log_runUntil_pre`: the run of the game with the list until that cut, with the table and
  mapped by `logPre` (the honest party's state and the count), is the run of `preImpl`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The handler in the middle before the guess**: the honest party with the one table, on
a state of the reduction; a start query is counted. -/
def preImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    QueryImpl (World S + honestSpec S) (StateT (RedState S × WCache S) ProbComp) where
  toFun
    | .inl w => fun m =>
      (fun y : (World S).Range w × WCache S => (y.1, (m.1, y.2))) <$>
        worldRun S (liftM ((World S).query w) : OracleComp (World S) _) m.2
    | .inr (.inl q) => fun m =>
      (fun y : (CerQuery.Out S q × CerState S) × WCache S =>
          (y.1.1, (cerUpd S m.1 q y.1.2, y.2))) <$>
        worldRun S (cerStep S h lpk lsk q (m.1.hon.cer q.handle)) m.2
    | .inr (.inr (k, q)) => fun m =>
      (fun y : (SignQuery.Out S q × HonestState S) × WCache S =>
          (y.1.1, (({ m.1 with hon := y.1.2 } : RedState S), y.2))) <$>
        worldRun S (signStep S h k q m.1.hon) m.2

/-- **The first cut**: a start query asked when `i` start queries were asked before. -/
def preStop (i : ℕ) : (World S + honestSpec S).Domain → RedState S → Bool
  | .inr (.inl (.start ..)), s => decide (s.starts = i)
  | _, _ => false

/-- The reduction's side before the guess, mapped: its state and the two tables joined. -/
def redPre {X : Type} (cacheOf : X → S.roSpec.QueryCache)
    (y : RedState S × RedTable S × X) : RedState S × WCache S :=
  (y.1, joinTab S (cacheOf y.2.2) y.2.1)

/-- The side of the game with the list before the guess, mapped: the honest party's state
and the count of the start queries, as a state of the reduction before its guess. -/
def logPre (y : LogState S × WCache S) : RedState S × WCache S :=
  (⟨y.1.hon, y.1.sr.starts, none, .early⟩, y.2)

/-- What a query adds to the count of the start queries. -/
def startDelta : (World S + honestSpec S).Domain → ℕ
  | .inr (.inl (.start ..)) => 1
  | _ => 0

theorem preStop_cer (i : ℕ) (q : CerQuery S) (s : RedState S)
    (hst : ¬ preStop S i (Sum.inr (Sum.inl q)) s = true) :
    ¬ (cerIsStart S q = true ∧ s.starts = i) := by
  rintro ⟨h1, h2⟩
  cases q <;> first
    | exact hst (decide_eq_true h2)
    | cases h1

/-- The rule of the first cut is the rule `stopStart` of the game with the list. -/
theorem stopStart_eq_preStop (i : ℕ) (t : (World S + honestSpec S).Domain) (ls : LogState S)
    (c : WCache S) : stopStart S i t ls = preStop S i t (logPre S (ls, c)).1 := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> rfl
  · rfl

section Runner

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X Z : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  {ρ : (α : Type) → m α → X → ProbComp (α × X)} {zOf : X → Z}
  {cacheOf : X → S.roSpec.QueryCache}
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

variable {fwd h lpk lsk i rho th}

/-- **One answer of the reduction before the guess, mapped, is the honest party's step with
the joined table and the count.** -/
theorem red_step_pre (hρ : RunOK S lf ρ zOf cacheOf) (t : (World S + honestSpec S).Domain)
    (s : RedState S) (T : RedTable S) (x : X) (hch : s.chosen = none)
    (hst : ¬ preStop S i t s = true) :
    (fun w : (World S + honestSpec S).Range t × (RedState S × RedTable S × X) =>
        (w.1, redPre S cacheOf w.2)) <$>
        ((runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th)) t).run (s, T, x) =
      (preImpl S h lpk lsk t).run (redPre S cacheOf (s, T, x)) := by
  rw [runnerOf_step, Functor.map_map]
  rcases t with w | q | ⟨k, q⟩
  · have hB := redImpl_world_tracks S fwd h lpk lsk i rho th hρ w s T x
    refine (map_of_eq_map hB (fun u => (u.1.1, (u.1.2, u.2.2)))).trans ?_
    exact Functor.map_map _ _ _
  · have hsp : s.special q.handle = false := by
      unfold RedState.special
      rw [hch]
      rfl
    have hng : ¬ (cerIsStart S q = true ∧ s.starts = i ∧
        cerIsIdle S (s.hon.cer q.handle) = true) := fun hh =>
      preStop_cer S i q s hst ⟨hh.1, hh.2.1⟩
    have hB := redCer_other_tracks S h lpk lsk i rho th hρ q s hsp hng T x
    refine (map_of_eq_map hB (fun u => (u.1.1, (u.1.2, u.2.2)))).trans ?_
    exact Functor.map_map _ _ _
  · have hnf : ¬ (decide (s.chosen = some k) && s.ph.isDone) = true := by
      rw [hch]
      simp
    have hB := redImpl_sign_tracks S fwd h lpk lsk i rho th hρ k q s hnf T x
    refine (map_of_eq_map hB (fun u => (u.1.1, (u.1.2, u.2.2)))).trans ?_
    exact Functor.map_map _ _ _

omit [LawfulMonad m] in
/-- Every step of the handler before the guess leaves the guess unmade. -/
theorem preImpl_keeps (t : (World S + honestSpec S).Domain) (k : RedState S × WCache S)
    (hk : k.1.chosen = none) :
    ∀ w ∈ support ((preImpl S h lpk lsk t).run k), w.2.1.chosen = none := by
  intro w hw
  rcases t with w' | q | ⟨k', q⟩ <;>
  · change w ∈ support (_ <$> worldRun S _ k.2) at hw
    rw [support_map] at hw
    obtain ⟨y, -, rfl⟩ := hw
    exact hk

/-- **The reduction's run until the first cut, mapped, is the run of the honest party with
the joined table and the count.** -/
theorem red_runUntil_pre (hρ : RunOK S lf ρ zOf cacheOf) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : RedState S) (T : RedTable S) (x : X)
    (hch : s.chosen = none) :
    (fun z : ((Stopped (World S + honestSpec S) α × RedState S) × RedTable S) × X =>
        (z.1.1.1, redPre S cacheOf (z.1.1.2, z.1.2, z.2))) <$>
        ρ _ ((runUntil (redImpl S lf fwd h lpk lsk i rho th) (preStop S i) oa s).run T) x =
      runUntil (preImpl S h lpk lsk) (fun t k => preStop S i t k.1) oa
        (redPre S cacheOf (s, T, x)) := by
  have e := runnerOf_runUntil S hρ (redImpl S lf fwd h lpk lsk i rho th) (preStop S i) oa s T x
  have key' := runUntil_projJ (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (preImpl S h lpk lsk) (redPre S cacheOf) (fun t k => preStop S i t k.1)
    (fun k => k.1.chosen = none)
    (fun t y hJy hst => by
      obtain ⟨s', T', x'⟩ := y
      exact red_step_pre S hρ t s' T' x' hJy hst)
    (fun t k hk _ => preImpl_keeps S (h := h) (lpk := lpk) (lsk := lsk) t k hk) oa (s, T, x) hch
  refine Eq.trans ?_ key'
  change _ = _ <$> runUntil (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (fun t y => preStop S i t y.1) oa (s, T, x)
  rw [e, Functor.map_map]

end Runner

section Log

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- The count of the start queries after a step of the game with the list. -/
theorem logAfter_starts (t : (World S + honestSpec S).Domain) (ls : LogState S)
    (hon' : HonestState S) (l' : HLog S) :
    (logAfter S h t ls hon' l').sr.starts = ls.sr.starts + startDelta S t := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> rfl
  · rfl

/-- **One step of the game with the list and the table, mapped, is the honest party's step
with the table and the count.** -/
theorem log_step_pre (t : (World S + honestSpec S).Domain) (ls : LogState S) (c : WCache S) :
    (fun w : (World S + honestSpec S).Range t × (LogState S × WCache S) =>
        (w.1, logPre S w.2)) <$> ((tabOf S (logImpl S h lpk lsk)) t).run (ls, c) =
      (preImpl S h lpk lsk t).run (logPre S (ls, c)) := by
  rw [tabOf_step, Functor.map_map, logImpl_apply]
  refine (worldRun_bind_pure_map S
    ((simulateQ (logW S h) ((realImpl S h lpk lsk t).run ls.hon)).run ls.log)
    (fun w => (w.1.1, logAfter S h t ls w.1.2 w.2))
    (fun p : ((World S + honestSpec S).Range t × LogState S) × WCache S =>
      (p.1.1, logPre S (p.1.2, p.2))) c).trans ?_
  have hK : ∀ w : (((World S + honestSpec S).Range t × HonestState S) × HLog S) × WCache S,
      (w.1.1.1, logPre S (logAfter S h t ls w.1.1.2 w.1.2, w.2)) =
        (w.1.1.1, ((⟨w.1.1.2, ls.sr.starts + startDelta S t, none, .early⟩ : RedState S),
          w.2)) := by
    intro w
    unfold logPre
    rw [logAfter_starts, logAfter_hon]
  simp only [hK]
  refine (map_of_eq_map (worldRun_logW_fst S h ((realImpl S h lpk lsk t).run ls.hon) ls.log c)
    (fun u : ((World S + honestSpec S).Range t × HonestState S) × WCache S =>
      (u.1.1, ((⟨u.1.2, ls.sr.starts + startDelta S t, none, .early⟩ : RedState S),
        u.2)))).trans ?_
  rcases t with w | q | ⟨k, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w)).run ls.hon =
        (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u =>
          pure (u, ls.hon) := rfl
    rw [e]
    exact worldRun_bind_pure_map S (liftM ((World S).query w) : OracleComp (World S) _)
      (fun u => (u, ls.hon)) _ c
  · rw [realImpl_apply_cer]
    refine (worldRun_bind_pure_map S (cerStep S h lpk lsk q (ls.hon.cer q.handle))
      (fun ac => (ac.1, ({ ls.hon with cer := Function.update ls.hon.cer q.handle ac.2 } :
        HonestState S))) _ c).trans ?_
    refine congrArg (fun f => f <$> worldRun S (cerStep S h lpk lsk q (ls.hon.cer q.handle)) c)
      (funext fun a => ?_)
    refine congrArg (fun r : RedState S =>
      ((a.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl q))), (r, a.2))) ?_
    cases q <;> rfl
  · rfl

/-- **The run of the game with the list until the first cut, with the table and mapped, is
the run of the honest party with the table and the count.** -/
theorem log_runUntil_pre {α : Type} (oa : OracleComp (World S + honestSpec S) α)
    (ls : LogState S) (c : WCache S) :
    (fun z : (Stopped (World S + honestSpec S) α × LogState S) × WCache S =>
        (z.1.1, logPre S (z.1.2, z.2))) <$>
        worldRun S (runUntil (logImpl S h lpk lsk) (stopStart S i) oa ls) c =
      runUntil (preImpl S h lpk lsk) (fun t k => preStop S i t k.1) oa (logPre S (ls, c)) := by
  have e := tabOf_runUntil S (logImpl S h lpk lsk) (stopStart S i) oa ls c
  have key' := runUntil_proj (tabOf S (logImpl S h lpk lsk)) (preImpl S h lpk lsk)
    (logPre S) (fun t y => stopStart S i t y.1) (fun t k => preStop S i t k.1)
    (fun _ => True) (fun t y _ => stopStart_eq_preStop S i t y.1 y.2)
    (fun t y _ _ => log_step_pre S h lpk lsk t y.1 y.2) (fun _ _ _ _ _ _ => trivial)
    oa (ls, c) trivial
  refine Eq.trans ?_ key'
  rw [e, Functor.map_map]

end Log

end Group101Proof
