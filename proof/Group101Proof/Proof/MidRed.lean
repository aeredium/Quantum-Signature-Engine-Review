import Group101Proof.Proof.MidHandler

/-!
# The reduction's run between two cuts is the run of the handler in the middle

`Proof/Plan.md`, section 12. After the guess and away from the cuts, an answer of the
reduction, run down to coins and mapped onto the middle state by `redMid`, is the answer of
`midImpl` (`red_step_mid`). So a run of the reduction that stops at the cuts, mapped, is the
run of `midImpl` that stops (`red_runUntil_mid`). The statement is for any way `ρ` of running
a stage (`RunOK`), so it serves both stages.

* `FwdOK`: what the second stage gives for a forwarded signing query
  (`redImpl_fwd_tracks`); the first stage never forwards, and is used with `dn = false`.
* `redCer_special_refuse`: away from the cuts every answer of the guessed ceremony is a
  refusal.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- Cutting the count off commutes with bringing the state up to date after a ceremony query
answered as the honest party does, once the count is above the guessed number. -/
theorem capStarts_cerUpd (i : ℕ) (s : RedState S) (q : CerQuery S) (cs : CerState S)
    (hs : i < s.starts) :
    capStarts S i (cerUpd S s q cs) =
      ({ capStarts S i s with hon := { s.hon with
        cer := Function.update s.hon.cer q.handle cs } } : RedState S) := by
  unfold capStarts cerUpd
  have e1 : min (s.starts + if cerIsStart S q = true then 1 else 0) (i + 1) = i + 1 := by
    split_ifs <;> omega
  have e2 : min s.starts (i + 1) = i + 1 := by omega
  simp only [e1, e2]

section Runner

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  {ρ : (α : Type) → m α → X → ProbComp (α × X)} {zOf : X → SignState S}
  {cacheOf : X → S.roSpec.QueryCache}
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)
  (n : ℕ) (key : SigningKey S)

omit [LawfulMonad m] in
/-- **Away from the cuts every answer of the guessed ceremony is a refusal.** -/
theorem redCer_special_refuse (q : CerQuery S) (s : RedState S)
    (hsp : s.special q.handle = true)
    (hlive : midLive S q.handle (Sum.inr (Sum.inl q)) s.ph = false) :
    redCer S lf h lpk lsk i rho th q s = refuseCer S q s := by
  rcases q with ⟨k, cid, group, lpks⟩ | ⟨k, c'⟩ | ⟨k, r⟩ | ⟨k, d⟩ | ⟨k, t, sg⟩
  · have hsp' : s.special k = true := hsp
    simp only [redCer]
    rw [ite_eq_left hsp']
  · have hsp' : s.special k = true := hsp
    simp only [redCer]
    rw [ite_eq_left hsp']
    rcases hph : s.ph with _ | _ | _ | _ | _ | _ | _
    case sent1 => simp [midLive, hph, CerQuery.handle] at hlive
    all_goals rfl
  · have hsp' : s.special k = true := hsp
    simp only [redCer]
    rw [ite_eq_left hsp']
    rcases hph : s.ph with _ | _ | _ | _ | _ | _ | _
    case sent2 => simp [midLive, hph, CerQuery.handle] at hlive
    all_goals rfl
  · have hsp' : s.special k = true := hsp
    simp only [redCer]
    rw [ite_eq_left hsp']
    rcases hph : s.ph with _ | _ | _ | _ | _ | _ | _
    case sent3 => simp [midLive, hph, CerQuery.handle] at hlive
    all_goals cases th <;> rfl
  · have hsp' : s.special k = true := hsp
    simp only [redCer]
    rw [ite_eq_left hsp']
    rcases hph : s.ph with _ | _ | _ | _ | _ | _ | _
    case sent4 => simp [midLive, hph, CerQuery.handle] at hlive
    all_goals rfl

/-- **What the second stage gives for a forwarded signing query**: it is the signing oracle
on the key `key` and the sessions of the runner, run in the world with the joined table. -/
def FwdOK : Prop :=
  ∀ (q : SignQuery S) (s : RedState S), s.chosen = some n → s.ph.isDone = true →
    Tracks S ρ zOf cacheOf
      ((redImpl S lf fwd h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s)
      (fun z c => (fun w : (SignQuery.Out S q × SignState S) × WCache S =>
          ((w.1.1, s), (w.1.2, w.2))) <$>
        worldRun S (liftS S ((signImpl S h key q).run z)) c)

variable {fwd h lpk lsk i rho th n key}

/-- **One answer of the reduction away from the cuts, mapped onto the middle state, is the
answer of the handler in the middle.** -/
theorem red_step_mid (hρ : RunOK S lf ρ zOf cacheOf) (dn : Bool) (ph₀ : Phase S)
    (hfw : dn = true → FwdOK S (lf := lf) (ρ := ρ) (zOf := zOf) (cacheOf := cacheOf) fwd h lpk lsk i rho th
      n key)
    (t : (World S + honestSpec S).Domain) (s : RedState S) (T : RedTable S) (x : X)
    (hJ : MidInv S n i dn ph₀ (redMid S zOf cacheOf i (s, T, x)))
    (hlive : midLive S n t s.ph = false) :
    (fun w : (World S + honestSpec S).Range t × (RedState S × RedTable S × X) =>
        (w.1, redMid S zOf cacheOf i w.2)) <$>
        ((runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th)) t).run (s, T, x) =
      (midImpl S h lpk lsk n key t).run (redMid S zOf cacheOf i (s, T, x)) := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hJ
  have hst : i < s.starts := by
    have e : min s.starts (i + 1) = i + 1 := h1
    omega
  have hch : s.chosen = some n := h2
  have hidle : s.hon.cer n = .idle := h3
  rw [runnerOf_step, Functor.map_map]
  rcases t with w | q | ⟨k, q⟩
  · have hB := redImpl_world_tracks S fwd h lpk lsk i rho th hρ w s T x
    refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
    rw [Functor.map_map]
    rfl
  · by_cases hq : q.handle = n
    · have hsp : s.special q.handle = true := by
        unfold RedState.special
        rw [hch, hq]
        exact decide_eq_true rfl
      have hlive' : midLive S q.handle (Sum.inr (Sum.inl q)) s.ph = false := by
        rw [hq]
        exact hlive
      have hB := redCer_refuse_tracks S (lf := lf) hρ q s T x
      rw [← redCer_special_refuse S (lf := lf) h lpk lsk i rho th q s hsp hlive'] at hB
      refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
      refine Eq.trans ?_ (midImpl_cer_self S h lpk lsk n key q _ hq).symm
      exact map_pure _ _
    · have hsp : s.special q.handle = false := by
        unfold RedState.special
        rw [hch]
        exact decide_eq_false fun e => hq (Option.some.inj e).symm
      have hng : ¬ (cerIsStart S q = true ∧ s.starts = i ∧
          cerIsIdle S (s.hon.cer q.handle) = true) := fun hh => by omega
      have hB := redCer_other_tracks S h lpk lsk i rho th hρ q s hsp hng T x
      refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
      refine Eq.trans ?_ (midImpl_cer_other S h lpk lsk n key q _ hq).symm
      refine (Functor.map_map _ _ _).trans ?_
      refine congrArg (fun f => f <$> worldRun S (cerStep S h lpk lsk q (s.hon.cer q.handle))
        (joinTab S (cacheOf x) T)) (funext fun a => ?_)
      exact congrArg (fun r : RedState S =>
        ((a.1.1 : (World S + honestSpec S).Range (Sum.inr (Sum.inl q))), (r, (zOf x, a.2))))
        (capStarts_cerUpd S i s q a.1.2 hst)
  · by_cases hk : k = n
    · subst hk
      by_cases hd : s.ph.isDone = true
      · have hdn : dn = true := by
          rcases dn with _ | _
          · exact absurd hd (by rw [show s.ph.isDone = false from h6 rfl]; exact Bool.false_ne_true)
          · rfl
        have hB := hfw hdn q s hch hd T x
        refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
        refine Eq.trans ?_ (midImpl_sign_done S h lpk lsk k key q _ hd).symm
        exact Functor.map_map _ _ _
      · have hnf : ¬ (decide (s.chosen = some k) && s.ph.isDone) = true := by
          simp [hd]
        have hB := redImpl_sign_tracks S fwd h lpk lsk i rho th hρ k q s hnf T x
        refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
        refine Eq.trans ?_ (midImpl_sign_wait S h lpk lsk k key q _ hd).symm
        have hsg : signStep S h k q s.hon = pure (q.refuse, s.hon) := by
          unfold signStep
          rw [hidle]
        have e2 : worldRun S (signStep S h k q s.hon) (joinTab S (cacheOf x) T) =
            pure ((q.refuse, s.hon), joinTab S (cacheOf x) T) := by
          rw [hsg]
          rfl
        refine (Functor.map_map _ _ _).trans ?_
        refine (congrArg (fun mm => _ <$> mm) e2).trans ?_
        exact map_pure _ _
    · have hnf : ¬ (decide (s.chosen = some k) && s.ph.isDone) = true := by
        have : ¬ s.chosen = some k := by
          rw [hch]
          exact fun e => hk (Option.some.inj e).symm
        simp [this]
      have hB := redImpl_sign_tracks S fwd h lpk lsk i rho th hρ k q s hnf T x
      refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
      refine Eq.trans ?_ (midImpl_sign_other S h lpk lsk n key k q _ hk).symm
      exact Functor.map_map _ _ _

/-- **The reduction's run between two cuts, mapped onto the middle state, is the run of the
handler in the middle.** `sr` is a rule for stopping on a state of the reduction that says
stop at every query that is live in the phase `ph₀`. -/
theorem red_runUntil_mid (hρ : RunOK S lf ρ zOf cacheOf) (dn : Bool) (ph₀ : Phase S)
    (hfw : dn = true → FwdOK S (lf := lf) (ρ := ρ) (zOf := zOf) (cacheOf := cacheOf) fwd h lpk lsk i rho th
      n key)
    (sr : (World S + honestSpec S).Domain → RedState S → Bool)
    (hsr : ∀ t r, midLive S n t ph₀ = true → sr t r = true) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : RedState S) (T : RedTable S) (x : X)
    (hJ : MidInv S n i dn ph₀ (redMid S zOf cacheOf i (s, T, x))) :
    (fun z : ((Stopped (World S + honestSpec S) α × RedState S) × RedTable S) × X =>
        (z.1.1.1, redMid S zOf cacheOf i (z.1.1.2, z.1.2, z.2))) <$>
        ρ _ ((runUntil (redImpl S lf fwd h lpk lsk i rho th)
          (fun t s => sr t (capStarts S i s)) oa s).run T) x =
      runUntil (midImpl S h lpk lsk n key) (fun t m => sr t m.1) oa
        (redMid S zOf cacheOf i (s, T, x)) := by
  have e := runnerOf_runUntil S hρ (redImpl S lf fwd h lpk lsk i rho th)
    (fun t s => sr t (capStarts S i s)) oa s T x
  have key' := runUntil_projJ (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (midImpl S h lpk lsk n key) (redMid S zOf cacheOf i) (fun t m => sr t m.1)
    (MidInv S n i dn ph₀)
    (fun t y hJy hst => by
      obtain ⟨s', T', x'⟩ := y
      refine red_step_mid S hρ dn ph₀ hfw t s' T' x' hJy ?_
      rcases hJy.2.2.2.1 with e | e
      · rcases hl : midLive S n t ph₀ with _ | _
        · exact (congrArg (midLive S n t) e).trans hl
        · exact absurd (hsr t _ hl) hst
      · exact (congrArg (midLive S n t) e).trans (midLive_afterRefusal S n t ph₀))
    (fun t k hk _ => midImpl_keeps S h lpk lsk n key i dn ph₀ t k hk) oa (s, T, x) hJ
  refine Eq.trans ?_ key'
  change _ = _ <$> runUntil (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (fun t y => sr t (capStarts S i y.1)) oa (s, T, x)
  rw [e, Functor.map_map]

end Runner

end Group101Proof
