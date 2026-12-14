import Group101Proof.Proof.CutRound2

/-!
# The start cut

`Proof/Plan.md`, section 13. From a state before the guess both sides run until the start
query of the guessed number: each is the honest party with the one table and a count
(`red_runUntil_preU`, `log_runUntil_preU`, the two run equations of the first part with the
rule widened as the first stage needs). At that query the last game asks the context, draws
a private value that nothing reads and the bytes of the answer; the reduction asks the
context and draws the bytes (`redCer_guess_tracks`). What follows is `cut2`. Where the query
opens no ceremony, or never comes, the last game is not won (`missed_start_no_win`).

* `NoSess`, `logImpl_step_noSess`, `log_runUntil_noSess`: no session is held under a
  ceremony that holds no key.
* `preRest`, `g5Pre_eq`, `preRest_none`, `preRest_some`: the last game after the first cut.
* `cut1` is `Cut1Stmt`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- No session is held under a ceremony that holds no key. -/
def NoSess (s : LogState S) : Prop :=
  ∀ m, (∀ cx key, s.hon.cer m ≠ .done cx key) → s.hon.sign m = SignState.init S

/-- **One step of the game with the list starts no session under a ceremony that holds no
key**: a signing query is answered only under a key, and a key stays. -/
theorem logImpl_step_noSess (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) (hJ : NoSess S s) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s), NoSess S w.2 := by
  intro w hw
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  have hy1 : y.1 ∈ support ((realImpl S h lpk lsk t).run s.hon) :=
    mem_support_of_mem_support_simulateQ_run _ _ s.log hy
  have hhon : w.2.hon = y.1.2 := by
    rw [hw]
    exact logAfter_hon S h t s _ _
  intro m hm
  rw [hhon] at hm ⊢
  rcases t with w' | q | ⟨k, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run s.hon =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, s.hon) := rfl
    rw [e] at hy1
    obtain ⟨u, -, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    rw [support_pure, Set.mem_singleton_iff] at hy1
    rw [hy1] at hm ⊢
    exact hJ m hm
  · rw [realImpl_apply_cer] at hy1
    obtain ⟨ac, hac, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
    erw [support_pure, Set.mem_singleton_iff] at hy1
    rw [hy1] at hm ⊢
    change s.hon.sign m = _
    refine hJ m fun cx key hd => ?_
    by_cases hmq : m = q.handle
    · subst hmq
      rw [hd, cerStep_done, support_pure, Set.mem_singleton_iff] at hac
      refine hm cx key ?_
      change Function.update s.hon.cer q.handle ac.2 q.handle = _
      rw [Function.update_self, hac]
    · refine hm cx key ?_
      change Function.update s.hon.cer q.handle ac.2 m = _
      rw [Function.update_of_ne hmq]
      exact hd
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (k, q)))).run s.hon =
        signStep S h k q s.hon := rfl
    rw [e] at hy1
    have hc := signStep_cer S h k q s.hon hy1
    rw [hc] at hm
    have hs := hJ m hm
    by_cases hd : ∃ cx key, s.hon.cer k = .done cx key
    · obtain ⟨cx, key, hdk⟩ := hd
      rw [signStep_of_done S h k q s.hon cx key hdk] at hy1
      obtain ⟨x, -, hy1⟩ := (mem_support_bind_iff _ _ _).mp hy1
      erw [support_pure, Set.mem_singleton_iff] at hy1
      rw [hy1]
      change Function.update s.hon.sign k x.2 m = _
      have hmk : m ≠ k := fun e => hm cx key (e ▸ hdk)
      rw [Function.update_of_ne hmk]
      exact hs
    · rw [signStep_of_not_done S h k q s.hon (fun cx key e => hd ⟨cx, key, e⟩)] at hy1
      erw [support_pure, Set.mem_singleton_iff] at hy1
      rw [hy1]
      exact hs

/-- A run of the game with the list that stops starts no session under a ceremony that
holds no key. -/
theorem log_runUntil_noSess (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) (hJ : NoSess S s) :
    ∀ z ∈ support (runUntil (logImpl S h lpk lsk) stop oa s), NoSess S z.2 :=
  runUntil_inv (logImpl S h lpk lsk) stop (NoSess S)
    (fun t s hI _ w hw => logImpl_step_noSess S h lpk lsk t s hI w hw) oa s hJ

/-- Before the guess no answer reads the matrix seed. -/
theorem readsRho_none (t : (World S + honestSpec S).Domain) (s : RedState S)
    (hch : s.chosen = none) : readsRho S t s = false := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> first
      | rfl
      | (simp only [readsRho, RedState.special, hch]
         rfl)
  · rfl

/-- Before the guess the rule of the first stage never says stop. -/
theorem redStop_none (t : (World S + honestSpec S).Domain) (s : RedState S)
    (hch : s.chosen = none) : redStop S t s = false := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> first
      | rfl
      | (simp only [redStop, RedState.special, hch]
         rfl)
  · rfl

section Pre

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X Z : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  {ρ : (α : Type) → m α → X → ProbComp (α × X)} {zOf : X → Z}
  {cacheOf : X → S.roSpec.QueryCache}
  {fwd : (q : SignQuery S) → m (SignQuery.Out S q)}
  {h : Party} {lpk : S.PK} {lsk : S.LSK} {i : ℕ} {rho : B32} {th : Option S.Rk}

/-- **The reduction's run until the first cut, for a rule widened by one that never says
stop before the guess.** It is `red_runUntil_pre` for the rule the first stage needs. -/
theorem red_runUntil_preU (hρ : RunOK S lf ρ zOf cacheOf)
    (ex : (World S + honestSpec S).Domain → RedState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : RedState S) (T : RedTable S) (x : X)
    (hch : s.chosen = none) :
    (fun z : ((Stopped (World S + honestSpec S) α × RedState S) × RedTable S) × X =>
        (z.1.1.1, redPre S cacheOf (z.1.1.2, z.1.2, z.2))) <$>
        ρ _ ((runUntil (redImpl S lf fwd h lpk lsk i rho th)
          (fun t s => preStop S i t s || ex t s) oa s).run T) x =
      runUntil (preImpl S h lpk lsk) (fun t k => preStop S i t k.1 || ex t k.1) oa
        (redPre S cacheOf (s, T, x)) := by
  have e := runnerOf_runUntil S hρ (redImpl S lf fwd h lpk lsk i rho th)
    (fun t s => preStop S i t s || ex t s) oa s T x
  have key' := runUntil_projJ (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (preImpl S h lpk lsk) (redPre S cacheOf) (fun t k => preStop S i t k.1 || ex t k.1)
    (fun k => k.1.chosen = none)
    (fun t y hJy hst => by
      obtain ⟨s', T', x'⟩ := y
      refine red_step_pre S hρ t s' T' x' hJy fun hp => hst ?_
      change (preStop S i t s' || ex t s') = true
      rw [hp]
      rfl)
    (fun t k hk _ => preImpl_keeps S (h := h) (lpk := lpk) (lsk := lsk) t k hk) oa (s, T, x) hch
  refine Eq.trans ?_ key'
  change _ = _ <$> runUntil (runnerOf S ρ (redImpl S lf fwd h lpk lsk i rho th))
    (fun t y => preStop S i t y.1 || ex t y.1) oa (s, T, x)
  rw [e, Functor.map_map]

end Pre

/-- **The run of the game with the list until the first cut, for the widened rule in the
middle.** -/
theorem log_runUntil_preU (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)
    (ex : (World S + honestSpec S).Domain → RedState S → Bool)
    (hex : ∀ t s, s.chosen = none → ex t s = false) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (ls : LogState S) (c : WCache S) :
    (fun z : (Stopped (World S + honestSpec S) α × LogState S) × WCache S =>
        (z.1.1, logPre S (z.1.2, z.2))) <$>
        worldRun S (runUntil (logImpl S h lpk lsk) (stopStart S i) oa ls) c =
      runUntil (preImpl S h lpk lsk) (fun t k => preStop S i t k.1 || ex t k.1) oa
        (logPre S (ls, c)) :=
  (log_runUntil_pre S h lpk lsk i oa ls c).trans
    (runUntil_congr_inv (preImpl S h lpk lsk) _ _ (fun k => k.1.chosen = none)
      (fun t k hk => by rw [hex t k.1 hk, Bool.or_false])
      (fun t k hk _ w hw => preImpl_keeps S (h := h) (lpk := lpk) (lsk := lsk) t k hk w hw)
      oa _ rfl)

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- **What follows the first stage of the fourth hop, where it is taken**: the bytes of the
answer of the start query, and the rest of the last game from that answer. -/
theorem rhoK_inl (d : StrData S) (c : WCache S) :
    (fun a : LogRes S => winIdx S i a) <$> rhoK S h (rhoPick S h) (Sum.inl d, c) =
      ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
        g5Sent1 S h i d c0 (d.kAdv (some c0)) (strState S h d default c0) c := by
  unfold g5Sent1
  simp only [rhoK, strD, map_bind, worldRun_map, bind_map_left]

/-- The data of the fourth hop at the guessed start query. -/
def startD (v : StartView S) (ls : LogState S) (a : (B64 × HLog S) × WCache S) (k : B32) :
    StrData S :=
  ⟨lpk, lsk, v.n, v.cid, v.group, v.lpks, a.1.1, k, v.k, ls, a.1.2⟩

/-- The rest of the last game from the answer of the guessed start query. -/
def startG (v : StartView S) (ls : LogState S) (a : (B64 × HLog S) × WCache S) (k c0 : B32) :
    ProbComp Prop :=
  g5Sent1 S h i (startD S lpk lsk v ls a k) c0 (v.k (some c0))
    (afterStartState S h lpk v.n v.cid v.group v.lpks ls a.1.1 k default c0 a.1.2) a.2

/-- **The last game after the first cut.** -/
def preRest (z0 : LogStop S × WCache S) : ProbComp Prop :=
  worldRun S (match startView S z0.1 with
    | some v =>
      (simulateQ (logW S h)
          (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run
          z0.1.2.log >>=
        fun a => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          pure (Sum.inl ⟨lpk, lsk, v.n, v.cid, v.group, v.lpks, a.1, k, v.k, z0.1.2, a.2⟩)
    | none => pure (Sum.inr (logTail S h lpk lsk z0.1))) z0.2 >>= fun x =>
    (fun a : LogRes S => winIdx S i a) <$> rhoK S h (rhoPick S h) x

theorem g5Pre_eq (oa : AdvProg S) (ls : LogState S) (c : WCache S) :
    g5Pre S h lpk lsk i oa ls c =
      worldRun S (runUntil (logImpl S h lpk lsk) (stopStart S i) oa ls) c >>=
        preRest S h lpk lsk i := by
  unfold g5Pre strStage preRest
  rw [worldRun_bind, bind_assoc]
  rfl

/-- Where the first cut is no start query of a ceremony that is not started. -/
theorem preRest_none (z : LogStop S) (c : WCache S) (hv : startView S z = none) :
    preRest S h lpk lsk i (z, c) =
      ($ᵗ B32 : ProbComp B32) >>= fun _ => logRest S h lpk lsk i (z, c) := by
  unfold preRest
  simp only [hv, worldRun_pure, pure_bind, rhoK, strElse, map_bind, Functor.map_map,
    logRest_eq]

/-- Where the first cut is the guessed start query: the context, a private value that
nothing reads, the bytes of the answer, and the rest. -/
theorem preRest_some (z : LogStop S) (c : WCache S) (v : StartView S)
    (hv : startView S z = some v) :
    preRest S h lpk lsk i (z, c) =
      worldRun S ((simulateQ (logW S h)
          (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run z.2.log) c >>=
        fun a => ($ᵗ B32 : ProbComp B32) >>= fun k => ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
          startG S h lpk lsk i v z.2 a k c0 := by
  unfold preRest
  simp only [hv, worldRun_bind, worldRun_liftM, worldRun_pure, bind_assoc, bind_map_left,
    pure_bind, rhoK_inl]
  rfl

/-- The image in the middle of the state after the guessed start query, where no session
was held under its handle. -/
theorem logMid_afterStart (n : ℕ) (cid : B32) (group : S.Group) (lpks : Party → S.PK)
    (s0 : LogState S) (ctx : B64) (k r c0 : B32) (l : HLog S) (T : WCache S)
    (hidle : s0.hon.cer n = .idle) (hsign : s0.hon.sign n = SignState.init S) :
    logMid S n i (afterStartState S h lpk n cid group lpks s0 ctx k r c0 l, T) =
      ((⟨s0.hon, i + 1, some n, .sent1 (Function.update lpks h lpk) ctx c0⟩ : RedState S),
        (SignState.init S, T)) := by
  have he : eraseN S n s0.hon = s0.hon := by
    unfold eraseN
    rw [← hidle, ← hsign, Function.update_eq_self, Function.update_eq_self]
  have e1 : logMid S n i (afterStartState S h lpk n cid group lpks s0 ctx k r c0 l, T) =
      ((⟨eraseN S n s0.hon, i + 1, some n,
        .sent1 (Function.update lpks h lpk) ctx c0⟩ : RedState S), (s0.hon.sign n, T)) :=
    logMid_setCer S n i s0 (.sent1 (Function.update lpks h lpk) ctx k r c0) l T
  rw [e1, he, hsign]

end Sides

section Cut

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- **The start cut, at the guessed start query**, for a private value `k`. -/
theorem start_step_le (v : StartView S) (ls : LogState S) (c : WCache S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) (k : B32) (hidle : ls.hon.cer v.n = .idle)
    (hsign : ls.hon.sign v.n = SignState.init S) (hsi : ls.sr.starts = i)
    (hc : c = joinTab S c₁ T) (hR : RecInv S ls) (hRT : RedTabInv S h T)
    (hLT : LogTab S h ls.log c) :
    prEvent (worldRun S ((simulateQ (logW S h)
          (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run ls.log) c >>=
        fun a => ($ᵗ B32 : ProbComp B32) >>= fun c0 => startG S h lpk lsk i v ls a k c0) ≤
      prEvent (schemeRun S (((red1 S h lpk lsk i default
          (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run
          (⟨ls.hon, ls.sr.starts, none, .early⟩ : RedState S)).run T) c₁ >>= fun u =>
        ($ᵗ B32 : ProbComp B32) >>= fun rho =>
          firstSide S h lpk lsk i rho (v.k u.1.1.1) u.1.1.2 u.1.2 u.2) := by
  have hB := redCer_guess_tracks S (lf := fun _ x => x) h lpk lsk i default none
    (runOK_chooseS S) v.n v.cid v.group v.lpks
    (⟨ls.hon, ls.sr.starts, none, .early⟩ : RedState S) rfl
    ⟨hsi, by
      change cerIsIdle S (ls.hon.cer v.n) = true
      rw [hidle]
      rfl⟩ T c₁
  have hre : (worldRun S ((simulateQ (logW S h)
        (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run ls.log) c >>=
      fun a => ($ᵗ B32 : ProbComp B32) >>= fun c0 => startG S h lpk lsk i v ls a k c0) =
      (worldRun S ((simulateQ (logW S h)
        (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run ls.log) c >>=
        fun a => ($ᵗ B32 : ProbComp B32) >>= fun c0 => pure (a, c0)) >>=
      fun p => startG S h lpk lsk i v ls p.1 k p.2 := by
    simp only [bind_assoc, pure_bind]
  rw [hre]
  refine prEvent_bind_le_of_proj _ _
    (fun p : ((B64 × HLog S) × WCache S) × B32 =>
      (((some p.2 : Option B32) :
          (World S + honestSpec S).Range (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))),
        ((⟨ls.hon, i + 1, some v.n,
          .sent1 (Function.update v.lpks h lpk) p.1.1.1 p.2⟩ : RedState S),
          (SignState.init S, p.1.2))))
    (fun u : (((World S + honestSpec S).Range
        (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks))) × RedState S) × RedTable S) ×
        S.roSpec.QueryCache =>
      (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
        (u.1.1.2, u.1.2, u.2)))
    ?_ (fun p => LogTab S h p.1.1.2 p.1.2) (fun u => RedTabInv S h u.1.2)
    (fun p hp => ?_) (fun u hu => ?_) _ _ (fun a b ha hb hab => ?_)
  · refine Eq.trans ?_
      (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).symm
    rw [map_bind, map_bind, ← hc]
    refine Eq.trans ?_ (worldRun_logW_bind S h
      (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩) ls.log c
      (fun y => (fun u : ((Option B32 × RedState S) × (SignState S × WCache S)) =>
          (u.1.1, (capStarts S i u.1.2, u.2))) <$>
        (($ᵗ B32 : ProbComp B32) >>= fun c0 =>
          pure (((some c0 : Option B32), ({ (⟨ls.hon, ls.sr.starts, none, .early⟩ : RedState S)
            with
              starts := ls.sr.starts + 1
              chosen := some v.n
              ph := .sent1 (Function.update v.lpks h lpk) y.1 c0 } : RedState S)),
            (SignState.init S, y.2)))))
    refine bind_congr fun a => ?_
    rw [map_bind, map_bind]
    refine bind_congr fun c0 => ?_
    rw [map_pure, map_pure]
    refine congrArg (fun z : RedState S =>
      (pure (((some c0 : Option B32) :
        (World S + honestSpec S).Range (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))),
        (z, (SignState.init S, a.2))) : ProbComp _)) ?_
    unfold capStarts
    simp only [hsi, Nat.min_self]
  · obtain ⟨a, ha, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    obtain ⟨c0, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    rw [support_pure, Set.mem_singleton_iff] at hp
    rw [hp]
    exact logW_run_logTab S h _ ls.log c hLT a ha
  · have hu1 : u.1 ∈ support (((red1 S h lpk lsk i default
        (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run
        (⟨ls.hon, ls.sr.starts, none, .early⟩ : RedState S)).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact redImpl_keeps S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i default none _ _
      T hRT u.1 hu1
  · obtain ⟨a, c0⟩ := a
    obtain ⟨⟨⟨ans', s''⟩, T''⟩, c₁''⟩ := b
    have hans : (some c0 : Option B32) = ans' := congrArg Prod.fst hab
    subst hans
    have hmid'' : logMid S v.n i
          (afterStartState S h lpk v.n v.cid v.group v.lpks ls a.1.1 k default c0 a.1.2, a.2) =
        redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (s'', T'', c₁'') :=
      (logMid_afterStart S h lpk i v.n v.cid v.group v.lpks ls a.1.1 k default c0 a.1.2 a.2
        hidle hsign).trans (congrArg Prod.snd hab)
    have hG'' : GuessInv S i v.n
        (afterStartState S h lpk v.n v.cid v.group v.lpks ls a.1.1 k default c0 a.1.2) :=
      hsi ▸ afterStart_guessInv S h lpk v.n v.cid v.group v.lpks ls hidle hR a.1.1 k default
        c0 a.1.2
    exact cut2 S h i (startD S lpk lsk v ls a k) c0 (v.k (some c0)) _ a.2 s'' T'' c₁''
      (Function.update v.lpks h lpk) k default hmid'' (Function.update_self _ _ _) hb ha hG''

/-- **The start cut.** -/
theorem cut1 : Cut1Stmt S h lpk lsk i := by
  intro oa ls c s T c₁ hpre hR hle hJ hRT hLT
  have hs : s = (⟨ls.hon, ls.sr.starts, none, .early⟩ : RedState S) :=
    (congrArg Prod.fst hpre).symm
  have hex : ∀ (t : (World S + honestSpec S).Domain) (s : RedState S), s.chosen = none →
      (readsRho S t s || redStop S t s) = false := fun t s hch => by
    rw [readsRho_none S t s hch, redStop_none S t s hch]
    rfl
  have hL := log_runUntil_preU S h lpk lsk i (fun t s => readsRho S t s || redStop S t s) hex
    oa ls c
  have hR' := red_runUntil_preU S (runOK_chooseS S)
    (fwd := fun q => (pure q.refuse : SchemeComp S _)) (h := h) (lpk := lpk) (lsk := lsk)
    (i := i) (rho := default) (th := none) (fun t s => readsRho S t s || redStop S t s) oa s T
    c₁ (by rw [hs])
  have hred : ∀ rho : B32, firstSide S h lpk lsk i rho oa s T c₁ =
      schemeRun S ((runUntil (red1 S h lpk lsk i default)
          (fun t s => preStop S i t s || (readsRho S t s || redStop S t s)) oa s).run T) c₁ >>=
        firstRest S h lpk lsk i rho := by
    intro rho
    rw [firstSide_cut S h lpk lsk i rho
      (fun t s => preStop S i t s || (readsRho S t s || redStop S t s))
      (fun t s hst => by rw [hst, Bool.or_true, Bool.or_true]) oa s T c₁,
      red_runUntil_rho S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i none rho
        default _ (fun t s hr => by rw [hr, Bool.true_or, Bool.or_true]) oa s]
  simp only [hred]
  refine le_of_le_of_eq ?_ (prEvent_bind_bind_swap
    (schemeRun S ((runUntil (red1 S h lpk lsk i default)
      (fun t s => preStop S i t s || (readsRho S t s || redStop S t s)) oa s).run T) c₁)
    ($ᵗ B32 : ProbComp B32) (fun z rho => firstRest S h lpk lsk i rho z))
  rw [g5Pre_eq]
  refine prEvent_bind_le_of_proj _ _
    (fun z : (LogStop S) × WCache S => (z.1.1, logPre S (z.1.2, z.2)))
    (fun u : Stop1 S =>
      (u.1.1.1, redPre S (fun c : S.roSpec.QueryCache => c) (u.1.1.2, u.1.2, u.2)))
    (hL.trans ((congrArg (runUntil (preImpl S h lpk lsk)
      (fun t (k : RedState S × WCache S) =>
        preStop S i t k.1 || (readsRho S t k.1 || redStop S t k.1)) oa) hpre).trans hR'.symm))
    (fun z => RecInv S z.1.2 ∧ NoSess S z.1.2 ∧ LogTab S h z.1.2.log z.2 ∧
      (∀ (t : (World S + honestSpec S).Domain)
        (k : (World S + honestSpec S).Range t → AdvProg S),
        z.1.1 = Sum.inr ⟨t, k⟩ → stopStart S i t z.1.2 = true) ∧
      (startView S z.1 = none →
        ∀ a ∈ support (logTail S h lpk lsk z.1), ¬ (a.1 = true ∧ resIdx S a = i)))
    (fun u => RedTabInv S h u.1.2) (fun z hz => ?_) (fun u hu => ?_) _ _
    (fun a b ha hb hab => ?_)
  · have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (stopStart S i) oa ls) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hz
    exact ⟨log_runUntil_recInv S h lpk lsk _ oa ls hR z.1 hz1,
      log_runUntil_noSess S h lpk lsk _ oa ls hJ z.1 hz1,
      log_runUntil_logTab S h lpk lsk _ oa ls c hLT z hz,
      fun t k he => runUntil_stopped (logImpl S h lpk lsk) (stopStart S i) oa ls z.1 hz1 t k he,
      missed_start_no_win S h lpk lsk i oa ls hR hle z.1 hz1⟩
  · have hu1 : u.1 ∈ support ((runUntil (red1 S h lpk lsk i default)
        (fun t s => preStop S i t s || (readsRho S t s || redStop S t s)) oa s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact red_runUntil_redTabInv S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i
      default none _ oa s T hRT u.1 hu1
  · obtain ⟨⟨st, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨st', s'⟩, T'⟩, c₁'⟩ := b
    obtain ⟨hR', hJ', hLT', hstop', hmiss'⟩ := ha
    have hst : st = st' := congrArg Prod.fst hab
    have hpre' : logPre S (ls', c') =
        redPre S (fun c : S.roSpec.QueryCache => c) (s', T', c₁') := congrArg Prod.snd hab
    subst hst
    have hs' : s' = (⟨ls'.hon, ls'.sr.starts, none, .early⟩ : RedState S) :=
      (congrArg Prod.fst hpre').symm
    have hc' : c' = joinTab S c₁' T' := congrArg Prod.snd hpre'
    subst hs'
    change prEvent (preRest S h lpk lsk i ((st, ls'), c')) ≤ _
    rcases hv : startView S (st, ls') with _ | v
    · -- no ceremony is given the guessed number
      rw [preRest_none S h lpk lsk i _ c' hv]
      refine le_of_eq_of_le (prEvent_bind_zero _ _ fun _ _ => ?_) zero_le
      rw [logRest_eq]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hwin => ?_
      exact hmiss' hv w.1 (mem_support_of_mem_support_simulateQ_run _ _ c' hw)
        ⟨hwin.1.1, hwin.2⟩
    · obtain ⟨hz, hidle⟩ := startView_some S hv
      have hz' : st = Sum.inr ⟨Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)), v.k⟩ := hz
      have hidle' : ls'.hon.cer v.n = .idle := hidle
      subst hz'
      have hsi : ls'.sr.starts = i := of_decide_eq_true (hstop' _ _ rfl)
      have hsign : ls'.hon.sign v.n = SignState.init S := hJ' v.n fun cx key hd => by
        rw [hidle'] at hd
        cases hd
      -- the side of the ideal game: the answer does not read the seed
      have hfr : ∀ rho : B32, firstRest S h lpk lsk i rho
            ((((Sum.inr ⟨Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)), v.k⟩ :
              Stopped (World S + honestSpec S) (AdvOut S)),
              (⟨ls'.hon, ls'.sr.starts, none, .early⟩ : RedState S)), T'), c₁') =
          schemeRun S (((red1 S h lpk lsk i default
              (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run
              (⟨ls'.hon, ls'.sr.starts, none, .early⟩ : RedState S)).run T') c₁' >>= fun u =>
            firstSide S h lpk lsk i rho (v.k u.1.1.1) u.1.1.2 u.1.2 u.2 := by
        intro rho
        rw [firstRest_inr S h lpk lsk i rho
            (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks))) v.k _ T' c₁' rfl,
          redImpl_rho_frame S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i none rho
            default _ _ rfl]
      simp only [hfr]
      refine le_of_le_of_eq ?_ (prEvent_bind_bind_swap
        (schemeRun S (((red1 S h lpk lsk i default
          (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run
          (⟨ls'.hon, ls'.sr.starts, none, .early⟩ : RedState S)).run T') c₁')
        ($ᵗ B32 : ProbComp B32)
        (fun u rho => firstSide S h lpk lsk i rho (v.k u.1.1.1) u.1.1.2 u.1.2 u.2))
      rw [preRest_some S h lpk lsk i _ c' v hv]
      -- the private value of the last game is not read
      refine le_of_eq_of_le (prEvent_bind_bind_swap _ ($ᵗ B32 : ProbComp B32)
        (fun a k => ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
          startG S h lpk lsk i v ls' a k c0)) ?_
      refine le_trans (prEvent_bind_mono_of_support _ _ (fun _ =>
        schemeRun S (((red1 S h lpk lsk i default
            (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run
            (⟨ls'.hon, ls'.sr.starts, none, .early⟩ : RedState S)).run T') c₁' >>= fun u =>
          ($ᵗ B32 : ProbComp B32) >>= fun rho =>
            firstSide S h lpk lsk i rho (v.k u.1.1.1) u.1.1.2 u.1.2 u.2) fun k _ => ?_)
        (le_of_eq (OracleComp.prEvent_bind_const _ _))
      exact start_step_le S h lpk lsk i v ls' c' T' c₁' k hidle' hsign hsi hc' hR' hb hLT'

end Cut

end Group101Proof
