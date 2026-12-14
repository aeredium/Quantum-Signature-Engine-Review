import Group101Proof.Proof.TableMain

/-!
# One answer of the reduction, read on the one joined table

`Proof/Plan.md`, section 11. The reduction answers in a monad of its own (the computations of
the scheme in its first stage, the programs with the signing oracle in its second) and keeps
its table for the hash of the ceremony in a layer above it. The last game answers with one
table for both families of hashes. To compare them, each answer of the reduction is put here
in one form: what it returns, and the joined table afterwards, as a function of the joined
table before (`Tracks`).

* `RunOK`: what is asked of the way a stage of the reduction is run down to coins and a
  table. `runOK_choose` is the first stage (`schemeRun`), `runOK_main` the second (the handler
  of the ideal game, then `schemeRun`).
* `Tracks`, with its rules `tracks_pure`, `tracks_bind`, `tracks_inW`, `tracks_draw`,
  `tracks_write`: an answer is put in that form part by part.
* An answer away from the guessed ceremony is the honest party's answer run with the joined
  table: `redImpl_world_tracks`, `redCer_other_tracks`, `redImpl_sign_tracks`.
* The answers in the guessed ceremony, cut by cut: `redCer_guess_tracks` (the start query),
  `redCer_round2_run` (the string, the two writes; the one answer that reads the reduction's
  list), `redCer_round3_tracks`, `redCer_round4_tracks`, `redCer_round5_tracks`, and
  `redCer_refuse_tracks` for a query that does not fit.
* `redImpl_fwd_tracks`: a signing query forwarded in the second stage is the signing oracle
  of the ideal game on its own state, run with the joined table.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

section Runner

variable {m : Type → Type} [Monad m] {X Z : Type}
  (lf : (α : Type) → SchemeComp S α → m α)
  (ρ : (α : Type) → m α → X → ProbComp (α × X)) (zOf : X → Z)
  (cacheOf : X → S.roSpec.QueryCache)

/-- **What is asked of the way a stage of the reduction is run**: `ρ` runs a program of the
stage from a state `x` that holds the table of the hash functions of the scheme (`cacheOf`)
and something the programs of the world do not touch (`zOf`). It respects `pure` and `bind`,
runs a draw as the draw, and runs a program of the world on the reduction's table as the
program on the joined table. -/
structure RunOK : Prop where
  pure_run : ∀ {α : Type} (a : α) (x : X), ρ α (pure a) x = pure (a, x)
  bind_run : ∀ {α β : Type} (a : m α) (f : α → m β) (x : X),
    ρ β (a >>= f) x = ρ α a x >>= fun z => ρ β (f z.1) z.2
  draw_run : ∀ {α : Type} (samp : ProbComp α) (x : X),
    ρ α (lf α (liftM samp)) x = (fun a => (a, x)) <$> samp
  inW_run : ∀ {α : Type} (prog : OracleComp (World S) α) (T : RedTable S) (x : X),
    (fun z : (α × RedTable S) × X => (z.1.1, (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ (α × RedTable S) ((inW S lf prog).run T) x =
      (fun w : α × WCache S => (w.1, (zOf x, w.2))) <$>
        worldRun S prog (joinTab S (cacheOf x) T)

/-- **An answer of the reduction, read on the joined table.** `B` is a part of an answer, as
a program over the reduction's table. `F` gives, from what the programs of the world do not
touch and the joined table, what `B` returns with the two afterwards. -/
def Tracks {β : Type} (B : StateT (RedTable S) m β)
    (F : Z → WCache S → ProbComp (β × (Z × WCache S))) : Prop :=
  ∀ (T : RedTable S) (x : X),
    (fun z : (β × RedTable S) × X => (z.1.1, (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ (β × RedTable S) (B.run T) x =
      F (zOf x) (joinTab S (cacheOf x) T)

variable {lf ρ zOf cacheOf}

omit [Monad m] in
theorem Tracks.congr {β : Type} {B : StateT (RedTable S) m β}
    {F F' : Z → WCache S → ProbComp (β × (Z × WCache S))}
    (hB : Tracks S ρ zOf cacheOf B F) (hF : ∀ z c, F z c = F' z c) :
    Tracks S ρ zOf cacheOf B F' := fun T x => (hB T x).trans (hF _ _)

theorem tracks_pure (hρ : RunOK S lf ρ zOf cacheOf) {β : Type} (b : β) :
    Tracks S ρ zOf cacheOf (pure b : StateT (RedTable S) m β) (fun z c => pure (b, (z, c))) := by
  intro T x
  change _ <$> ρ _ (pure (b, T)) x = _
  rw [hρ.pure_run, map_pure]

theorem tracks_bind (hρ : RunOK S lf ρ zOf cacheOf) {β γ : Type}
    {g : StateT (RedTable S) m γ} {f : γ → StateT (RedTable S) m β}
    {G : Z → WCache S → ProbComp (γ × (Z × WCache S))}
    {F : γ → Z → WCache S → ProbComp (β × (Z × WCache S))}
    (hg : Tracks S ρ zOf cacheOf g G) (hf : ∀ a, Tracks S ρ zOf cacheOf (f a) (F a)) :
    Tracks S ρ zOf cacheOf (g >>= f) (fun z c => G z c >>= fun w => F w.1 w.2.1 w.2.2) := by
  intro T x
  rw [StateT.run_bind, hρ.bind_run, map_bind]
  refine Eq.trans ?_ (congrArg (· >>= fun w => F w.1 w.2.1 w.2.2) (hg T x))
  rw [bind_map_left]
  exact bind_congr fun w => hf w.1.1 w.1.2 w.2

theorem tracks_inW (hρ : RunOK S lf ρ zOf cacheOf) {α : Type} (prog : OracleComp (World S) α) :
    Tracks S ρ zOf cacheOf (inW S lf prog)
      (fun z c => (fun w : α × WCache S => (w.1, (z, w.2))) <$> worldRun S prog c) :=
  fun T x => hρ.inW_run prog T x

theorem tracks_draw (hρ : RunOK S lf ρ zOf cacheOf) {α : Type} (samp : ProbComp α) :
    Tracks S ρ zOf cacheOf (StateT.lift (lf α (liftM samp)) : StateT (RedTable S) m α)
      (fun z c => (fun a => (a, (z, c))) <$> samp) := by
  intro T x
  change _ <$> ρ _ (lf α (liftM samp) >>= fun a => pure (a, T)) x = _
  rw [hρ.bind_run, hρ.draw_run, bind_map_left, map_bind]
  simp only [hρ.pure_run, map_eq_bind_pure_comp, Function.comp_def, pure_bind]

theorem tracks_write (hρ : RunOK S lf ρ zOf cacheOf) (q : HashQuery S)
    (u : (cerSpec S).Range q) :
    Tracks S ρ zOf cacheOf (modify fun T : RedTable S => T.write S q u)
      (fun z c => pure (PUnit.unit, (z, c.cacheQuery (Sum.inr q) u))) := by
  intro T x
  change _ <$> ρ _ (pure (PUnit.unit, T.write S q u)) x = _
  rw [hρ.pure_run, map_pure, joinTab_write]

/-- A part of an answer followed by a function of what it returned. -/
theorem tracks_map (hρ : RunOK S lf ρ zOf cacheOf) {β γ : Type}
    {g : StateT (RedTable S) m γ} {G : Z → WCache S → ProbComp (γ × (Z × WCache S))}
    (hg : Tracks S ρ zOf cacheOf g G) (k : γ → β) :
    Tracks S ρ zOf cacheOf (g >>= fun a => pure (k a))
      (fun z c => (fun w : γ × (Z × WCache S) => (k w.1, w.2)) <$> G z c) :=
  (tracks_bind S hρ hg fun a => tracks_pure S hρ (k a)).congr S fun z c => by
    rw [map_eq_bind_pure_comp]
    rfl

/-- A program of the world followed by a function of what it returned. -/
theorem tracks_inW_map (hρ : RunOK S lf ρ zOf cacheOf) {α β : Type}
    (prog : OracleComp (World S) α) (k : α → β) :
    Tracks S ρ zOf cacheOf (inW S lf prog >>= fun a => pure (k a))
      (fun z c => (fun w : α × WCache S => (k w.1, (z, w.2))) <$> worldRun S prog c) :=
  (tracks_map S hρ (tracks_inW S hρ prog) k).congr S fun z c => by
    rw [Functor.map_map]

/-! ## An answer away from the guessed ceremony -/

variable (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- The reduction's state after a ceremony query that it answered as the honest party, from
the state of that ceremony afterwards. -/
def cerUpd (s : RedState S) (q : CerQuery S) (cs : CerState S) : RedState S :=
  { s with
    hon := { s.hon with cer := Function.update s.hon.cer q.handle cs }
    starts := s.starts + if cerIsStart S q = true then 1 else 0 }

/-- **A query to an oracle of the world** is the query answered from the joined table. -/
theorem redImpl_world_tracks [LawfulMonad m] (hρ : RunOK S lf ρ zOf cacheOf) (t : (World S).Domain)
    (s : RedState S) :
    Tracks S ρ zOf cacheOf ((redImpl S lf fwd h lpk lsk i rho th (Sum.inl t)).run s)
      (fun z c => (fun w : (World S).Range t × WCache S => ((w.1, s), (z, w.2))) <$>
        worldRun S (liftM ((World S).query t) : OracleComp (World S) _) c) := by
  have e : (redImpl S lf fwd h lpk lsk i rho th (Sum.inl t)).run s =
      inW S lf (liftM ((World S).query t) : OracleComp (World S) _) >>= fun u => pure (u, s) := by
    change worldSim S lf t >>= _ = _
    unfold inW
    rw [simulateQ_spec_query]
  rw [e]
  exact tracks_inW_map S hρ _ _

/-- A ceremony query that the reduction answers as the honest party is the honest party's
step run with the joined table. -/
theorem honCer_tracks (hρ : RunOK S lf ρ zOf cacheOf) (q : CerQuery S) (s : RedState S) :
    Tracks S ρ zOf cacheOf (honCer S lf h lpk lsk q s)
      (fun z c => (fun w : (CerQuery.Out S q × CerState S) × WCache S =>
          ((w.1.1, ({ s with hon := { s.hon with
            cer := Function.update s.hon.cer q.handle w.1.2 } } : RedState S)), (z, w.2))) <$>
        worldRun S (cerStep S h lpk lsk q (s.hon.cer q.handle)) c) :=
  tracks_inW_map S hρ _ _

/-- **A ceremony query away from the guessed ceremony** (its handle is not the guessed one,
and it is not the start query that is guessed) is the honest party's step run with the
joined table; the reduction's state is brought up to date by `cerUpd`. -/
theorem redCer_other_tracks (hρ : RunOK S lf ρ zOf cacheOf) (q : CerQuery S) (s : RedState S)
    (hsp : s.special q.handle = false)
    (hng : ¬ (cerIsStart S q = true ∧ s.starts = i ∧
      cerIsIdle S (s.hon.cer q.handle) = true)) :
    Tracks S ρ zOf cacheOf (redCer S lf h lpk lsk i rho th q s)
      (fun z c => (fun w : (CerQuery.Out S q × CerState S) × WCache S =>
          ((w.1.1, cerUpd S s q w.1.2), (z, w.2))) <$>
        worldRun S (cerStep S h lpk lsk q (s.hon.cer q.handle)) c) := by
  have hsp' : ¬ s.special q.handle = true := by rw [hsp]; exact Bool.false_ne_true
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, sg⟩
  · have hng' : ¬ (s.starts = i ∧ cerIsIdle S (s.hon.cer n) = true) := fun hh => hng ⟨rfl, hh⟩
    have hsp'' : ¬ s.special n = true := hsp'
    simp only [redCer]
    rw [ite_eq_right hsp'', ite_eq_right hng']
    refine (tracks_map S hρ (honCer_tracks S h lpk lsk hρ _ s)
      (fun x => (x.1, ({ x.2 with starts := s.starts + 1 } : RedState S)))).congr S
      fun z c => ?_
    rw [Functor.map_map]
    rfl
  all_goals
    have hsp'' : ¬ s.special n = true := hsp'
    simp only [redCer]
    rw [ite_eq_right hsp'']
    exact (honCer_tracks S h lpk lsk hρ _ s).congr S fun z c => rfl

/-- **A signing query that is not forwarded** (it is not under the key of the guessed
ceremony once round 5 passed there) is the honest party's signing step run with the joined
table. -/
theorem redImpl_sign_tracks (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (q : SignQuery S)
    (s : RedState S) (hnf : ¬ (decide (s.chosen = some n) && s.ph.isDone) = true) :
    Tracks S ρ zOf cacheOf
      ((redImpl S lf fwd h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s)
      (fun z c => (fun w : (SignQuery.Out S q × HonestState S) × WCache S =>
          ((w.1.1, ({ s with hon := w.1.2 } : RedState S)), (z, w.2))) <$>
        worldRun S (signStep S h n q s.hon) c) := by
  have e : (redImpl S lf fwd h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s =
      inW S lf (signStep S h n q s.hon) >>= fun x =>
        pure (x.1, ({ s with hon := x.2 } : RedState S)) := by
    change (if (decide (s.chosen = some n) && s.ph.isDone) = true then _ else _) = _
    rw [ite_eq_right hnf]
    rfl
  rw [e]
  exact tracks_inW_map S hρ _ _

/-! ## The answers in the guessed ceremony -/

/-- **A query that does not fit where the guessed ceremony stands** returns the refusal and
leaves the table. -/
theorem redCer_refuse_tracks (hρ : RunOK S lf ρ zOf cacheOf) (q : CerQuery S) (s : RedState S) :
    Tracks S ρ zOf cacheOf (refuseCer S (m := m) q s)
      (fun z c => pure ((q.refuse, ({ s with ph := s.ph.afterRefusal } : RedState S)), (z, c))) :=
  tracks_pure S hρ _

/-- **The guessed start query**: the context is asked of the joined table, and the answer is
32 uniform bytes, which are written nowhere. -/
theorem redCer_guess_tracks (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s : RedState S) (hsp : s.special n = false)
    (hg : s.starts = i ∧ cerIsIdle S (s.hon.cer n) = true) :
    Tracks S ρ zOf cacheOf (redCer S lf h lpk lsk i rho th (.start n cid group lpks) s)
      (fun z c =>
        worldRun S (ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩) c >>= fun a =>
          ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
            pure (((some c0 : Option B32), ({ s with
              starts := s.starts + 1
              chosen := some n
              ph := .sent1 (Function.update lpks h lpk) a.1 c0 } : RedState S)), (z, a.2))) := by
  have hsp' : ¬ s.special n = true := by rw [hsp]; exact Bool.false_ne_true
  simp only [redCer]
  rw [ite_eq_right hsp', ite_eq_left hg]
  refine (tracks_bind S hρ (tracks_inW S hρ _) fun ctx =>
    tracks_map S hρ (tracks_draw S hρ ($ᵗ B32 : ProbComp B32)) _).congr S fun z c => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- The joined table after the round 2 answer of the guessed ceremony: the bytes of round 1
at the commitment input of the string and, when both other strings are found in the list
`logR`, the matrix seed at the input the three strings form. -/
def round2Tab (h : Party) (logR : List (B64 × Party × B32 × B32)) (ctx : B64)
    (c : Party → B32) (cOwn r rho : B32) (T : WCache S) : WCache S :=
  match extractR logR ctx (h + 1) (c (h + 1)), extractR logR ctx (h + 2) (c (h + 2)) with
  | some r1, some r2 =>
    (T.cacheQuery (Sum.inr (.commitR ctx h r)) cOwn).cacheQuery
      (Sum.inr (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2)) rho
  | _, _ => T.cacheQuery (Sum.inr (.commitR ctx h r)) cOwn

/-- **The round 2 answer of the guessed ceremony**: the string is drawn, and the joined table
is given the two writes of `round2Tab`, with the extraction from the reduction's own list. -/
theorem redCer_round2_run [LawfulMonad m] (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (c : Party → B32)
    (s : RedState S) (hsp : s.special n = true) (lpks : Party → S.PK) (ctx : B64) (cOwn : B32)
    (hph : s.ph = .sent1 lpks ctx cOwn) (T : RedTable S) (x : X) :
    (fun z : ((Option B32 × RedState S) × RedTable S) × X =>
        (z.1.1, (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ _ ((redCer S lf h lpk lsk i rho th (.round2 n c) s).run T) x =
      ($ᵗ B32 : ProbComp B32) >>= fun r =>
        pure (((some r : Option B32), ({ s with
          ph := .sent2 lpks ctx r (Function.update c h cOwn) } : RedState S)),
          (zOf x, round2Tab S h T.logR ctx c cOwn r rho (joinTab S (cacheOf x) T))) := by
  have e : (redCer S lf h lpk lsk i rho th (.round2 n c) s).run T =
      lf B32 (liftM ($ᵗ B32 : ProbComp B32)) >>= fun r =>
        pure (((some r : Option B32), ({ s with
            ph := .sent2 lpks ctx r (Function.update c h cOwn) } : RedState S)),
          (match extractR T.logR ctx (h + 1) (c (h + 1)),
              extractR T.logR ctx (h + 2) (c (h + 2)) with
            | some r1, some r2 =>
              (T.write S (.commitR ctx h r) cOwn).write S
                (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2) rho
            | _, _ => T.write S (.commitR ctx h r) cOwn)) := by
    simp only [redCer]
    rw [ite_eq_left hsp, hph]
    dsimp only
    rw [StateT.run_bind]
    change (lf B32 (liftM ($ᵗ B32 : ProbComp B32)) >>= fun a => pure (a, T)) >>= _ = _
    rw [bind_assoc]
    refine bind_congr fun r => ?_
    rw [pure_bind, StateT.run_bind]
    change (pure (T.logR, T.write S (.commitR ctx h r) cOwn) >>= _) = _
    rw [pure_bind]
    dsimp only
    rw [StateT.run_bind]
    rcases extractR T.logR ctx (h + 1) (c (h + 1)) with _ | r1 <;>
      rcases extractR T.logR ctx (h + 2) (c (h + 2)) with _ | r2 <;>
      · change (pure (PUnit.unit, _) >>= _) = _
        rw [pure_bind]
        rfl
  rw [e, hρ.bind_run, hρ.draw_run, bind_map_left, map_bind]
  refine bind_congr fun r => ?_
  rw [hρ.pure_run, map_pure]
  unfold round2Tab
  have hw := joinTab_write S (cacheOf x) T (.commitR ctx h r) cOwn
  rcases extractR T.logR ctx (h + 1) (c (h + 1)) with _ | r1
  · exact congrArg (fun c' : WCache S => (pure (_, (zOf x, c')) : ProbComp _)) hw
  · rcases extractR T.logR ctx (h + 2) (c (h + 2)) with _ | r2
    · exact congrArg (fun c' : WCache S => (pure (_, (zOf x, c')) : ProbComp _)) hw
    · have hw2 := joinTab_write S (cacheOf x) (T.write S (.commitR ctx h r) cOwn)
        (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2) rho
      rw [hw] at hw2
      exact congrArg (fun c' : WCache S => (pure (_, (zOf x, c')) : ProbComp _)) hw2

/-- **The round 3 answer of the guessed ceremony**: the check of the commitments and, when
they open, the query for the matrix seed, both on the joined table; the answer is 32 uniform
bytes. -/
theorem redCer_round3_tracks (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (r : Party → B32)
    (s : RedState S) (hsp : s.special n = true) (lpks : Party → S.PK) (ctx : B64) (rOwn : B32)
    (c : Party → B32) (hph : s.ph = .sent2 lpks ctx rOwn c) :
    Tracks S ρ zOf cacheOf (redCer S lf h lpk lsk i rho th (.round3 n r) s)
      (fun z c0 =>
        worldRun S (commitROpens S ctx c (Function.update r h rOwn)) c0 >>= fun ok =>
          if ok.1 = true then
            worldRun S (hRho S ctx (Function.update r h rOwn)) ok.2 >>= fun rr =>
              ($ᵗ B32 : ProbComp B32) >>= fun d =>
                pure (((some d : Option B32), ({ s with
                  ph := .sent3 lpks ctx c (Function.update r h rOwn) d } : RedState S)),
                  (z, rr.2))
          else pure (((none : Option B32), ({ s with ph := .failed } : RedState S)),
            (z, ok.2))) := by
  simp only [redCer]
  rw [ite_eq_left hsp, hph]
  refine (tracks_bind S hρ (tracks_inW S hρ _)
    (F := fun ok z c1 => if ok = true then
        worldRun S (hRho S ctx (Function.update r h rOwn)) c1 >>= fun rr =>
          ($ᵗ B32 : ProbComp B32) >>= fun d =>
            pure (((some d : Option B32), ({ s with
              ph := .sent3 lpks ctx c (Function.update r h rOwn) d } : RedState S)), (z, rr.2))
      else pure (((none : Option B32), ({ s with ph := .failed } : RedState S)), (z, c1)))
    fun ok => ?_).congr S fun z c0 => ?_
  · cases ok
    · exact tracks_pure S hρ _
    · refine (tracks_bind S hρ (tracks_inW S hρ _) fun _ =>
        tracks_map S hρ (tracks_draw S hρ ($ᵗ B32 : ProbComp B32)) _).congr S fun z c1 => ?_
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
        ↓reduceIte]
      rfl
  · rw [bind_map_left]
    rfl

/-- **The round 4 answer of the guessed ceremony, in the second stage**: the bytes of round 3
are written at the commitment input of the honest partial public key that was given, and the
transcript is signed. -/
theorem redCer_round4_tracks (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (d : Party → B32)
    (s : RedState S) (hsp : s.special n = true) (lpks : Party → S.PK) (ctx : B64)
    (c r : Party → B32) (dOwn : B32) (hph : s.ph = .sent3 lpks ctx c r dOwn) (t : S.Rk) :
    Tracks S ρ zOf cacheOf (redCer S lf h lpk lsk i rho (some t) (.round4 n d) s)
      (fun z c0 => (fun w : S.Sig × WCache S =>
          (((some (t, w.1) : Option (S.Rk × S.Sig)), ({ s with
            ph := .sent4 lpks ⟨ctx, c, r, Function.update d h dOwn⟩ t w.1 } : RedState S)),
            (z, w.2))) <$>
        worldRun S (round4 S (lpks h) lsk ⟨ctx, c, r, Function.update d h dOwn⟩ h t)
          (c0.cacheQuery (Sum.inr (.commitT ctx h t)) dOwn)) := by
  simp only [redCer]
  rw [ite_eq_left hsp, hph]
  refine (tracks_bind S hρ (tracks_write S hρ _ _) fun _ =>
    tracks_inW_map S hρ _ _).congr S fun z c0 => ?_
  simp only [pure_bind]

/-- **The round 5 answer of the guessed ceremony**: the honest party's round 5 with the
matrix seed of the ideal game, on the joined table. -/
theorem redCer_round5_tracks (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (t : Party → S.Rk)
    (sg : Party → S.Sig) (s : RedState S) (hsp : s.special n = true) (lpks : Party → S.PK)
    (tr : Transcript) (tOwn : S.Rk) (sOwn : S.Sig) (hph : s.ph = .sent4 lpks tr tOwn sOwn) :
    Tracks S ρ zOf cacheOf (redCer S lf h lpk lsk i rho th (.round5 n t sg) s)
      (fun z c0 => (fun w : Option S.PK × WCache S =>
          ((match w.1 with
            | some pk => ((some pk : Option S.PK), ({ s with ph := .done } : RedState S))
            | none => (none, ({ s with ph := .failed } : RedState S))), (z, w.2))) <$>
        worldRun S (round5 S lpks tr rho (Function.update t h tOwn)
          (Function.update sg h sOwn)) c0) := by
  simp only [redCer]
  rw [ite_eq_left hsp, hph]
  refine (tracks_bind S hρ (tracks_inW S hρ _)
    (F := fun o z c1 => pure ((match o with
      | some pk => ((some pk : Option S.PK), ({ s with ph := .done } : RedState S))
      | none => (none, ({ s with ph := .failed } : RedState S))), (z, c1)))
    fun o => ?_).congr S fun z c0 => ?_
  · cases o <;> exact tracks_pure S hρ _
  · rw [bind_map_left, map_eq_bind_pure_comp]
    rfl

end Runner

/-! ## The two stages -/

/-- **The first stage is run by `schemeRun`.** -/
theorem runOK_choose :
    RunOK S (m := SchemeComp S) (fun _ y => y) (fun _ y c => schemeRun S y c)
      (fun _ => PUnit.unit) (fun c => c) where
  pure_run _ _ := rfl
  bind_run a f x := schemeRun_bind S a f x
  draw_run samp x := by
    unfold schemeRun
    rw [roSim.run_liftM]
  inW_run prog T x := by
    rw [← inW_run_table S prog T x, Functor.map_map]

/-- The run of a program of the second stage: the handler of the ideal game with the state
of its signing oracle, then private coins and the table of the hash functions of the
scheme. -/
def mainRun (h : Party) (key : SigningKey S) (α : Type) (y : OracleComp (IdealSpec S) α)
    (x : SignState S × S.roSpec.QueryCache) : ProbComp (α × (SignState S × S.roSpec.QueryCache)) :=
  (fun z : (α × SignState S) × S.roSpec.QueryCache => (z.1.1, (z.1.2, z.2))) <$>
    schemeRun S ((simulateQ (idealImpl S h key) y).run x.1) x.2

/-- **The second stage is run by the handler of the ideal game and `schemeRun`.** -/
theorem runOK_main (h : Party) (key : SigningKey S) :
    RunOK S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y) (mainRun S h key)
      (fun x => x.1) (fun x => x.2) where
  pure_run _ _ := rfl
  bind_run a f x := by
    unfold mainRun
    rw [simulateQ_bind, StateT.run_bind, schemeRun_bind, map_bind, bind_map_left]
  draw_run samp x := by
    unfold mainRun
    rw [idealImpl_lift, schemeRun_bind]
    unfold schemeRun
    rw [roSim.run_liftM]
    simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
  inW_run prog T x := by
    unfold mainRun
    have key' := congrArg
      (fun mm => (fun w : (_ × SignState S) × WCache S => (w.1.1, (w.1.2, w.2))) <$> mm)
      (inW_main_run_table S h key prog T x.1 x.2)
    simp only [Functor.map_map] at key' ⊢
    exact key'

/-- **A signing query forwarded in the second stage** is the signing oracle of the ideal game
on its own state, as a computation of the scheme run in the world with the joined table. -/
theorem redImpl_fwd_tracks (h : Party) (key : SigningKey S) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)
    (rho : B32) (th : Option S.Rk) (n : ℕ) (q : SignQuery S) (s : RedState S)
    (hf : (decide (s.chosen = some n) && s.ph.isDone) = true) :
    Tracks S (mainRun S h key) (fun x => x.1) (fun x => x.2)
      ((redImpl S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y)
        (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
        h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s)
      (fun z c => (fun w : (SignQuery.Out S q × SignState S) × WCache S =>
          ((w.1.1, s), (w.1.2, w.2))) <$>
        worldRun S (liftS S ((signImpl S h key q).run z)) c) := by
  intro T x
  have e : ((redImpl S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y)
      (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
      h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s).run T =
      (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) (SignQuery.Out S q)) >>=
        fun a => (pure ((a, s), T) : OracleComp (IdealSpec S)
          (((World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) × RedState S) ×
            RedTable S)) := by
    change ((if (decide (s.chosen = some n) && s.ph.isDone) = true then _ else _) :
      StateT (RedTable S) (OracleComp (IdealSpec S)) _).run T = _
    rw [ite_eq_left hf]
    rfl
  have hL := liftS_run_table S ((signImpl S h key q).run x.1) T x.2
  refine Eq.trans ?_ (congrArg (fun mm => (fun w : (SignQuery.Out S q × SignState S) × WCache S =>
    (((w.1.1, s) : (World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) × RedState S),
      (w.1.2, w.2))) <$> mm) hL)
  rw [e]
  unfold mainRun
  rw [simulateQ_bind, StateT.run_bind]
  erw [idealImpl_sign S h key q x.1]
  erw [schemeRun_bind]
  simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, schemeRun]
  erw [map_bind]
  refine bind_congr fun w => ?_
  erw [map_pure]

end Group101Proof
