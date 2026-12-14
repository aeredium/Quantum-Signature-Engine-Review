import Group101Proof.Proof.RealGame

/-!
# The real game as one handler with a table, and a record kept beside it

`Proof/Plan.md`, R4, first part. The real game is a program over the oracles of the world that
runs the adversary against the honest party. The bad events of the plan speak of the honest
party's state, of the table of the hash and of what happened earlier in the run, together. Here
the game is put in the form in which such events can be stated and bounded:

* `gameImpl` is the honest party and the lazily sampled table as one handler: its state is the
  honest party's state and the table. `gameImpl_run` says that running the adversary against
  it is running the adversary against the honest party and then running the result with the
  table.
* `withRecord` adds a record to any handler: after each step the record is updated from the
  query, the state before, the answer and the state after. The handler does not read the
  record. `withRecord_forget` says that forgetting the record gives the run of the handler
  without it.
* `recordedGame` is the real game with a record, and `recordedGame_forget` says that forgetting
  the record gives the run of `realGame`.

One record is then used: the list of the random strings the honest party drew, one for each
ceremony it started (`drawnStrings`). `recordedGame_repeat_bound` bounds the fourth bad event
of the plan (hop G4) for the real game and every adversary within its budgets: two ceremonies
drew the same string with probability at most `nC * (nC / 2^256)`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ ρ : Type}

/-- **A handler with a record.** After each step the record is updated from the query, the
state before the step, the answer and the state after it. The handler itself does not read
the record. -/
def withRecord (impl : QueryImpl spec (StateT σ ProbComp))
    (upd : (t : ι) → σ → spec.Range t → σ → ρ → ρ) :
    QueryImpl spec (StateT (σ × ρ) ProbComp) where
  toFun t := StateT.mk fun s =>
    (impl t).run s.1 >>= fun w => pure (w.1, (w.2, upd t s.1 w.1 w.2 s.2))

/-- One step of a handler with a record. -/
theorem withRecord_run (impl : QueryImpl spec (StateT σ ProbComp))
    (upd : (t : ι) → σ → spec.Range t → σ → ρ → ρ) (t : ι) (s : σ) (r : ρ) :
    ((withRecord impl upd) t).run (s, r) =
      (impl t).run s >>= fun w => pure (w.1, (w.2, upd t s w.1 w.2 r)) := rfl

/-- **Forgetting the record gives the run without it.** -/
theorem withRecord_forget (impl : QueryImpl spec (StateT σ ProbComp))
    (upd : (t : ι) → σ → spec.Range t → σ → ρ → ρ) {α : Type} (oa : OracleComp spec α)
    (s : σ) (r : ρ) :
    (fun z : α × (σ × ρ) => (z.1, z.2.1)) <$> (simulateQ (withRecord impl upd) oa).run (s, r) =
      (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s r with
  | pure a => rfl
  | query_bind t k ih =>
    have hL : (simulateQ (withRecord impl upd)
        ((liftM (spec.query t) : OracleComp spec _) >>= k)).run (s, r) =
        ((withRecord impl upd) t).run (s, r) >>= fun w =>
          (simulateQ (withRecord impl upd) (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    have hR : (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
        (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [hL, hR, withRecord_run, bind_assoc, map_bind]
    refine bind_congr fun w => ?_
    rw [pure_bind]
    exact ih _ _ _

end Generic

variable (S : Scheme)

/-- **The honest party and the table as one handler.** A query of the adversary is answered by
the honest party (or passed on, when it is a query to an oracle of the world), and what the
honest party asks of the world is answered with private coins and the lazily sampled table.
The state is the honest party's state and the table. -/
def gameImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    QueryImpl (World S + honestSpec S)
      (StateT (HonestState S × (S.roSpec + cerSpec S).QueryCache) ProbComp) where
  toFun t := StateT.mk fun s =>
    (fun p : ((World S + honestSpec S).Range t × HonestState S) ×
        (S.roSpec + cerSpec S).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
      worldRun S ((realImpl S h lpk lsk t).run s.1) s.2

/-- One step of that handler. -/
theorem gameImpl_step (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (st : HonestState S)
    (c : (S.roSpec + cerSpec S).QueryCache) :
    ((gameImpl S h lpk lsk) t).run (st, c) =
      (fun p : ((World S + honestSpec S).Range t × HonestState S) ×
          (S.roSpec + cerSpec S).QueryCache => (p.1.1, (p.1.2, p.2))) <$>
        worldRun S ((realImpl S h lpk lsk t).run st) c := rfl

/-- **Running against the one handler is running against the honest party, then with the
table.** -/
theorem gameImpl_run (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (st : HonestState S)
    (c : (S.roSpec + cerSpec S).QueryCache) :
    (simulateQ (gameImpl S h lpk lsk) oa).run (st, c) =
      (fun p : (α × HonestState S) × (S.roSpec + cerSpec S).QueryCache =>
          (p.1.1, (p.1.2, p.2))) <$>
        worldRun S ((simulateQ (realImpl S h lpk lsk) oa).run st) c := by
  induction oa using OracleComp.inductionOn generalizing st c with
  | pure a => rfl
  | query_bind t k ih =>
    have hL : (simulateQ (gameImpl S h lpk lsk)
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k)).run (st, c) =
        ((gameImpl S h lpk lsk) t).run (st, c) >>= fun w =>
          (simulateQ (gameImpl S h lpk lsk) (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    have hR : (simulateQ (realImpl S h lpk lsk)
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k)).run st =
        (realImpl S h lpk lsk t).run st >>= fun p =>
          (simulateQ (realImpl S h lpk lsk) (k p.1)).run p.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [hL, hR, gameImpl_step]
    unfold worldRun
    rw [run_bind_eq, bind_map_left, map_bind]
    refine bind_congr fun p => ?_
    exact ih p.1.1 p.1.2 p.2

/-! ## The real game with a record -/

variable {ρ : Type}

/-- **The real game with a record.** Key generation of the long-term signature, the adversary
against the honest party and the table with the record kept beside them, and the check of the
forgery. The result is the outcome, the final table and the final record. -/
def recordedGame (A : Adversary S)
    (upd : (t : (World S + honestSpec S).Domain) →
      HonestState S × (S.roSpec + cerSpec S).QueryCache → (World S + honestSpec S).Range t →
      HonestState S × (S.roSpec + cerSpec S).QueryCache → ρ → ρ) (r₀ : ρ) :
    ProbComp (Bool × (S.roSpec + cerSpec S).QueryCache × ρ) :=
  worldRun S (liftS S S.mldsa.keygen) ∅ >>= fun kz =>
    (simulateQ (withRecord (gameImpl S A.honest kz.1.1 kz.1.2) upd) (A.main kz.1.1)).run
        ((HonestState.init S, kz.2), r₀) >>= fun z =>
      worldRun S (isForgery S z.2.1.1 z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2) z.2.1.2 >>= fun w =>
        pure (w.1, w.2, z.2.2)

/-- **Forgetting the record gives the real game**: the outcome and the final table of the game
with a record are those of the run of `realGame`, whatever the record is. -/
theorem recordedGame_forget (A : Adversary S)
    (upd : (t : (World S + honestSpec S).Domain) →
      HonestState S × (S.roSpec + cerSpec S).QueryCache → (World S + honestSpec S).Range t →
      HonestState S × (S.roSpec + cerSpec S).QueryCache → ρ → ρ) (r₀ : ρ) :
    (fun x : Bool × (S.roSpec + cerSpec S).QueryCache × ρ => (x.1, x.2.1)) <$>
        recordedGame S A upd r₀ =
      worldRun S (realGame S A) ∅ := by
  unfold recordedGame realGame
  rw [worldRun_bind, map_bind]
  refine bind_congr fun kz => ?_
  obtain ⟨⟨lpk, lsk⟩, c⟩ := kz
  have h1 := withRecord_forget (gameImpl S A.honest lpk lsk) upd (A.main lpk)
    (HonestState.init S, c) r₀
  rw [gameImpl_run] at h1
  have h2 : worldRun S ((simulateQ (realImpl S A.honest lpk lsk) (A.main lpk)).run
        (HonestState.init S)) c =
      (fun z : ((ℕ × S.Msg × S.Ctx × S.Sig) ×
          (HonestState S × (S.roSpec + cerSpec S).QueryCache) × ρ) => ((z.1, z.2.1.1), z.2.1.2)) <$>
        (simulateQ (withRecord (gameImpl S A.honest lpk lsk) upd) (A.main lpk)).run
          ((HonestState.init S, c), r₀) := by
    have h3 := congrArg (fun m => (fun p : (ℕ × S.Msg × S.Ctx × S.Sig) ×
      (HonestState S × (S.roSpec + cerSpec S).QueryCache) => ((p.1, p.2.1), p.2.2)) <$> m) h1
    simp only [Functor.map_map] at h3
    rw [h3]
    exact (id_map _).symm
  change _ = worldRun S ((simulateQ (realImpl S A.honest lpk lsk) (A.main lpk)).run
    (HonestState.init S) >>= fun x => isForgery S x.2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) c
  rw [worldRun_bind, h2, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  simp only [map_bind, map_pure]
  exact bind_pure _

/-! ## The strings the honest party drew -/

/-- The record after a `start` step, as a function of where the ceremony stood and where it
stands: when the step takes the ceremony from not started to round 1 sent, the string `r_h`
that the honest party drew is added. -/
def afterStart (rec : List B32) : CerState S → CerState S → List B32
  | .idle, .sent1 _ _ _ r _ => r :: rec
  | _, _ => rec

/-- **The record of the honest party's random strings.** When a `start` query takes a ceremony
from not started to round 1 sent, the string `r_h` that the honest party drew for it is added
to the list. Nothing else changes the list. -/
def drawnStrings : (t : (World S + honestSpec S).Domain) →
    HonestState S × (S.roSpec + cerSpec S).QueryCache → (World S + honestSpec S).Range t →
    HonestState S × (S.roSpec + cerSpec S).QueryCache → List B32 → List B32
  | .inr (.inl (.start n _ _ _)), s, _, s', rec => afterStart S rec (s.1.cer n) (s'.1.cer n)
  | _, _, _, _, rec => rec

/-- The record grows by at most one string at a `start` step. -/
theorem afterStart_length (rec : List B32) (cs cs' : CerState S) :
    (afterStart S rec cs cs').length ≤ rec.length + 1 := by
  cases cs <;> cases cs' <;> simp [afterStart]

/-- A step adds at most one string, and only a `start` query adds one. -/
theorem drawnStrings_length (t : (World S + honestSpec S).Domain)
    (s : HonestState S × (S.roSpec + cerSpec S).QueryCache) (u : (World S + honestSpec S).Range t)
    (s' : HonestState S × (S.roSpec + cerSpec S).QueryCache) (rec : List B32) :
    (drawnStrings S t s u s' rec).length ≤
      rec.length + if isCeremonyStart S t = true then 1 else 0 := by
  rcases t with w | q | sq
  · simp [drawnStrings]
  · cases q <;> simp only [drawnStrings, isCeremonyStart] <;> simp
    exact afterStart_length S _ _ _
  · simp [drawnStrings]

/-- A query that is not a `start` leaves the list as it is. -/
theorem drawnStrings_of_not_start (t : (World S + honestSpec S).Domain)
    (ht : ¬ isCeremonyStart S t = true)
    (s : HonestState S × (S.roSpec + cerSpec S).QueryCache) (u : (World S + honestSpec S).Range t)
    (s' : HonestState S × (S.roSpec + cerSpec S).QueryCache) (rec : List B32) :
    drawnStrings S t s u s' rec = rec := by
  rcases t with w | q | sq
  · rfl
  · cases q
    · exact absurd rfl ht
    all_goals rfl
  · rfl

/-- A ceremony query, as the honest party's step in the ceremony it names. -/
theorem realImpl_apply_cer (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S)
    (st : HonestState S) :
    (realImpl S h lpk lsk (Sum.inr (Sum.inl q))).run st =
      cerStep S h lpk lsk q (st.cer q.handle) >>= fun ac =>
        pure (ac.1, ({ st with cer := Function.update st.cer q.handle ac.2 } : HonestState S)) :=
  rfl

/-- The `start` step of a ceremony that is not started, spelled out: the context, the two draws,
the commitment. -/
theorem cerStep_start_idle (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) :
    cerStep S h lpk lsk (.start n cid group lpks) .idle =
      ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩ >>= fun ctx =>
        (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun r =>
            hCommitR S ctx h r >>= fun c =>
              pure (some c, CerState.sent1 (Function.update lpks h lpk) ctx k r c) := by
  simp only [cerStep, round1, bind_assoc, pure_bind]
  rfl

/-- A uniform string falls in a list of `m` strings with probability at most `m / 2^256`; so
does any event that cannot happen when it does not. -/
theorem prEvent_uniform_mem_le {β : Type} (rec : List B32) (f : B32 → ProbComp β)
    (bad : β → Prop) (h : ∀ r, r ∉ rec → ∀ z ∈ support (f r), ¬ bad z) :
    Pr{let z ← ($ᵗ B32 : ProbComp B32) >>= f}[bad z] ≤
      (rec.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine (prEvent_bind_le_prEvent_of_support _ f (fun r => r ∈ rec) bad fun r _ hr =>
    prEvent_eq_zero_of_forall_mem_support _ _ (h r hr)).trans ?_
  refine le_trans (prEvent_mono_of_support _ _ (fun r => ∃ y ∈ rec.toFinset, r = y)
    fun r _ hr => ⟨r, List.mem_toFinset.mpr hr, rfl⟩) ?_
  refine (prEvent_exists_finset_le_card_mul (ε := (2 ^ 256 : ℝ≥0∞)⁻¹) rec.toFinset
    ($ᵗ B32 : ProbComp B32) (fun y r => r = y) fun y _ => ?_).trans ?_
  · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast]
  · have hcard : rec.toFinset.card ≤ rec.length := List.toFinset_card_le rec
    gcongr



/-- A draw, run with the table, leaves the table as it is. -/
theorem worldRun_liftM {α : Type} (x : ProbComp α) (c : (S.roSpec + cerSpec S).QueryCache) :
    worldRun S (liftM x : OracleComp (World S) α) c = (fun a => (a, c)) <$> x :=
  roSim.run_liftM _ x c

/-- A value, run with the table, is the value and the table. -/
theorem worldRun_pure {α : Type} (a : α) (c : (S.roSpec + cerSpec S).QueryCache) :
    worldRun S (pure a : OracleComp (World S) α) c = pure (a, c) := rfl


/-- An event of a program that ends by returning a function of its last value. -/
theorem prEvent_bind_pure_eq {α β : Type} (M : ProbComp α) (f : α → β) (p : β → Prop) :
    Pr{let z ← M >>= fun w => (pure (f w) : ProbComp β)}[p z] = Pr{let w ← M}[p (f w)] := by
  rw [bind_pure_comp, Functor.map_map]

/-- **A string drawn in the middle of a step.** A program of the world runs two stages, draws
32 uniform bytes and runs on. If the event cannot happen when the bytes are outside a list of
`m` strings, it happens with probability at most `m / 2^256`. -/
theorem worldRun_draw_bound {α₁ α₂ γ : Type} (P₁ : OracleComp (World S) α₁)
    (P₂ : α₁ → OracleComp (World S) α₂) (F : α₁ → α₂ → B32 → OracleComp (World S) γ)
    (bad : γ × (S.roSpec + cerSpec S).QueryCache → Prop) (rec : List B32)
    (hF : ∀ a b r, r ∉ rec → ∀ c', ∀ z ∈ support (worldRun S (F a b r) c'), ¬ bad z)
    (c : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z ← worldRun S (P₁ >>= fun a => P₂ a >>= fun b =>
        (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun r => F a b r) c}[
      bad z] ≤ (rec.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [worldRun_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun x _ => ?_
  rw [worldRun_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y _ => ?_
  rw [worldRun_bind, worldRun_liftM, bind_map_left]
  exact prEvent_uniform_mem_le rec _ bad fun r hr z hz => hF x.1 y.1 r hr y.2 z hz

/-- Returning a function of the last value, mapping and going on is going on with the composed
function. -/
theorem map_bind_pure_bind {α β γ δ : Type} (X : ProbComp α) (g : α → β) (f : β → γ)
    (K : γ → ProbComp δ) :
    (f <$> (X >>= fun x => (pure (g x) : ProbComp β))) >>= K = X >>= fun x => K (f (g x)) := by
  simp

/-- **A `start` step repeats an earlier string with probability at most `m / 2^256`**, where
`m` is the number of strings drawn so far and no two of them are equal. -/
theorem start_step_repeat (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (st : HonestState S)
    (c : (S.roSpec + cerSpec S).QueryCache) (rec : List B32) (hrec : rec.Nodup) :
    Pr{let z ← ((withRecord (gameImpl S h lpk lsk) (drawnStrings S))
        (Sum.inr (Sum.inl (.start n cid group lpks)))).run ((st, c), rec)}[¬ z.2.2.Nodup] ≤
      (rec.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  -- the event reads only where the ceremony stands after the step
  have key : Pr{let z ← ((withRecord (gameImpl S h lpk lsk) (drawnStrings S))
        (Sum.inr (Sum.inl (.start n cid group lpks)))).run ((st, c), rec)}[¬ z.2.2.Nodup] =
      Pr{let x ← worldRun S (cerStep S h lpk lsk (.start n cid group lpks) (st.cer n)) c}[
        ¬ (afterStart S rec (st.cer n) x.1.2).Nodup] := by
    have e1 : ((withRecord (gameImpl S h lpk lsk) (drawnStrings S))
        (Sum.inr (Sum.inl (.start n cid group lpks)))).run ((st, c), rec) =
        worldRun S (cerStep S h lpk lsk (.start n cid group lpks) (st.cer n)) c >>= fun x =>
          (pure (x.1.1, (((⟨Function.update st.cer n x.1.2, st.sign⟩ : HonestState S), x.2),
            afterStart S rec (st.cer n) x.1.2)) : ProbComp _) := by
      have h1 := worldRun_bind S (cerStep S h lpk lsk (.start n cid group lpks) (st.cer n))
        (fun ac => (pure (ac.1, (⟨Function.update st.cer n ac.2, st.sign⟩ : HonestState S)) :
          OracleComp (World S) _)) c
      refine (congrArg (fun M =>
        ((fun p : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.start n cid group lpks))) ×
            HonestState S) × (S.roSpec + cerSpec S).QueryCache => (p.1.1, (p.1.2, p.2))) <$> M) >>=
          fun w => (pure (w.1, (w.2, drawnStrings S (Sum.inr (Sum.inl (.start n cid group lpks)))
            (st, c) w.1 w.2 rec)) : ProbComp _)) h1).trans ?_
      refine (map_bind_pure_bind _ _ _ _).trans (bind_congr fun x => ?_)
      exact congrArg (fun l => (pure (x.1.1,
        ((⟨Function.update st.cer n x.1.2, st.sign⟩ : HonestState S), x.2), l) : ProbComp _))
        (congrArg (afterStart S rec (st.cer n)) (Function.update_self n x.1.2 st.cer))
    rw [e1]
    exact prEvent_bind_pure_eq _ _ _
  rw [key]
  rcases hst : st.cer n with _ | _ | _ | _ | _ | _ | _
  case idle =>
    rw [cerStep_start_idle]
    refine worldRun_draw_bound S _ _ _ _ rec (fun ctx k r hr c' z hz => ?_) c
    have hz' := (congrArg (fun m => z ∈ support m) (worldRun_bind S _ _ c')).mp hz
    obtain ⟨y, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hz'
    have hy' : z ∈ support (pure ((some y.1,
        CerState.sent1 (Function.update lpks h lpk) ctx k r y.1), y.2) :
        ProbComp ((CerQuery.Out S (.start n cid group lpks) × CerState S) ×
          (S.roSpec + cerSpec S).QueryCache)) := hy
    rw [support_pure, Set.mem_singleton_iff] at hy'
    rw [hy']
    intro hbad
    exact hbad (List.nodup_cons.mpr ⟨hr, hrec⟩)
  all_goals
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hbad => ?_) zero_le
    exact hbad hrec

/-- **Two ceremonies draw the same string with probability at most `nC * (nC / 2^256)`**, in any
run against the honest party and the table with the record of the drawn strings, for a program
that starts at most `nC` ceremonies. -/
theorem recorded_run_repeat_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {nC : ℕ}
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC) (st : HonestState S)
    (c : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z ← (simulateQ (withRecord (gameImpl S h lpk lsk) (drawnStrings S)) oa).run
        ((st, c), [])}[¬ z.2.2.Nodup] ≤
      (nC : ℝ≥0∞) * ((nC : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  have hstep : ∀ (t : (World S + honestSpec S).Domain)
      (s : (HonestState S × (S.roSpec + cerSpec S).QueryCache) × List B32),
      ∀ z ∈ support (((withRecord (gameImpl S h lpk lsk) (drawnStrings S)) t).run s),
        z.2.2 = drawnStrings S t s.1 z.1 z.2.1 s.2 := by
    intro t s z hz
    obtain ⟨s1, rec⟩ := s
    rw [withRecord_run] at hz
    obtain ⟨w, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
  have key := step_bad_bound (withRecord (gameImpl S h lpk lsk) (drawnStrings S))
    (fun s => ¬ s.2.Nodup) (fun s => s.2.length) (fun t => isCeremonyStart S t = true)
    ((2 ^ 256 : ℝ≥0∞)⁻¹) (fun t s hs => ?_) (fun t s z hz => ?_) oa hC ((st, c), [])
    (by simp)
  · simpa using key
  · have hnd : s.2.Nodup := not_not.mp hs
    by_cases ht : isCeremonyStart S t = true
    · rw [ite_eq_left ht]
      obtain ⟨⟨st', c'⟩, rec⟩ := s
      rcases t with w | q | sq
      · exact absurd ht Bool.false_ne_true
      · cases q with
        | start n cid group lpks =>
          exact start_step_repeat S h lpk lsk n cid group lpks st' c' rec hnd
        | round2 n c'' => exact absurd ht Bool.false_ne_true
        | round3 n r => exact absurd ht Bool.false_ne_true
        | round4 n d => exact absurd ht Bool.false_ne_true
        | round5 n t' s' => exact absurd ht Bool.false_ne_true
      · exact absurd ht Bool.false_ne_true
    · rw [ite_eq_right ht]
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_)
      rw [hstep t s z hz, drawnStrings_of_not_start S t ht] at hbad
      exact hbad hnd
  · rw [hstep t s z hz]
    exact drawnStrings_length S t s.1 z.1 z.2.1 s.2

/-- **The fourth bad event of the plan, for the real game** (hop G4). For every adversary within
its budgets, in the real game with the record of the honest party's random strings, two
ceremonies drew the same string with probability at most `nC * (nC / 2^256)`. -/
theorem recordedGame_repeat_bound (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    Pr{let x ← recordedGame S A (drawnStrings S) []}[¬ x.2.2.Nodup] ≤
      (nC : ℝ≥0∞) * ((nC : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold recordedGame
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kz _ => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun z => ¬ z.2.2.Nodup) _
    fun z _ hz => ?_).trans
    (recorded_run_repeat_bound S A.honest kz.1.1 kz.1.2 (A.main kz.1.1) (hA kz.1.1).2.1
      (HonestState.init S) kz.2)
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun x hx hbad => ?_
  obtain ⟨w, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hx
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw] at hbad
  exact hbad (not_not.mp hz)

end Group101Proof
