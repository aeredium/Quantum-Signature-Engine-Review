import Group101Proof.Proof.CutAgain
import Group101Proof.Proof.StartIndex

/-!
# The real game with a list of its hash queries and a count of its start queries

`Proof/Plan.md`, section 8, findings F8 and F9, and section 9. The events that are followed
through the hops (no two commitments with one answer; no opening asked after its commitment)
are read on the table of the hash, and the stages of a hop are programs over the oracles of the
world, which cannot read the table. So the game is put through a handler that keeps, beside the
honest party's state:

* the list of the queries to `H` at which a commitment of the adversary can be opened, with
  their answers, whoever asked them, newest first (`logged`, `logW`, `LogState.log`);
* the count of the start queries and, for each handle, the number of the start query that
  opened its ceremony (`LogState.sr`);
* each commitment the adversary handed to the honest party, with the list as it stood when the
  honest party had answered (`LogState.vals`).

`logImpl` is that handler and `logGame` the real game played against it. Forgetting what was
added gives the honest party (`logImpl_forget`) and the real game (`logGame_forget`,
`logGame_run_forget`).

Two general tools are here as well: a handler seen through a map on its state
(`simulateQ_run_map_state`), and any handler over the oracles of the world joined with the
table as one handler (`tabOf`, `tabOf_run`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ σ' : Type} {m : Type → Type} [Monad m]
  [LawfulMonad m]

/-- One step of a run against a handler with a state. -/
theorem simulateQ_run_query_bind (impl : QueryImpl spec (StateT σ m)) {α : Type} (t : ι)
    (k : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
      (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  rfl

/-- **A handler seen through a map on its state.** If every step of `impl'`, with the map `f`
applied to the state it ends in, is the step of `impl` from the mapped state, then so is every
run. -/
theorem simulateQ_run_map_state (impl' : QueryImpl spec (StateT σ' m))
    (impl : QueryImpl spec (StateT σ m)) (f : σ' → σ)
    (hstep : ∀ t s, (fun w : spec.Range t × σ' => (w.1, f w.2)) <$> (impl' t).run s =
      (impl t).run (f s))
    {α : Type} (oa : OracleComp spec α) (s : σ') :
    (fun z : α × σ' => (z.1, f z.2)) <$> (simulateQ impl' oa).run s =
      (simulateQ impl oa).run (f s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, simulateQ_pure]
    change (fun z : α × σ' => (z.1, f z.2)) <$> (pure (a, s) : m (α × σ')) = pure (a, f s)
    rw [map_pure]
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, map_bind, ← hstep, bind_map_left]
    exact bind_congr fun w => ih w.1 w.2

end Generic

variable (S : Scheme)

/-! ## Any handler over the oracles of the world, joined with the table -/

section Tab

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **A handler and the table as one handler.** What the handler asks of the world is answered
with private coins and the lazily sampled table; the state is the handler's state and the
table. -/
def tabOf (impl : QueryImpl spec (StateT σ (OracleComp (World S)))) :
    QueryImpl spec (StateT (σ × WCache S) ProbComp) where
  toFun t := StateT.mk fun s =>
    (fun p : (spec.Range t × σ) × WCache S => (p.1.1, (p.1.2, p.2))) <$>
      worldRun S ((impl t).run s.1) s.2

/-- One step of that handler. -/
theorem tabOf_step (impl : QueryImpl spec (StateT σ (OracleComp (World S)))) (t : ι) (st : σ)
    (c : WCache S) :
    ((tabOf S impl) t).run (st, c) =
      (fun p : (spec.Range t × σ) × WCache S => (p.1.1, (p.1.2, p.2))) <$>
        worldRun S ((impl t).run st) c := rfl

/-- **Running against the joined handler is running against the handler, then with the
table.** -/
theorem tabOf_run (impl : QueryImpl spec (StateT σ (OracleComp (World S)))) {α : Type}
    (oa : OracleComp spec α) (st : σ) (c : WCache S) :
    (simulateQ (tabOf S impl) oa).run (st, c) =
      (fun p : (α × σ) × WCache S => (p.1.1, (p.1.2, p.2))) <$>
        worldRun S ((simulateQ impl oa).run st) c := by
  induction oa using OracleComp.inductionOn generalizing st c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, tabOf_step]
    unfold worldRun
    rw [run_bind_eq, bind_map_left, map_bind]
    refine bind_congr fun p => ?_
    exact ih p.1.1 p.1.2 p.2

/-- The honest party and the table as one handler is the case of the honest party. -/
theorem gameImpl_eq_tabOf (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    gameImpl S h lpk lsk = tabOf S (realImpl S h lpk lsk) := rfl

end Tab

/-! ## The list of the queries to the hash of the ceremony -/

/-- The queries to `H` asked so far with their answers, newest first. -/
abbrev HLog : Type := List ((q : HashQuery S) × (cerSpec S).Range q)

/-- **Which queries to `H` are written to the list**: those under the labels `COMMIT-R` and
`COMMIT-T` for a party other than the honest one. These are the inputs at which the adversary
can open a commitment of its own, whoever asks them. The honest party's own commitments are
not written: no event that is followed reads them, and in the hops they are the answers that
are written into the table late. -/
def logged (h : Party) : HashQuery S → Bool
  | .commitR _ i _ => decide (i ≠ h)
  | .commitT _ i _ => decide (i ≠ h)
  | _ => false

/-- The list after a query to an oracle of the world that was answered with `u`. -/
def logPush (h : Party) : (t : (World S).Domain) → (World S).Range t → HLog S → HLog S
  | .inl _, _, l => l
  | .inr (.inl _), _, l => l
  | .inr (.inr q), u, l =>
    if logged S h q = true then (⟨q, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) :: l else l

/-- **The oracles of the world, passed on, with the queries to `H` that are followed written
to the list.** -/
def logW (h : Party) : QueryImpl (World S) (StateT (HLog S) (OracleComp (World S))) where
  toFun t := fun l =>
    (liftM ((World S).query t) : OracleComp (World S) _) >>= fun u =>
      pure (u, logPush S h t u l)

/-- One step of the list: the query is asked and its answer written. -/
theorem logW_apply (h : Party) (t : (World S).Domain) (l : HLog S) :
    (logW S h t).run l =
      (liftM ((World S).query t) : OracleComp (World S) _) >>= fun u =>
        pure (u, logPush S h t u l) := rfl

/-- **Forgetting the list gives the program.** -/
theorem logW_fst (h : Party) {α : Type} (x : OracleComp (World S) α) (l : HLog S) :
    Prod.fst <$> (simulateQ (logW S h) x).run l = x := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, logW_apply, map_bind, bind_assoc]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    exact ih u _

/-- A run of two programs with the list is the run of the first followed by the run of the
second from the list the first left. -/
theorem logW_run_bind (h : Party) {α β : Type} (x : OracleComp (World S) α)
    (f : α → OracleComp (World S) β) (l : HLog S) :
    (simulateQ (logW S h) (x >>= f)).run l =
      (simulateQ (logW S h) x).run l >>= fun w => (simulateQ (logW S h) (f w.1)).run w.2 := by
  rw [simulateQ_bind, StateT.run_bind]

/-- **The run with the table, the list forgotten, is the run of the program.** -/
theorem worldRun_logW_fst (h : Party) {α : Type} (x : OracleComp (World S) α) (l : HLog S)
    (c : WCache S) :
    (fun y : (α × HLog S) × WCache S => (y.1.1, y.2)) <$>
        worldRun S ((simulateQ (logW S h) x).run l) c =
      worldRun S x c := by
  rw [← worldRun_map, logW_fst]

/-! ## The state of the game with the list -/

/-- **What the game with the list holds**: the honest party's state; the count of the start
queries with the number of the start query that opened each ceremony; the list of the queries
to `H`; and the commitments the adversary handed over, each with the list as it stood when the
honest party had answered. -/
structure LogState where
  /-- The honest party. -/
  hon : HonestState S
  /-- The start queries so far, and which of them opened each ceremony. -/
  sr : StartRec
  /-- The queries to `H` so far, newest first. -/
  log : HLog S
  /-- The commitments handed over, with the list of that moment. -/
  vals : List (B32 × HLog S)

/-- Nothing started, with a given list. -/
def LogState.init (l : HLog S) : LogState S :=
  ⟨HonestState.init S, ⟨fun _ => none, 0⟩, l, []⟩

/-- The commitments after a ceremony step, from the query and from how far the ceremony had
come and has come: an answered round 2 query adds the two `c_j` of the other parties, an
answered round 4 query the two `d_j`, with the list `l`. -/
def logVals (h : Party) (l : HLog S) (vals : List (B32 × HLog S)) (q : CerQuery S)
    (a b : ℕ) : List (B32 × HLog S) :=
  match q with
  | .round2 _ v => if a = 1 ∧ b = 2 then (v (h + 1), l) :: (v (h + 2), l) :: vals else vals
  | .round4 _ v => if a = 3 ∧ b = 4 then (v (h + 1), l) :: (v (h + 2), l) :: vals else vals
  | _ => vals

/-- The state after a step, from the query, the state before, the honest party's state after
and the list after. -/
def logAfter (h : Party) :
    (t : (World S + honestSpec S).Domain) → LogState S → HonestState S → HLog S → LogState S
  | .inr (.inl q), s, hon', l' =>
    ⟨hon', startAdd S s.sr q (s.hon.cer q.handle), l',
      logVals S h l' s.vals q (cerRank S (s.hon.cer q.handle)) (cerRank S (hon'.cer q.handle))⟩
  | .inl _, s, hon', l' => ⟨hon', s.sr, l', s.vals⟩
  | .inr (.inr _), s, hon', l' => ⟨hon', s.sr, l', s.vals⟩

theorem logAfter_hon (h : Party) (t : (World S + honestSpec S).Domain) (s : LogState S)
    (hon' : HonestState S) (l' : HLog S) : (logAfter S h t s hon' l').hon = hon' := by
  rcases t with w | q | sq <;> rfl

theorem logAfter_log (h : Party) (t : (World S + honestSpec S).Domain) (s : LogState S)
    (hon' : HonestState S) (l' : HLog S) : (logAfter S h t s hon' l').log = l' := by
  rcases t with w | q | sq <;> rfl

/-- **The honest party with the list and the counts.** A query is answered as the honest party
answers it (or passed on, when it is a query to an oracle of the world); the queries to `H`
that this causes are written to the list; then the counts and the commitments are brought up to
date. The answer does not depend on what was added. -/
def logImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    QueryImpl (World S + honestSpec S) (StateT (LogState S) (OracleComp (World S))) where
  toFun t := fun s =>
    (simulateQ (logW S h) ((realImpl S h lpk lsk t).run s.hon)).run s.log >>= fun w =>
      pure (w.1.1, logAfter S h t s w.1.2 w.2)

/-- One step of that handler. -/
theorem logImpl_apply (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    (logImpl S h lpk lsk t).run s =
      (simulateQ (logW S h) ((realImpl S h lpk lsk t).run s.hon)).run s.log >>= fun w =>
        pure (w.1.1, logAfter S h t s w.1.2 w.2) := rfl

/-- One step, with what was added forgotten, is the honest party's step. -/
theorem logImpl_step_forget (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    (fun w : (World S + honestSpec S).Range t × LogState S => (w.1, w.2.hon)) <$>
        (logImpl S h lpk lsk t).run s =
      (realImpl S h lpk lsk t).run s.hon := by
  rw [logImpl_apply, map_bind]
  have e : ∀ w : ((World S + honestSpec S).Range t × HonestState S) × HLog S,
      (fun w : (World S + honestSpec S).Range t × LogState S => (w.1, w.2.hon)) <$>
          (pure (w.1.1, logAfter S h t s w.1.2 w.2) :
            OracleComp (World S) ((World S + honestSpec S).Range t × LogState S)) =
        pure w.1 := by
    intro w
    rw [map_pure, logAfter_hon]
  simp only [e]
  exact (map_eq_bind_pure_comp _ _ _).symm.trans (logW_fst S _ _ _)

/-- **Forgetting what was added gives the run against the honest party.** -/
theorem logImpl_forget (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) :
    (fun z : α × LogState S => (z.1, z.2.hon)) <$>
        (simulateQ (logImpl S h lpk lsk) oa).run s =
      (simulateQ (realImpl S h lpk lsk) oa).run s.hon :=
  simulateQ_run_map_state (logImpl S h lpk lsk) (realImpl S h lpk lsk) LogState.hon
    (logImpl_step_forget S h lpk lsk) oa s

/-! ## The real game with the list -/

/-- **The real game with the list.** Key generation of the long-term signature, the adversary
against the honest party, and the check of the forgery, with the list kept. The result is whether the output is a forgery, the handle of the ceremony the adversary
named, and the final state. -/
def logGame (A : Adversary S) : OracleComp (World S) (Bool × ℕ × LogState S) :=
  (simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run [] >>= fun kp =>
    (simulateQ (logImpl S A.honest kp.1.1 kp.1.2) (A.main kp.1.1)).run
        (LogState.init S kp.2) >>= fun z =>
      (simulateQ (logW S A.honest)
          (isForgery S z.2.hon z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)).run z.2.log >>= fun w =>
        pure (w.1, z.1.1, ({ z.2 with log := w.2 } : LogState S))

/-- **Forgetting the list and the counts gives the real game.** -/
theorem logGame_forget (A : Adversary S) :
    (fun x : Bool × ℕ × LogState S => x.1) <$> logGame S A = realGame S A := by
  unfold logGame realGame
  rw [map_bind]
  have hk := logW_fst S A.honest (liftS S S.mldsa.keygen) []
  conv_rhs => rw [← hk]
  rw [bind_map_left]
  refine bind_congr fun kp => ?_
  rw [map_bind]
  have hrun := logImpl_forget S A.honest kp.1.1 kp.1.2 (A.main kp.1.1) (LogState.init S kp.2)
  change _ = (simulateQ (realImpl S A.honest kp.1.1 kp.1.2) (A.main kp.1.1)).run
    (HonestState.init S) >>= fun x => isForgery S x.2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
  have hinit : (LogState.init S kp.2).hon = HonestState.init S := rfl
  rw [← hinit, ← hrun, bind_map_left]
  refine bind_congr fun z => ?_
  rw [map_bind]
  simp only [map_pure]
  exact (map_eq_bind_pure_comp _ _ _).symm.trans (logW_fst S _ _ _)

/-- **The run of the game with the list, with what was added forgotten, is the run of the real
game**: the same outcome and the same final table. -/
theorem logGame_run_forget (A : Adversary S) (c : WCache S) :
    (fun z : (Bool × ℕ × LogState S) × WCache S => (z.1.1, z.2)) <$>
        worldRun S (logGame S A) c =
      worldRun S (realGame S A) c := by
  rw [← logGame_forget, worldRun_map]

end Group101Proof
