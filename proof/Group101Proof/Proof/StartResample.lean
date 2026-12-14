import Group101Proof.Proof.GuessGame

/-!
# The private value may be drawn again after the start step

`Proof/Plan.md`, section 9, finding F12. The honest party draws its private value in the
middle of its answer to the start query, and nothing else of that answer depends on it. So
after the answer to a start query of a ceremony that was not started, drawing the private
value again and putting it into the state gives every event the same probability
(`start_step_resample`). With `log_frame_private` this brings the draw of the private value to
the round 3 query, where the first hop needs it.

* `logW_run_liftM_bind`: a draw passes the list as it is.
* `worldRun_resample`: the general statement, for a value drawn between two programs and
  only put into what is returned.
* `logImpl_start_idle`: the answer to a start query of a ceremony that is not started, with
  the list, spelled out.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **A draw passes the list as it is.** -/
theorem logW_run_liftM_bind (h : Party) {α β : Type} (x : ProbComp α)
    (K : α → OracleComp (World S) β) (l : HLog S) :
    (simulateQ (logW S h) ((liftM x : OracleComp (World S) α) >>= K)).run l =
      (liftM x : OracleComp (World S) α) >>= fun a => (simulateQ (logW S h) (K a)).run l := by
  have e : ∀ {γ : Type} (y : ProbComp γ),
      (liftM y : OracleComp (World S) γ) = liftComp y (World S) := fun _ => rfl
  rw [e]
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [liftComp_pure, pure_bind, pure_bind]
  | query_bind i k ih =>
    rw [liftComp_bind, bind_assoc, bind_assoc, liftComp_liftM_query]
    change (simulateQ (logW S h)
      ((liftM ((World S).query (Sum.inl i)) : OracleComp (World S) _) >>= fun u =>
        liftComp (k u) (World S) >>= K)).run l = _
    rw [simulateQ_run_query_bind, logW_apply, bind_assoc]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    exact ih u

/-- **A value that is only put into what is returned may be drawn again.** A program runs a
first part, draws a value, runs a second part that does not read the value, and returns a
function `f` of the three. If `g` puts another value in the place of the drawn one, then
drawing a value again after the run and putting it in gives every event the same
probability. -/
theorem worldRun_resample {α β γ X : Type} (P1 : OracleComp (World S) α) (samp : ProbComp X)
    (P2 : α → OracleComp (World S) β) (f : α → X → β → γ) (g : X → γ → γ)
    (hg : ∀ a x x' b, g x' (f a x b) = f a x' b) (c : WCache S)
    (F : γ × WCache S → ProbComp Prop) :
    prEvent (worldRun S (P1 >>= fun a => (liftM samp : OracleComp (World S) X) >>= fun x =>
        P2 a >>= fun b => pure (f a x b)) c >>= F) =
      prEvent (worldRun S (P1 >>= fun a => (liftM samp : OracleComp (World S) X) >>= fun x =>
        P2 a >>= fun b => pure (f a x b)) c >>= fun y =>
          samp >>= fun x' => F (g x' y.1, y.2)) := by
  have e : worldRun S (P1 >>= fun a => (liftM samp : OracleComp (World S) X) >>= fun x =>
        P2 a >>= fun b => pure (f a x b)) c =
      worldRun S P1 c >>= fun a => samp >>= fun x => worldRun S (P2 a.1) a.2 >>= fun b =>
        pure (f a.1 x b.1, b.2) := by
    rw [worldRun_bind]
    refine bind_congr fun a => ?_
    rw [worldRun_bind, worldRun_liftM, bind_map_left]
    refine bind_congr fun x => ?_
    rw [worldRun_bind]
    rfl
  rw [e]
  simp only [bind_assoc, pure_bind, hg]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun a _ => ?_
  rw [OracleComp.prEvent_bind_const samp]
  exact prEvent_bind_bind_swap _ _ _

/-- A map on one ceremony that fixes where the ceremony stands changes nothing. -/
theorem mapCer_of_fixed (n : ℕ) (φ : CerState S → CerState S) (st : HonestState S)
    (hfix : φ (st.cer n) = st.cer n) : mapCer S n φ st = st := by
  unfold mapCer
  rw [hfix, Function.update_eq_self]

/-- The same for the state of the game with the list. -/
theorem mapLog_of_fixed (n : ℕ) (φ : CerState S → CerState S) (s : LogState S)
    (hfix : φ (s.hon.cer n) = s.hon.cer n) : mapLog S n φ s = s := by
  unfold mapLog
  rw [mapCer_of_fixed S n φ s.hon hfix]

/-- The honest party's two last operations of round 1: the random string and its commitment. -/
def stringAndCommit (h : Party) (ctx : B64) : OracleComp (World S) (B32 × B32) :=
  (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun r =>
    hCommitR S ctx h r >>= fun c => pure (r, c)

/-- The state after the answer to a start query of a ceremony that was not started. -/
def afterStartState (h : Party) (lpk : S.PK) (n : ℕ) (cid : B32) (group : S.Group)
    (lpks : Party → S.PK) (s0 : LogState S) (ctx : B64) (k r c : B32) (l : HLog S) :
    LogState S :=
  logAfter S h (Sum.inr (Sum.inl (.start n cid group lpks))) s0
    ⟨Function.update s0.hon.cer n (.sent1 (Function.update lpks h lpk) ctx k r c),
      s0.hon.sign⟩ l

/-- **The answer to a start query of a ceremony that is not started, with the list, spelled
out**: the context, the private value, the random string and its commitment. -/
theorem logImpl_start_idle (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s0 : LogState S)
    (hs : s0.hon.cer n = CerState.idle) :
    (logImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s0 =
      (simulateQ (logW S h)
          (ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩)).run s0.log >>= fun a =>
        (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          (simulateQ (logW S h) (stringAndCommit S h a.1)).run a.2 >>= fun b =>
            pure ((some b.1.2 : Option B32),
              afterStartState S h lpk n cid group lpks s0 a.1 k b.1.1 b.1.2 b.2) := by
  have hX : (realImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s0.hon =
      ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩ >>= fun ctx =>
        (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          stringAndCommit S h ctx >>= fun rc =>
            pure (some rc.2, ⟨Function.update s0.hon.cer n
              (.sent1 (Function.update lpks h lpk) ctx k rc.1 rc.2), s0.hon.sign⟩) := by
    rw [realImpl_apply_cer]
    simp only [CerQuery.handle]
    rw [hs, cerStep_start_idle]
    refine (bind_assoc _ _ _).trans (bind_congr fun ctx => ?_)
    refine (bind_assoc _ _ _).trans (bind_congr fun k => ?_)
    unfold stringAndCommit
    refine (bind_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (bind_assoc _ _ _).symm
    refine bind_congr fun r => ?_
    refine (bind_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (bind_assoc _ _ _).symm
    refine bind_congr fun c => ?_
    exact (pure_bind _ _).trans (pure_bind _ _).symm
  rw [logImpl_apply, hX]
  refine (congrArg (· >>= _) (logW_run_bind S h _ _ _)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun a => ?_)
  refine (congrArg (· >>= _) (logW_run_liftM_bind S h _ _ _)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun k => ?_)
  refine (congrArg (· >>= _) (logW_run_bind S h _ _ _)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun b => ?_)
  rfl

/-- Putting another private value into the state after the start step is the state after the
start step with that value. -/
theorem afterStartState_setPrivate (h : Party) (lpk : S.PK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s0 : LogState S)
    (hs : s0.hon.cer n = CerState.idle) (ctx : B64) (k k' r c : B32) (l : HLog S) :
    mapLog S n (setPrivate S k') (afterStartState S h lpk n cid group lpks s0 ctx k r c l) =
      afterStartState S h lpk n cid group lpks s0 ctx k' r c l := by
  unfold afterStartState
  rw [← logAfter_mapLog S h n (setPrivate S k') (setPrivate_rank S k'),
    mapLog_of_fixed S n (setPrivate S k') s0 (by rw [hs]; rfl)]
  congr 1
  unfold mapCer
  simp [Function.update_self, Function.update_idem, setPrivate]

/-- **The private value may be drawn again after the start step.** For the answer to a start
query of a ceremony that was not started, run with the table: drawing 32 uniform bytes after
it and putting them in the place of the private value gives every event the same
probability. -/
theorem start_step_resample (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s0 : LogState S)
    (hs : s0.hon.cer n = CerState.idle) (c : WCache S)
    (F : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.start n cid group lpks))) ×
      LogState S) × WCache S → ProbComp Prop) :
    prEvent (worldRun S
        ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s0) c >>= F) =
      prEvent (worldRun S
        ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s0) c >>=
          fun y => ($ᵗ B32 : ProbComp B32) >>= fun k' =>
            F ((y.1.1, mapLog S n (setPrivate S k') y.1.2), y.2)) := by
  rw [logImpl_start_idle S h lpk lsk n cid group lpks s0 hs]
  exact worldRun_resample S
    (γ := (World S + honestSpec S).Range (Sum.inr (Sum.inl (.start n cid group lpks))) ×
      LogState S)
    ((simulateQ (logW S h)
      (ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩)).run s0.log)
    ($ᵗ B32 : ProbComp B32)
    (fun a => (simulateQ (logW S h) (stringAndCommit S h a.1)).run a.2)
    (fun a k b => (some b.1.2,
      afterStartState S h lpk n cid group lpks s0 a.1 k b.1.1 b.1.2 b.2))
    (fun k' y => (y.1, mapLog S n (setPrivate S k') y.2))
    (fun a k k' b => congrArg (Prod.mk _)
      (afterStartState_setPrivate S h lpk n cid group lpks s0 hs a.1 k k' b.1.1 b.1.2 b.2)) c F

end Group101Proof
