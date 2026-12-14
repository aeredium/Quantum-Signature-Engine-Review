import Group101Proof.Proof.RoundThree

/-!
# The first stage of the first hop, and the real game in its form

`Proof/Plan.md`, sections 8.2 (F7, step 1) and 9.3. The first hop replaces the seed of the
honest piece of the guessed ceremony by 64 uniform bytes. Its first stage is the game with the
list, cut at the start query of the guessed number and, in the ceremony that query opened, at
the round 3 query, followed by the part of round 3 that comes before the query for the seed
(`privStage`). It leaves either the data of the hop (`PrivData`) or, where the hop is not
taken, the rest of the game as a program that is given a private value.

`privStage_real` says that the game with the list, from any state and table, is that stage
followed by the draw of the private value and the rest (`realK`), for every event of what the
game returns. The draw of the private value is brought from the start query to the round 3
query by `start_step_resample`, `log_frame_private` and a change of order of two independent
parts.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## Where a stopped run stands -/

/-- A run stopped at a start query of a ceremony that was not started. -/
structure StartView where
  /-- The handle. -/
  n : ℕ
  /-- The ceremony identifier. -/
  cid : B32
  /-- The group label. -/
  group : S.Group
  /-- The long-term public keys given. -/
  lpks : Party → S.PK
  /-- What the adversary does with the answer. -/
  k : Option B32 → AdvProg S

/-- Whether a run stopped at a start query of a ceremony that was not started, and with what. -/
def startView (z0 : LogStop S) : Option (StartView S) :=
  match z0.1 with
  | Sum.inr ⟨Sum.inr (Sum.inl (CerQuery.start n cid group lpks)), k⟩ =>
    if cerUnopened S (z0.2.hon.cer n) = true then some ⟨n, cid, group, lpks, k⟩ else none
  | _ => none

theorem startView_some {z0 : LogStop S} {v : StartView S} (hv : startView S z0 = some v) :
    z0.1 = Sum.inr ⟨Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)), v.k⟩ ∧
      z0.2.hon.cer v.n = CerState.idle := by
  unfold startView at hv
  split at hv
  · rename_i n cid group lpks k heq
    split_ifs at hv with hidle
    cases hv
    refine ⟨heq, ?_⟩
    change z0.2.hon.cer n = CerState.idle
    rcases hc : z0.2.hon.cer n with _ | _ | _ | _ | _ | _ | _
    case idle => rfl
    all_goals
      rw [hc] at hidle
      cases hidle
  · cases hv

/-- A run stopped at a round 3 query of the ceremony `n`, in which round 2 was answered. -/
structure R3View where
  /-- The random strings given. -/
  r' : Party → B32
  /-- What the adversary does with the answer. -/
  k' : Option B32 → AdvProg S
  /-- The long-term public keys of the ceremony. -/
  lpks : Party → S.PK
  /-- The context. -/
  ctx : B64
  /-- The private value held in the state. -/
  kOld : B32
  /-- The honest random string. -/
  rOwn : B32
  /-- The three commitments. -/
  c : Party → B32

/-- Whether a run stopped at a round 3 query of the ceremony `n` with round 2 answered there,
and with what. -/
def round3View (n : ℕ) (z2 : LogStop S) : Option (R3View S) :=
  match z2.1, z2.2.hon.cer n with
  | Sum.inr ⟨Sum.inr (Sum.inl (CerQuery.round3 m r')), k'⟩, .sent2 lpks ctx kOld rOwn c =>
    if m = n then some ⟨r', k', lpks, ctx, kOld, rOwn, c⟩ else none
  | _, _ => none

theorem round3View_some {n : ℕ} {z2 : LogStop S} {v : R3View S}
    (hv : round3View S n z2 = some v) :
    z2.1 = Sum.inr ⟨Sum.inr (Sum.inl (.round3 n v.r')), v.k'⟩ ∧
      z2.2.hon.cer n = CerState.sent2 v.lpks v.ctx v.kOld v.rOwn v.c := by
  unfold round3View at hv
  split at hv
  · rename_i m r' k' lpks ctx kOld rOwn c heq hc
    split_ifs at hv with hm
    cases hv
    subst hm
    exact ⟨heq, hc⟩
  · cases hv

/-! ## The first stage -/

/-- What the first stage leaves: the data of the hop, or the rest of the game as a program
that is given a private value. -/
abbrev PrivSt : Type := PrivData S ⊕ (B32 → OracleComp (World S) (LogRes S))

/-- **The first stage, from the round 3 query on.** Where the run stopped at a round 3 query
of the guessed ceremony with round 2 answered, the commitments are checked and, when they
open, the matrix seed is asked: the hop is taken. Everywhere else the rest of the game is
left as a program. -/
def atRound3 (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (z2 : LogStop S) :
    OracleComp (World S) (PrivSt S) :=
  match round3View S n z2 with
  | some v =>
    (simulateQ (logW S h)
        (commitROpens S v.ctx v.c (Function.update v.r' h v.rOwn))).run z2.2.log >>= fun ok =>
      if ok.1 = true then
        (simulateQ (logW S h) (hRho S v.ctx (Function.update v.r' h v.rOwn))).run ok.2 >>=
          fun rho => pure (Sum.inl ⟨lpk, lsk, n, v.lpks, v.ctx, v.c,
            Function.update v.r' h v.rOwn, rho.1, v.k', { z2.2 with log := rho.2 }⟩)
      else pure (Sum.inr fun _ => failCont S h lpk lsk n v.k' z2.2 ok.2)
  | none =>
    pure (Sum.inr fun kh => logTail S h lpk lsk (z2.1, mapLog S n (setPrivate S kh) z2.2))

/-- **The first stage of the first hop**, from a state of the game with the list: the run
until the start query of number `i`; if it opens a ceremony, its answer and the run until the
round 3 query of that ceremony; then `atRound3`. -/
def privStage (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (oa : AdvProg S)
    (s : LogState S) : OracleComp (World S) (PrivSt S) :=
  runUntil (logImpl S h lpk lsk) (stopStart S i) oa s >>= fun z0 =>
    match startView S z0 with
    | some v =>
      (logImpl S h lpk lsk (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run z0.2 >>=
        fun w =>
          runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S v.n t) (v.k w.1) w.2 >>=
            atRound3 S h lpk lsk v.n
    | none => pure (Sum.inr fun _ => logTail S h lpk lsk z0)

/-- **What follows the first stage in the real game**: the private value is drawn; where the
hop is taken, the seed of the piece is asked at the input that holds it and the game goes on
from the seed; elsewhere the rest of the game runs. -/
def realK (h : Party) (x : PrivSt S × WCache S) : ProbComp (LogRes S) :=
  ($ᵗ B32 : ProbComp B32) >>= fun kh =>
    match x.1 with
    | .inl d =>
      Prod.fst <$> worldRun S
        ((liftM ((World S).query (Sum.inr (Sum.inr (.keygen d.ctx h kh d.r)))) :
          OracleComp (World S) B64) >>= hopD S h d) x.2
    | .inr f => Prod.fst <$> worldRun S (f kh) x.2

/-- **From the round 3 query on, the real game is the first stage and what follows it**: for a
stopped run, a table and every event, drawing a private value, putting it into the state and
running the rest of the game, is `atRound3` followed by `realK`. -/
theorem atRound3_real (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (z2 : LogStop S)
    (c2 : WCache S) (G : LogRes S → ProbComp Prop) :
    prEvent (($ᵗ B32 : ProbComp B32) >>= fun kh =>
        worldRun S (logTail S h lpk lsk (z2.1, mapLog S n (setPrivate S kh) z2.2)) c2 >>=
          fun w => G w.1) =
      prEvent (worldRun S (atRound3 S h lpk lsk n z2) c2 >>= fun x => realK S h x >>= G) := by
  unfold atRound3
  rcases hv : round3View S n z2 with _ | v
  · simp only [worldRun_pure, pure_bind, realK, bind_assoc, bind_map_left]
  · obtain ⟨hz, hs⟩ := round3View_some S hv
    obtain ⟨st, s2⟩ := z2
    simp only at hz hs
    subst hz
    simp only [round3_tail S h lpk lsk n v.r' v.k' s2 v.lpks v.ctx v.kOld v.rOwn v.c hs,
      worldRun_bind, bind_assoc]
    rw [prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun okz _ => ?_
    obtain ⟨⟨b, l1⟩, c'⟩ := okz
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, worldRun_pure, pure_bind, realK, bind_assoc,
        bind_map_left]
    · simp only [↓reduceIte, worldRun_bind, bind_assoc, worldRun_pure, pure_bind]
      rw [prEvent_bind_bind_swap]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rz _ => ?_
      simp only [realK, worldRun_bind, bind_assoc, bind_map_left]

/-- After the answer to a start query of a ceremony that was not started, round 1 is sent
there. -/
theorem start_step_rank (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s0 : LogState S)
    (hs : s0.hon.cer n = CerState.idle) :
    ∀ w ∈ support ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.start n cid group lpks)))).run s0),
      1 ≤ cerRank S (w.2.hon.cer n) := by
  intro w hw
  rw [logImpl_start_idle S h lpk lsk n cid group lpks s0 hs] at hw
  obtain ⟨a, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨k, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨b, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  erw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  change 1 ≤ cerRank S ((afterStartState S h lpk n cid group lpks s0 a.1 k b.1.1 b.1.2
    b.2).hon.cer n)
  unfold afterStartState
  rw [logAfter_hon]
  simp [cerRank]

/-- The rest of the game from a run stopped at a query: the query is answered, the run goes
on until another rule says stop, and the rest of the game follows. -/
theorem logTail_cut (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop' : (World S + honestSpec S).Domain → LogState S → Bool)
    (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : LogState S) :
    logTail S h lpk lsk ((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s) =
      (logImpl S h lpk lsk t).run s >>= fun w =>
        runUntil (logImpl S h lpk lsk) stop' (k w.1) w.2 >>= logTail S h lpk lsk := by
  unfold logTail
  refine (congrArg (· >>= _) (resume_cut (logImpl S h lpk lsk) stop' t k s)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun w => ?_)
  exact bind_assoc _ _ _

/-- **The real game is the first stage and what follows it.** For every state and table of
the game with the list, every number `i` and every event of what the game returns: the run of
the adversary to its end and the end of the game, or `privStage` followed by `realK`, give the
event the same probability. -/
theorem privStage_real (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (oa : AdvProg S)
    (s : LogState S) (c : WCache S) (G : LogRes S → ProbComp Prop) :
    prEvent (worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run s >>= logEnd S h) c >>=
        fun w => G w.1) =
      prEvent (worldRun S (privStage S h lpk lsk i oa s) c >>= fun x =>
        realK S h x >>= G) := by
  rw [run_logEnd_eq_cut S h lpk lsk (stopStart S i) oa s]
  unfold privStage
  simp only [worldRun_bind, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z0 _ => ?_
  rcases hv : startView S z0.1 with _ | v
  · simp only [worldRun_pure, pure_bind, realK, bind_assoc, bind_map_left]
    exact (OracleComp.prEvent_bind_const _ _).symm
  · obtain ⟨hz, hs⟩ := startView_some S hv
    obtain ⟨⟨st, s0⟩, c0⟩ := z0
    simp only at hz hs ⊢
    subst hz
    rw [logTail_cut S h lpk lsk (fun t _ => isRound3 S v.n t)
      (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks))) v.k s0]
    simp only [worldRun_bind, bind_assoc]
    rw [start_step_resample S h lpk lsk v.n v.cid v.group v.lpks s0 hs c0]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y hy => ?_
    have hrank : 1 ≤ cerRank S (y.1.2.hon.cer v.n) :=
      start_step_rank S h lpk lsk v.n v.cid v.group v.lpks s0 hs y.1
        (mem_support_of_mem_support_simulateQ_run _ _ c0 hy)
    simp only [log_frame_private S h lpk lsk v.n _ (isRound3 S v.n) (isRound3_self S v.n) _ _
      hrank, worldRun_map, bind_map_left]
    rw [prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z2 _ => ?_
    exact atRound3_real S h lpk lsk v.n z2.1 z2.2 G

end Group101Proof
