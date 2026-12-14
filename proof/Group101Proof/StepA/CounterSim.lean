import Group101Proof.StepA.CounterForger
import Group101Proof.StepA.Written
import Group101Proof.Sim.G5Sign

/-!
# An adversary that wins the simulated game of `ctrScheme` more often than any forger forges

The adversary `ctrAdv` has the honest
party 0 and gives the zero vector for the two others. In its second stage it starts one session
on the message `false`, asks the commitment hash of the zero vectors for parties 1 and 2, gives
the two hashes in `round2`, and gives the message `true`, on which no session was started.

In `round2` the simulator of `Sim/Simulator.lean` draws a seed and writes it at the input of
the challenge hash made of the message hash of `false` and its own vector, and its own vector
is zero exactly when the seed is set. The verifier of `ctrScheme` reads the bit at that message
hash and the zero vector. So where the simulator wrote there, the bit is set; elsewhere it is a
fair coin. The simulated game is won with probability above one half
(`ctr_simSumGame_gt`), and every forger wins the uniform-key game with probability one half
(`ctr_uniformKeyAdvantage`).

This file first writes the simulated game of `ctrAdv` as a sequence of eight steps of a
simulator (`ctr_simGivenSum`, for every simulator), then follows the steps of `paperSim`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- The zero vectors of one attempt. -/
def ctrW0 : Fin 1 → WideRk := fun _ => 0

/-- The oracles of the second stage of an adversary of `ctrScheme`. -/
abbrev CtrSpec : OracleSpec ((ℕ ⊕ CtrIn) ⊕ SignQuery ctrScheme) :=
  (unifSpec + ctrScheme.roSpec) + signSpec ctrScheme

/-- The two commitment hashes that the adversary gives in `round2`. -/
def ctrCmts (v1 v2 : B32) : Party → B32 := fun j => if j = 1 then v1 else v2

/-- **The second stage of the adversary.** One session on the message `false`; the commitment
hash of the zero vectors for parties 1 and 2; `round2` with the two hashes; the message `true`
as the forgery. -/
def ctrMain : OracleComp CtrSpec (Bool × Unit × Unit) :=
  liftM (CtrSpec.query (Sum.inr (SignQuery.start default false ()))) >>= fun _ =>
  liftM (CtrSpec.query (Sum.inl (Sum.inr (CtrIn.cmt default 1 ctrW0)))) >>= fun u1 =>
  liftM (CtrSpec.query (Sum.inl (Sum.inr (CtrIn.cmt default 2 ctrW0)))) >>= fun u2 =>
  liftM (CtrSpec.query (Sum.inr (SignQuery.round2 default
    (ctrCmts (u1 : B32 × B32).1 (u2 : B32 × B32).1)))) >>= fun _ =>
  pure (true, (), ())

/-- **The adversary.** The honest party is party 0; the vectors of the two others are zero. It
makes four queries and no computation. -/
def ctrAdv : IdealAdversary ctrScheme where
  honest := 0
  St := Unit
  choose := fun _ => pure (fun _ => 0, ())
  main := fun _ _ _ => ctrMain

/-! ## The game as eight steps, for every simulator -/

variable (sim : SignSimulator ctrScheme)

/-- A hash query of the second stage is a hash query to the simulator; the record stays. -/
theorem tracked_run_hash (t : CtrIn) (tr : SimTrack ctrScheme) (st : sim.St) :
    ((sim.tracked (Sum.inl (Sum.inr t))).run tr).run st =
      (sim.ro t).run st >>= fun p => pure ((p.1, tr), p.2) := by
  change ((StateT.lift (sim.ro t) : StateT (SimTrack ctrScheme) _ _).run tr).run st = _
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]

/-- A signing query of the second stage is a signing query to the simulator; the record is
brought up to date. -/
theorem tracked_run_sign (q : SignQuery ctrScheme) (tr : SimTrack ctrScheme) (st : sim.St) :
    ((sim.tracked (Sum.inr q)).run tr).run st =
      (sim.sign q).run st >>= fun p => pure ((p.1, tr.after q), p.2) := by
  change ((sim.sign q >>= fun a => (pure (a, tr.after q) : StateT sim.St ProbComp _))).run st = _
  simp only [StateT.run_bind, StateT.run_pure]

/-- **The second stage of the adversary against a simulator**: four steps, and the record of
the one session started, on the message `false`. -/
theorem ctrMain_run (st : sim.St) :
    ((simulateQ sim.tracked ctrMain).run ⟨[], []⟩).run st =
      (sim.sign (SignQuery.start default false ())).run st >>= fun p1 =>
      (sim.ro (CtrIn.cmt default 1 ctrW0)).run p1.2 >>= fun p2 =>
      (sim.ro (CtrIn.cmt default 2 ctrW0)).run p2.2 >>= fun p3 =>
      (sim.sign (SignQuery.round2 default
        (ctrCmts (p2.1 : B32 × B32).1 (p3.1 : B32 × B32).1))).run p3.2 >>= fun p4 =>
      pure ((((true : Bool), (), ()), (⟨[default], [(false, ())]⟩ : SimTrack ctrScheme)),
        p4.2) := by
  unfold ctrMain
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind,
    OracleQuery.cont_query, id_eq, simulateQ_pure, monadLift_self, liftM, StateT.run_pure]
  rw [tracked_run_sign, bind_assoc]
  refine bind_congr fun p1 => ?_
  rw [pure_bind]
  dsimp only
  rw [tracked_run_hash, bind_assoc]
  refine bind_congr fun p2 => ?_
  rw [pure_bind]
  dsimp only
  rw [tracked_run_hash, bind_assoc]
  refine bind_congr fun p3 => ?_
  rw [pure_bind]
  dsimp only
  rw [tracked_run_sign, bind_assoc]
  refine bind_congr fun p4 => ?_
  rw [pure_bind]
  rfl

/-- The oracle of the simulated game at a hash input is the simulator's. -/
theorem base_run_hash (t : CtrIn) (st : sim.St) :
    (sim.base (Sum.inr t)).run st = (sim.ro t).run st := rfl

/-- The verifier under a simulator's oracle: two hash queries to the simulator. -/
theorem ctrVerify_simRun (st : sim.St) :
    (simulateQ sim.base (ctrVerify : SchemeComp ctrScheme Bool)).run st =
      (sim.ro (CtrIn.mu default false)).run st >>= fun p5 =>
      (sim.ro (CtrIn.chal (p5.1 : B64) 0)).run p5.2 := by
  rw [ctrVerify_eq]
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind,
    OracleQuery.cont_query, id_eq, monadLift_self, liftM]
  refine bind_congr fun p => ?_
  exact bind_pure _

/-- **The simulated game of `ctrAdv`, for a given seed and sum, as eight steps of the
simulator**: the setup, the start of the session, the two commitment hashes, `round2`, and the
two hash queries of the verification. The pair of the forgery is not the pair of the session,
so the game is won when the bit read last is set and the flag is down. -/
theorem ctr_simGivenSum (rho : B32) (t : WideRk) :
    simGivenSum sim ctrAdv rho t =
      (sim.setup 0 rho (t - otherSum ctrAdv (fun _ => 0)) ()).run sim.init >>= fun s0 =>
      (sim.sign (SignQuery.start default false ())).run s0.2 >>= fun p1 =>
      (sim.ro (CtrIn.cmt default 1 ctrW0)).run p1.2 >>= fun p2 =>
      (sim.ro (CtrIn.cmt default 2 ctrW0)).run p2.2 >>= fun p3 =>
      (sim.sign (SignQuery.round2 default
        (ctrCmts (p2.1 : B32 × B32).1 (p3.1 : B32 × B32).1))).run p3.2 >>= fun p4 =>
      (sim.ro (CtrIn.mu default false)).run p4.2 >>= fun p5 =>
      (sim.ro (CtrIn.chal (p5.1 : B64) 0)).run p5.2 >>= fun p6 =>
      pure ((p6.1 : Bool) && !sim.failed p6.2) := by
  unfold simGivenSum chooseRun simEnd simTail
  change (pure (((fun _ => 0), ()), sim.init) : ProbComp _) >>= _ = _
  refine (pure_bind _ _).trans ?_
  dsimp only
  simp only [StateT.run_bind, bind_assoc]
  refine bind_congr fun s0 => ?_
  change ((simulateQ sim.tracked ctrMain).run ⟨[], []⟩).run s0.2 >>= _ = _
  rw [ctrMain_run]
  simp only [bind_assoc]
  refine bind_congr fun p1 => bind_congr fun p2 => bind_congr fun p3 => bind_congr fun p4 => ?_
  rw [pure_bind]
  dsimp only
  rw [ctrVerify_simRun, bind_assoc]
  refine bind_congr fun p5 => ?_
  refine bind_congr fun p6 => ?_
  rw [StateT.run_pure, pure_bind]
  have hd : decide (((true : Bool), ()) ∈ ([(false, ())] : List (Bool × Unit))) = false := by
    decide
  rw [hd]
  simp only [Bool.not_false, Bool.and_true]

/-! ## The steps of the simulator of `Sim/Simulator.lean` -/

/-- The state of the simulator. -/
abbrev CtrSt : Type := SimState ctrShape

/-- draws -/
abbrev ctrDraw : Fin 1 → ProbComp (Bool × Option Bool × WideRk) :=
  fun _ => slotDraw ctrShape ($ᵗ Bool : ProbComp Bool)

/-- the key -/
def ctrKey (rho : B32) (th : WideRk) : SimKey ctrScheme := ⟨0, rho, th, default, ()⟩

/-- state after setup -/
def ctrS0 (rho : B32) (th : WideRk) : CtrSt :=
  { SimState.init ctrShape with key := some (ctrKey rho th) }

theorem ctr_game (rho : B32) (t : WideRk) :
    simGivenSum ctrSim ctrAdv rho t =
      (simSignD ctrShape ctrRej ctrDraw (SignQuery.start default false ())).run
        (ctrS0 rho (t - otherSum ctrAdv (fun _ => 0))) >>= fun p1 =>
      (simHash ctrShape (CtrIn.cmt default 1 ctrW0)).run p1.2 >>= fun p2 =>
      (simHash ctrShape (CtrIn.cmt default 2 ctrW0)).run p2.2 >>= fun p3 =>
      (simSignD ctrShape ctrRej ctrDraw (SignQuery.round2 default
        (ctrCmts (p2.1 : B32 × B32).1 (p3.1 : B32 × B32).1))).run p3.2 >>= fun p4 =>
      (simHash ctrShape (CtrIn.mu default false)).run p4.2 >>= fun p5 =>
      (simHash ctrShape (CtrIn.chal (p5.1 : B64) 0)).run p5.2 >>= fun p6 =>
      pure ((p6.1 : Bool) && !p6.2.failed) :=
  (ctr_simGivenSum ctrSim rho t).trans (pure_bind _ _)

theorem otherSum_ctrAdv : otherSum ctrAdv (fun _ => 0) = 0 := by
  unfold otherSum keySum
  simp

/-- after start -/
def ctrS1 (rho : B32) (th : WideRk) (c : B32) : CtrSt :=
  { ctrS0 rho th with
    cmtSeen := [c]
    sess := Function.update (fun _ => none) default (some ⟨false, (), 1, .committed c⟩) }

theorem ctr_start (rho : B32) (th : WideRk) :
    (simSignD ctrShape ctrRej ctrDraw (SignQuery.start default false ())).run (ctrS0 rho th) =
      ($ᵗ B32 : ProbComp B32) >>= fun c => pure (some c, ctrS1 rho th c) := by
  rw [simSignD_start_none ctrRej ctrDraw default false () (ctrS0 rho th) rfl]
  rfl

/-- after the two hash queries -/
def ctrS3 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) : CtrSt :=
  drawAt ctrShape (CtrIn.cmt default 2 ctrW0) u2
    (drawAt ctrShape (CtrIn.cmt default 1 ctrW0) u1 (ctrS1 rho th c))

theorem ctr_hash1 (rho : B32) (th : WideRk) (c : B32) :
    (simHash ctrShape (CtrIn.cmt default 1 ctrW0)).run (ctrS1 rho th c) =
      ($ᵗ (B32 × B32) : ProbComp (B32 × B32)) >>= fun u1 =>
        pure (u1, drawAt ctrShape (CtrIn.cmt default 1 ctrW0) u1 (ctrS1 rho th c)) :=
  simHash_of_none ctrShape _ _ rfl

theorem ctr_hash2 (rho : B32) (th : WideRk) (c : B32) (u1 : B32 × B32) :
    (simHash ctrShape (CtrIn.cmt default 2 ctrW0)).run
        (drawAt ctrShape (CtrIn.cmt default 1 ctrW0) u1 (ctrS1 rho th c)) =
      ($ᵗ (B32 × B32) : ProbComp (B32 × B32)) >>= fun u2 =>
        pure (u2, ctrS3 rho th c u1 u2) :=
  simHash_of_none ctrShape _ _ (by
    change ((∅ : ctrScheme.roSpec.QueryCache).cacheQuery (CtrIn.cmt default 1 ctrW0) u1)
      (CtrIn.cmt default 2 ctrW0) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl)

theorem ctr_tab3_two (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    (ctrS3 rho th c u1 u2).tab (CtrIn.cmt default 2 ctrW0) = some u2 :=
  QueryCache.cacheQuery_self _ _ _

theorem ctr_tab3_one (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    (ctrS3 rho th c u1 u2).tab (CtrIn.cmt default 1 ctrW0) = some u1 := by
  change (((∅ : ctrScheme.roSpec.QueryCache).cacheQuery (CtrIn.cmt default 1 ctrW0) u1).cacheQuery
    (CtrIn.cmt default 2 ctrW0) u2) (CtrIn.cmt default 1 ctrW0) = some u1
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
  exact QueryCache.cacheQuery_self _ _ _

theorem ctr_asked3 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    (ctrS3 rho th c u1 u2).asked = [CtrIn.cmt default 2 ctrW0, CtrIn.cmt default 1 ctrW0] :=
  rfl

theorem ctr_find1 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    findVec ctrShape (ctrS3 rho th c u1 u2) default 1 u1.1 = some ctrW0 := by
  have e2 : ctrShape.cmtOf (CtrIn.cmt default 2 ctrW0) = some (default, 2, ctrW0) := rfl
  have e1 : ctrShape.cmtOf (CtrIn.cmt default 1 ctrW0) = some (default, 1, ctrW0) := rfl
  have v2 : ∀ u : B32 × B32, ctrShape.cmtVal (CtrIn.cmt default 2 ctrW0) u = some u.1 :=
    fun _ => rfl
  have v1 : ∀ u : B32 × B32, ctrShape.cmtVal (CtrIn.cmt default 1 ctrW0) u = some u.1 :=
    fun _ => rfl
  unfold findVec
  rw [ctr_asked3]
  simp only [List.findSome?_cons, ctr_tab3_two, ctr_tab3_one, e2, e1, v2, v1]
  simp

theorem ctr_find2 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    findVec ctrShape (ctrS3 rho th c u1 u2) default 2 u2.1 = some ctrW0 := by
  have e2 : ctrShape.cmtOf (CtrIn.cmt default 2 ctrW0) = some (default, 2, ctrW0) := rfl
  have e1 : ctrShape.cmtOf (CtrIn.cmt default 1 ctrW0) = some (default, 1, ctrW0) := rfl
  have v2 : ∀ u : B32 × B32, ctrShape.cmtVal (CtrIn.cmt default 2 ctrW0) u = some u.1 :=
    fun _ => rfl
  have v1 : ∀ u : B32 × B32, ctrShape.cmtVal (CtrIn.cmt default 1 ctrW0) u = some u.1 :=
    fun _ => rfl
  unfold findVec
  rw [ctr_asked3]
  simp only [List.findSome?_cons, ctr_tab3_two, ctr_tab3_one, e2, e1, v2, v1]
  simp

theorem ctr_sess3 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    (ctrS3 rho th c u1 u2).sess default =
      some ⟨false, (), 1, SimPhase.committed c⟩ := by
  change Function.update (fun _ => none) (default : B32)
    (some (⟨false, (), 1, SimPhase.committed c⟩ : SimSess ctrScheme)) default = _
  exact Function.update_self _ _ _

theorem ctr_round2 (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) :
    (simSignD ctrShape ctrRej ctrDraw
        (SignQuery.round2 default (ctrCmts u1.1 u2.1))).run (ctrS3 rho th c u1 u2) =
      finMapM 1 ctrDraw >>= fun d =>
        round2Found ctrShape (ctrKey rho th) false () 1 c (ctrCmts u1.1 u2.1) default ctrW0 ctrW0
          (ctrS3 rho th c u1 u2) (fun s => (d s).1) (ownOf ctrShape ctrRej (ctrKey rho th) d)
          (fun s => (d s).2.1) :=
  simSignD_round2_found ctrShape ctrRej ctrDraw default (ctrCmts u1.1 u2.1) (ctrS3 rho th c u1 u2)
    (ctrKey rho th) false () 1 c ctrW0 ctrW0 rfl (ctr_sess3 rho th c u1 u2)
    (ctr_find1 rho th c u1 u2) (ctr_find2 rho th c u1 u2)

/-- vectors of the three parties -/
def ctrWs (ownW : Fin 1 → WideRk) : Party → Fin 1 → WideRk :=
  Function.update (Function.update (fun _ => ownW) 1 ctrW0) 2 ctrW0

theorem ctrWs_sum (ownW : Fin 1 → WideRk) :
    ctrWs ownW 0 0 + ctrWs ownW 1 0 + ctrWs ownW 2 0 = ownW 0 := by
  simp [ctrWs, Function.update, ctrW0]

theorem ctr_cmtVal_cmt (tr : B64) (i : Party) (w : Fin 1 → WideRk) (u : B32 × B32) :
    ctrShape.cmtVal (CtrIn.cmt tr i w) u = some u.1 := rfl

theorem ctr_muVal_cmt (tr : B64) (i : Party) (w : Fin 1 → WideRk) (u : B32 × B32) :
    ctrShape.muVal (CtrIn.cmt tr i w) u = none := rfl

theorem ctr_cmtVal_mu (tr : B64) (m : Bool) (a : B64) :
    ctrShape.cmtVal (CtrIn.mu tr m) a = none := rfl

theorem ctr_muVal_mu (tr : B64) (m : Bool) (a : B64) :
    ctrShape.muVal (CtrIn.mu tr m) a = some a := rfl

theorem ctr_cmtVal_chal (mu : B64) (hi : WideRk) (b : Bool) :
    ctrShape.cmtVal (CtrIn.chal mu hi) b = none := rfl

theorem ctr_muVal_chal (mu : B64) (hi : WideRk) (b : Bool) :
    ctrShape.muVal (CtrIn.chal mu hi) b = none := rfl

/-- The state after `round2`. -/
def ctrSF (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (seed : Bool)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64) : CtrSt :=
  let cmts := Function.update (ctrCmts u1.1 u2.1) 0 c
  let st0 : CtrSt := { ctrS3 rho th c u1 u2 with
    cmtSeen := cmts 1 :: cmts 2 :: (ctrS3 rho th c u1 u2).cmtSeen }
  let ws : Party → Fin 1 → WideRk := ctrWs ownW
  let st1 := writeAt ctrShape (CtrIn.cmt default 0 ownW) (c, rest) st0
  let st2 := drawAt ctrShape (CtrIn.mu default false) a st1
  let st3 := writeAt ctrShape (CtrIn.chal a (ws 0 0 + ws 1 0 + ws 2 0)) seed st2
  { st3 with
    sess := Function.update st3.sess default
      (some ⟨false, (), 1, .revealed cmts (some ws) ownW zf⟩) }

theorem ctr_round2Found (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Fin 1 → Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) :
    round2Found ctrShape (ctrKey rho th) false () 1 c (ctrCmts u1.1 u2.1) default ctrW0 ctrW0
        (ctrS3 rho th c u1 u2) seed ownW zf =
      ($ᵗ B32 : ProbComp B32) >>= fun rest => ($ᵗ B64 : ProbComp B64) >>= fun a =>
        pure (some ownW, ctrSF rho th c u1 u2 (seed 0) ownW zf rest a) := by
  unfold round2Found
  dsimp only
  refine bind_congr fun rest => ?_
  rw [simHash_of_none ctrShape _ _ (by
    change ((((∅ : ctrScheme.roSpec.QueryCache).cacheQuery (CtrIn.cmt default 1 ctrW0)
      u1).cacheQuery (CtrIn.cmt default 2 ctrW0) u2).cacheQuery (CtrIn.cmt default 0 ownW)
        (c, rest)) (CtrIn.mu default false) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp),
      QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl), bind_assoc]
  refine bind_congr fun a => ?_
  rw [pure_bind]
  rfl

/-- The table after round2 -/
theorem ctrSF_tab (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (seed : Bool)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64) :
    (ctrSF rho th c u1 u2 seed ownW zf rest a).tab =
      (((((∅ : ctrScheme.roSpec.QueryCache).cacheQuery (CtrIn.cmt default 1 ctrW0)
        u1).cacheQuery (CtrIn.cmt default 2 ctrW0) u2).cacheQuery (CtrIn.cmt default 0 ownW)
          (c, rest)).cacheQuery (CtrIn.mu default false) a).cacheQuery
            (CtrIn.chal a (ownW 0)) seed := by
  have e : (ctrSF rho th c u1 u2 seed ownW zf rest a).tab =
      (((((∅ : ctrScheme.roSpec.QueryCache).cacheQuery (CtrIn.cmt default 1 ctrW0)
        u1).cacheQuery (CtrIn.cmt default 2 ctrW0) u2).cacheQuery (CtrIn.cmt default 0 ownW)
          (c, rest)).cacheQuery (CtrIn.mu default false) a).cacheQuery
            (CtrIn.chal a (ctrWs ownW 0 0 + ctrWs ownW 1 0 + ctrWs ownW 2 0)) seed := rfl
  rw [e, ctrWs_sum]

theorem ctrSF_tab_mu (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (seed : Bool)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64) :
    (ctrSF rho th c u1 u2 seed ownW zf rest a).tab (CtrIn.mu default false) = some a := by
  rw [ctrSF_tab, QueryCache.cacheQuery_of_ne _ _ (by simp)]
  exact QueryCache.cacheQuery_self _ _ _

theorem ctrSF_tab_chal_zero (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64)
    (h : ownW 0 = 0) :
    (ctrSF rho th c u1 u2 seed ownW zf rest a).tab (CtrIn.chal a 0) = some seed := by
  rw [ctrSF_tab, h]
  exact QueryCache.cacheQuery_self _ _ _

theorem ctrSF_tab_chal_ne (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64)
    (h : ownW 0 ≠ 0) :
    (ctrSF rho th c u1 u2 seed ownW zf rest a).tab (CtrIn.chal a 0) = none := by
  rw [ctrSF_tab, QueryCache.cacheQuery_of_ne _ _ (by simpa using Ne.symm h),
    QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp),
    QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
  rfl

theorem ctrSF_failed (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64)
    (h1 : u1.1 ≠ c) (h2 : u2.1 ≠ u1.1) (h3 : u2.1 ≠ c) :
    (ctrSF rho th c u1 u2 seed ownW zf rest a).failed = false := by
  simp [ctrSF, writeAt, drawAt, ctrS3, ctrS1, ctrS0, SimState.init, h1, h2, h3, ctr_cmtVal_cmt,
    ctr_muVal_cmt, ctr_cmtVal_mu, ctr_muVal_mu]
  rfl


/-- the last two steps when own vector is zero -/
theorem ctr_final_zero (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64)
    (h : ownW 0 = 0) :
    ((simHash ctrShape (CtrIn.mu default false)).run
        (ctrSF rho th c u1 u2 seed ownW zf rest a) >>= fun p5 =>
      (simHash ctrShape (CtrIn.chal (p5.1 : B64) 0)).run p5.2 >>= fun p6 =>
      (pure ((p6.1 : Bool) && !p6.2.failed) : ProbComp Bool)) =
    pure (seed && !(ctrSF rho th c u1 u2 seed ownW zf rest a).failed) := by
  rw [simHash_of_some ctrShape _ _ a (ctrSF_tab_mu rho th c u1 u2 seed ownW zf rest a), pure_bind]
  dsimp only
  rw [simHash_of_some ctrShape _ _ seed
    (ctrSF_tab_chal_zero rho th c u1 u2 seed ownW zf rest a h), pure_bind]

/-- the last two steps when own vector is not zero -/
theorem ctr_final_ne (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (seed : Bool) (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) (rest : B32) (a : B64)
    (h : ownW 0 ≠ 0) :
    ((simHash ctrShape (CtrIn.mu default false)).run
        (ctrSF rho th c u1 u2 seed ownW zf rest a) >>= fun p5 =>
      (simHash ctrShape (CtrIn.chal (p5.1 : B64) 0)).run p5.2 >>= fun p6 =>
      (pure ((p6.1 : Bool) && !p6.2.failed) : ProbComp Bool)) =
    ($ᵗ Bool : ProbComp Bool) >>= fun b =>
      pure (b && !(ctrSF rho th c u1 u2 seed ownW zf rest a).failed) := by
  rw [simHash_of_some ctrShape _ _ a (ctrSF_tab_mu rho th c u1 u2 seed ownW zf rest a), pure_bind]
  dsimp only
  rw [simHash_of_none ctrShape _ _
    (ctrSF_tab_chal_ne rho th c u1 u2 seed ownW zf rest a h), bind_assoc]
  refine bind_congr fun b => ?_
  rw [pure_bind]
  have hf : (drawAt ctrShape (CtrIn.chal a 0) b
      (ctrSF rho th c u1 u2 seed ownW zf rest a)).failed =
        (ctrSF rho th c u1 u2 seed ownW zf rest a).failed := by
    change ((ctrSF rho th c u1 u2 seed ownW zf rest a).failed || false || false) = _
    simp
  rw [hf]

/-! ## The probability that the adversary wins -/

/-- The end of the game from a state: the two hash queries of the verification. -/
def ctrTail (st : CtrSt) : ProbComp Bool :=
  (simHash ctrShape (CtrIn.mu default false)).run st >>= fun p5 =>
  (simHash ctrShape (CtrIn.chal (p5.1 : B64) 0)).run p5.2 >>= fun p6 =>
  pure ((p6.1 : Bool) && !p6.2.failed)

/-- One slot: the draws of the slots are the draw of the one slot. -/
theorem finMapM_one {α β : Type} (f : Fin 1 → ProbComp α)
    (k : (Fin 1 → α) → ProbComp β) :
    finMapM 1 f >>= k = f 0 >>= fun x => k (fun _ => x) := by
  change (f 0 >>= fun a => (pure Fin.elim0 : ProbComp (Fin 0 → α)) >>= fun rest =>
    pure (Fin.cons (α := fun _ => α) a rest)) >>= k = _
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

/-- **The simulated game of `ctrAdv` against `paperSim` as six draws and the end**: the first
message, the two commitment answers, the draws of the slot, the rest of the written commitment
answer, the message hash; then the two hash queries of the verification from the state after
`round2`. -/
theorem ctr_game_flat (rho : B32) (t : WideRk) :
    simGivenSum ctrSim ctrAdv rho t =
      ($ᵗ B32 : ProbComp B32) >>= fun c =>
      ($ᵗ (B32 × B32) : ProbComp (B32 × B32)) >>= fun u1 =>
      ($ᵗ (B32 × B32) : ProbComp (B32 × B32)) >>= fun u2 =>
      ctrDraw 0 >>= fun x =>
      ($ᵗ B32 : ProbComp B32) >>= fun rest =>
      ($ᵗ B64 : ProbComp B64) >>= fun a =>
      ctrTail (ctrSF rho (t - otherSum ctrAdv (fun _ => 0)) c u1 u2 x.1
        (ownOf ctrShape ctrRej (ctrKey rho (t - otherSum ctrAdv (fun _ => 0))) (fun _ => x))
        (fun _ => x.2.1) rest a) := by
  rw [ctr_game, ctr_start]
  refine (bind_assoc _ _ _).trans (bind_congr fun c => (pure_bind _ _).trans ?_)
  dsimp only
  rw [ctr_hash1]
  refine (bind_assoc _ _ _).trans (bind_congr fun u1 => (pure_bind _ _).trans ?_)
  dsimp only
  rw [ctr_hash2]
  refine (bind_assoc _ _ _).trans (bind_congr fun u2 => (pure_bind _ _).trans ?_)
  dsimp only
  rw [ctr_round2]
  refine (bind_assoc _ _ _).trans ?_
  rw [finMapM_one]
  refine bind_congr fun x => ?_
  rw [ctr_round2Found]
  refine (bind_assoc _ _ _).trans (bind_congr fun rest => (bind_assoc _ _ _).trans
    (bind_congr fun a => (pure_bind _ _).trans ?_))
  rfl

/-- A uniform draw always returns. -/
theorem prTrue_uniform (α : Type) [SampleableType α] :
    Pr{let _ ← ($ᵗ α : ProbComp α)}[True] = 1 :=
  (SampleableType.prEvent_uniformSample_eq_one_iff (fun _ => True)).mpr fun _ => trivial

/-- A fair coin first: the two sides of the coin are averaged. -/
theorem ofReal_half_le_bind {β : Type} (f : Bool → ProbComp β) (p : β → Prop) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ENNReal.ofReal a ≤ Pr{let y ← f true}[p y])
    (hb : ENNReal.ofReal b ≤ Pr{let y ← f false}[p y]) :
    ENNReal.ofReal ((a + b) / 2) ≤ Pr{let y ← ($ᵗ Bool : ProbComp Bool) >>= f}[p y] := by
  have h := SampleableType.natCast_card_mul_prEvent_uniformSample_bind f p
  rw [Fintype.card_bool, Fintype.sum_bool] at h
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add ha0 hb0, ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ofNat_ne_top), mul_comm]
  refine le_trans (add_le_add ha hb) (le_of_eq ?_)
  exact_mod_cast h.symm

/-- The complement of an unlikely event of a uniform draw. -/
theorem ofReal_le_not {α : Type} [SampleableType α] (bad : α → Prop) {e : ℝ}
    (he0 : 0 ≤ e)
    (h : Pr{let x ← ($ᵗ α : ProbComp α)}[bad x] ≤ ENNReal.ofReal e) :
    ENNReal.ofReal (1 - e) ≤ Pr{let x ← ($ᵗ α : ProbComp α)}[¬ bad x] := by
  have hs := prEvent_add_prEvent_not_eq_prEvent_true ($ᵗ α : ProbComp α) bad
  rw [prTrue_uniform] at hs
  rw [ENNReal.ofReal_sub _ he0, ENNReal.ofReal_one]
  refine tsub_le_iff_right.mpr ?_
  rw [← hs, add_comm]
  exact add_le_add le_rfl h

/-- The end of the game after the last draws of `round2`. -/
def ctrEnd (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (seed : Bool)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool) : ProbComp Bool :=
  ($ᵗ B32 : ProbComp B32) >>= fun rest => ($ᵗ B64 : ProbComp B64) >>= fun a =>
    ctrTail (ctrSF rho th c u1 u2 seed ownW zf rest a)

/-- Where the simulator's own vector is zero and the seed is set, the bit that the verifier
reads was written and is set: the game is won, when the three commitment hashes differ. -/
theorem ctrEnd_zero (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool)
    (h1 : u1.1 ≠ c) (h2 : u2.1 ≠ u1.1) (h3 : u2.1 ≠ c) (h : ownW 0 = 0) :
    ENNReal.ofReal 1 ≤ Pr{let b ← ctrEnd rho th c u1 u2 true ownW zf}[b = true] := by
  unfold ctrEnd
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B32) _ _ fun rest => ?_
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B64) _ _ fun a => ?_
  unfold ctrTail
  rw [ctr_final_zero rho th c u1 u2 true ownW zf rest a h,
    ctrSF_failed rho th c u1 u2 true ownW zf rest a h1 h2 h3]
  simp

/-- Where the simulator's own vector is not zero, the input that the verifier reads is fresh:
the game is won with probability one half, when the three commitment hashes differ. -/
theorem ctrEnd_ne (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (seed : Bool)
    (ownW : Fin 1 → WideRk) (zf : Fin 1 → Option Bool)
    (h1 : u1.1 ≠ c) (h2 : u2.1 ≠ u1.1) (h3 : u2.1 ≠ c) (h : ownW 0 ≠ 0) :
    ENNReal.ofReal (1 / 2) ≤ Pr{let b ← ctrEnd rho th c u1 u2 seed ownW zf}[b = true] := by
  unfold ctrEnd
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B32) _ _ fun rest => ?_
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B64) _ _ fun a => ?_
  unfold ctrTail
  rw [ctr_final_ne rho th c u1 u2 seed ownW zf rest a h,
    ctrSF_failed rho th c u1 u2 seed ownW zf rest a h1 h2 h3]
  simp only [Bool.not_false, Bool.and_true, bind_pure]
  rw [fairCoin_true]
  simp

/-- One over a number is at most one over a smaller one. -/
theorem inv_natCast_le_ofReal (N k : ℕ) (hk : 0 < k) (h : k ≤ N) :
    ((N : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hk), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast h)

/-- A uniform vector is zero with probability at most 1/256. -/
theorem wide_zero_le : Pr{let u ← ($ᵗ WideRk : ProbComp WideRk)}[u = 0] ≤
    ENNReal.ofReal (1 / 256) := by
  rw [wideRk_guess]
  have h : (256 : ℕ) ≤ modulusQ ^ rkCoeffs :=
    le_trans (by unfold modulusQ; omega) (Nat.le_self_pow (by unfold rkCoeffs; omega) _)
  have h2 := inv_natCast_le_ofReal (modulusQ ^ rkCoeffs) 256 (by omega) h
  rw [Nat.cast_pow, Nat.cast_ofNat] at h2
  exact h2

/-- The 32 bytes of a uniform commitment answer are given ones with probability at most
1/512. -/
theorem b32_fst_le (c : B32) :
    Pr{let u ← ($ᵗ (B32 × B32) : ProbComp (B32 × B32))}[u.1 = c] ≤
      ENNReal.ofReal (1 / 512) := by
  rw [SampleableType.prEvent_uniformSample_fst (fun x : B32 => x = c),
    SampleableType.prEvent_uniformSample_eq_singleton, card_B32]
  have h : (512 : ℕ) ≤ 2 ^ 256 := by
    calc (512 : ℕ) = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := inv_natCast_le_ofReal (2 ^ 256) 512 (by omega) h
  rw [Nat.cast_ofNat] at h2
  exact h2

/-- Zero less the vector of ones is not zero. -/
theorem onesRk_ne : (0 : WideRk) - onesRk ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by unfold rkCoeffs; omega⟩
  revert h0
  change ¬ ((0 : Fin modulusQ) - 1 = 0)
  decide

/-- The draws of the one slot, written out: a seed, the coin of the ideal sampler, a vector. -/
theorem ctrDraw_bind {β : Type} (k : Bool × Option Bool × WideRk → ProbComp β) :
    ctrDraw 0 >>= k =
      ($ᵗ Bool : ProbComp Bool) >>= fun seed => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ WideRk : ProbComp WideRk) >>= fun u =>
          k (seed, (if b then some true else none), u) := by
  change (($ᵗ Bool : ProbComp Bool) >>= fun seed =>
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      if b then some <$> (pure true : ProbComp Bool) else pure none) >>= fun z =>
    ($ᵗ WideRk : ProbComp WideRk) >>= fun u => pure (seed, z, u)) >>= k = _
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun seed => bind_congr fun b => ?_
  cases b <;> simp

/-- A set challenge times a vector is zero. -/
theorem ctrMulc_true (x : WideRk) : ctrMulc true x = 0 := by
  unfold ctrMulc
  exact ite_eq_left (Or.inr rfl)

/-- A challenge that is not set, times a vector that is not zero, is the vector of ones. -/
theorem ctrMulc_false (x : WideRk) (hx : x ≠ 0) : ctrMulc false x = onesRk := by
  unfold ctrMulc
  exact ite_eq_right (by simp [hx])

/-- The vector of ones is not zero. -/
theorem onesRk_ne_zero : onesRk ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by unfold rkCoeffs; omega⟩
  revert h0
  change ¬ ((1 : Fin modulusQ) = 0)
  decide

/-- The product of the shape is `ctrMulc`. -/
theorem ctrRej_mulc : ctrRej.mulc = ctrMulc := rfl

/-- With a response and a set seed the simulator's own vector is zero. -/
theorem ctr_own_true (rho : B32) (th : WideRk) (z : Bool) (u : WideRk) :
    ownOf ctrShape ctrRej (ctrKey rho th) (fun _ => (true, some z, u)) 0 = 0 := by
  change ctrScheme.commit rho z - ctrRej.mulc true th = 0
  rw [ctrRej_mulc, ctrMulc_true]
  exact sub_zero _

/-- With a response and a seed that is not set the simulator's own vector is not zero, when
the honest partial public key is not zero. -/
theorem ctr_own_false (rho : B32) (th : WideRk) (hth : th ≠ 0) (z : Bool) (u : WideRk) :
    ownOf ctrShape ctrRej (ctrKey rho th) (fun _ => (false, some z, u)) 0 ≠ 0 := by
  change ctrScheme.commit rho z - ctrRej.mulc false th ≠ 0
  rw [ctrRej_mulc, ctrMulc_false th hth]
  intro h0
  exact onesRk_ne_zero (sub_eq_zero.mp h0).symm

/-- **The draws of the slot**, for a partial public key that is not zero and three different
commitment hashes. A set seed with a response wins; a seed that is not set, or no response
and a vector that is not zero, wins with probability one half. -/
theorem ctr_core (rho : B32) (th : WideRk) (c : B32) (u1 u2 : B32 × B32) (hth : th ≠ 0)
    (h1 : u1.1 ≠ c) (h2 : u2.1 ≠ u1.1) (h3 : u2.1 ≠ c) :
    ENNReal.ofReal
        (((1 + (1 - 1 / 256) * (1 / 2)) / 2 + (1 / 2 + (1 - 1 / 256) * (1 / 2)) / 2) / 2) ≤
      Pr{let b ← ctrDraw 0 >>= fun x =>
        ctrEnd rho th c u1 u2 x.1 (ownOf ctrShape ctrRej (ctrKey rho th) (fun _ => x))
          (fun _ => x.2.1)}[b = true] := by
  rw [ctrDraw_bind]
  have hrej : ∀ seed : Bool, ENNReal.ofReal ((1 - 1 / 256) * (1 / 2)) ≤
      Pr{let b ← ($ᵗ WideRk : ProbComp WideRk) >>= fun u =>
        ctrEnd rho th c u1 u2 seed
          (ownOf ctrShape ctrRej (ctrKey rho th) (fun _ => (seed, none, u)))
          (fun _ => none)}[b = true] := fun seed => by
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_prEvent_bind_of_forall _ _ (fun u => ¬ u = 0) _
      (ofReal_le_not _ (by norm_num) wide_zero_le) fun u hu => ?_
    exact ctrEnd_ne rho th c u1 u2 seed _ _ h1 h2 h3 hu
  refine ofReal_half_le_bind _ _ (by norm_num) (by norm_num) ?_ ?_
  · refine ofReal_half_le_bind _ _ (by norm_num) (by norm_num) ?_ (hrej true)
    refine le_prEvent_bind_of_forall_le _ (prTrue_uniform WideRk) _ _ fun u => ?_
    refine ctrEnd_zero rho th c u1 u2 _ _ h1 h2 h3 ?_
    exact ctr_own_true rho th true u
  · refine ofReal_half_le_bind _ _ (by norm_num) (by norm_num) ?_ (hrej false)
    refine le_prEvent_bind_of_forall_le _ (prTrue_uniform WideRk) _ _ fun u => ?_
    refine ctrEnd_ne rho th c u1 u2 false _ _ h1 h2 h3 ?_
    exact ctr_own_false rho th hth true u

/-- The 32 bytes of a uniform commitment answer are one of two given strings with probability
at most 1/256. -/
theorem b32_pair_le (c v : B32) :
    Pr{let u ← ($ᵗ (B32 × B32) : ProbComp (B32 × B32))}[u.1 = v ∨ u.1 = c] ≤
      ENNReal.ofReal (1 / 256) := by
  refine (prEvent_or_le _ _ _).trans ?_
  refine (add_le_add (b32_fst_le v) (b32_fst_le c)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **The simulated game for a given seed and a sum that is not zero** is won with probability
at least the product written: the two factors for the three commitment hashes being
different, and the bound of `ctr_core`. -/
theorem ctr_given_ge (rho : B32) (t : WideRk) (ht : t ≠ 0) :
    ENNReal.ofReal ((1 - 1 / 512) * ((1 - 1 / 256) *
        (((1 + (1 - 1 / 256) * (1 / 2)) / 2 + (1 / 2 + (1 - 1 / 256) * (1 / 2)) / 2) / 2))) ≤
      Pr{let b ← simGivenSum ctrSim ctrAdv rho t}[b = true] := by
  rw [ctr_game_flat, otherSum_ctrAdv, sub_zero]
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B32) _ _ fun c => ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_prEvent_bind_of_forall _ _ (fun u1 : B32 × B32 => ¬ u1.1 = c) _
    (ofReal_le_not _ (by norm_num) (b32_fst_le c)) fun u1 h1 => ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_prEvent_bind_of_forall _ _ (fun u2 : B32 × B32 => ¬ (u2.1 = u1.1 ∨ u2.1 = c)) _
    (ofReal_le_not _ (by norm_num) (b32_pair_le c u1.1)) fun u2 h2 => ?_
  exact ctr_core rho t c u1 u2 ht h1 (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))

/-- **The simulated game on a uniform key** is won by `ctrAdv` with probability at least the
product written, which is 21232548225 / 34359738368, about 0.618. -/
theorem ctr_simSumGame_ge :
    ENNReal.ofReal ((1 - 1 / 256) * ((1 - 1 / 512) * ((1 - 1 / 256) *
        (((1 + (1 - 1 / 256) * (1 / 2)) / 2 + (1 / 2 + (1 - 1 / 256) * (1 / 2)) / 2) / 2)))) ≤
      Pr{let b ← simSumGame ctrSim ctrAdv}[b = true] := by
  unfold simSumGame
  refine le_prEvent_bind_of_forall_le _ (prTrue_uniform B32) _ _ fun rho => ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_prEvent_bind_of_forall _ _ (fun t : WideRk => ¬ t = 0) _
    (ofReal_le_not _ (by norm_num) wide_zero_le) fun t ht => ctr_given_ge rho t ht

/-- **The adversary `ctrAdv` wins the simulated game of `paperSim` with probability above one
half.** -/
theorem ctr_simSumGame_gt :
    (2 : ℝ≥0∞)⁻¹ < Pr{let b ← simSumGame ctrSim ctrAdv}[b = true] := by
  refine lt_of_lt_of_le ?_ ctr_simSumGame_ge
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Group101Proof
