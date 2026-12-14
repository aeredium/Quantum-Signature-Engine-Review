import Group101Proof.StepA.CoupleRun

/-!
# Step A with the bad event left as a probability

`StepA/PlanRound1.md`, file 4. Under `VerifyShape`, for every scheme, shape of the hash and of
the response, coin, adversary, seed and vector:

* `stepA_until_bad`: the simulated game and the game of the forger `stepAForger` compare until the
  flag or the bad event `StepBad`;
* `stepA_transfer`: the simulated game on the key of the seed and the vector is won at most as
  often as the forger's output verifies under the oracle of the game, plus the probability
  that, at the end of the simulated game, the flag is down, no session was started on the pair
  of the forgery, and `StepBad` holds for that pair.

No separation of the inputs of the hash is assumed here, and no bound on the adversary. The
bad event is bounded in `StepA/BadBound.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## The verification in two parts -/

/-- The program of the verifier after the message hash, on the simulator's oracles, is a run
of challenge-hash queries on the simulator's table. -/
theorem chalAsk_sim (mu : H.Mu) {α : Type} (c : OracleComp (chalSpec H) α) :
    simulateQ (simBase H) (simulateQ (chalAsk H mu) c) = simulateQ (chalSim H mu) c :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun hi => by
    change simulateQ (simBase H) (H.seedRead mu hi <$>
      (liftM ((unifSpec + S.roSpec).query (Sum.inr (H.chalIn mu hi))) : SchemeComp S _)) = _
    rw [simulateQ_map]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    refine StateT.ext fun st => ?_
    rw [StateT.run_map]
    rfl) c

/-- The program of the verifier after the message hash, with the table of the game, is a run
of challenge-hash queries on that table. -/
theorem chalAsk_ro (mu : H.Mu) {α : Type} (c : OracleComp (chalSpec H) α)
    (G : S.roSpec.QueryCache) :
    schemeRun S (simulateQ (chalAsk H mu) c) G = (simulateQ (chalRO H mu) c).run G := by
  unfold schemeRun
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := chalRO H mu) (fun hi => by
    change simulateQ (unifFwdImpl S.roSpec + S.roSpec.randomOracle) (H.seedRead mu hi <$>
      (liftM ((unifSpec + S.roSpec).query (Sum.inr (H.chalIn mu hi))) : SchemeComp S _)) = _
    rw [simulateQ_map]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    refine StateT.ext fun st => ?_
    rw [StateT.run_map]
    rfl) c]

/-- **The verification on the simulator's oracles**, under `VerifyShape`: the message hash of
the pair, then the challenge-hash queries of `core`. -/
theorem simVerify_eq (V : VerifyShape H) (pk : S.PK) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig)
    (st : SimState H) :
    (simulateQ (simBase H) (S.mldsa.verify pk (msg, ctx) sig)).run st =
      (simHash H (H.muIn (S.trOf pk) msg ctx)).run st >>= fun r =>
        (simulateQ (chalSim H (H.muRead (S.trOf pk) msg ctx r.1))
          (V.core pk (H.muRead (S.trOf pk) msg ctx r.1) sig)).run r.2 := by
  rw [V.verify_eq]
  change (simulateQ (simBase H)
    ((liftM ((unifSpec + S.roSpec).query (Sum.inr (H.muIn (S.trOf pk) msg ctx))) :
      SchemeComp S _) >>= fun a =>
        simulateQ (chalAsk H (H.muRead (S.trOf pk) msg ctx a))
          (V.core pk (H.muRead (S.trOf pk) msg ctx a) sig))).run st = _
  rw [simulateQ_run_query_bind]
  refine bind_congr fun r => ?_
  rw [chalAsk_sim]

/-- **The verification with the table of the game**, under `VerifyShape`. -/
theorem roVerify_eq (V : VerifyShape H) (pk : S.PK) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig)
    (G : S.roSpec.QueryCache) :
    schemeRun S (S.mldsa.verify pk (msg, ctx) sig) G =
      (S.roSpec.randomOracle (H.muIn (S.trOf pk) msg ctx)).run G >>= fun r =>
        (simulateQ (chalRO H (H.muRead (S.trOf pk) msg ctx r.1))
          (V.core pk (H.muRead (S.trOf pk) msg ctx r.1) sig)).run r.2 := by
  rw [V.verify_eq, schemeRun_bind, schemeRun_roQuery]
  refine bind_congr fun r => ?_
  rw [chalAsk_ro]

/-- **One challenge-hash query of the verification on the two sides.** With the flag down and
no `StepBad`, the input is not held by the simulator's table alone: such an input would be a
challenge input at the value of a session, and that value would be the value of the forgery. -/
theorem chal_step (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (a : S.roSpec.Range (H.muIn k.tr msg ctx)) (hi : H.High) (st : SimState H)
    (G : S.roSpec.QueryCache) (hb : ¬VerBad H msg ctx st) (hC : Cpl H st G)
    (hk : st.key = some k) (ha : st.tab (H.muIn k.tr msg ctx) = some a) :
    RelLe (fun (s : SimState H) (g : S.roSpec.QueryCache) =>
        Cpl H s g ∧ s.key = some k ∧ s.tab (H.muIn k.tr msg ctx) = some a)
      (VerBad H msg ctx)
      ((chalSim H (H.muRead k.tr msg ctx a) hi).run st)
      ((chalRO H (H.muRead k.tr msg ctx a) hi).run G) := by
  change RelLe _ _
    ((fun r => (H.seedRead (H.muRead k.tr msg ctx a) hi r.1, r.2)) <$>
      (simHash H (H.chalIn (H.muRead k.tr msg ctx a) hi)).run st)
    ((fun r => (H.seedRead (H.muRead k.tr msg ctx a) hi r.1, r.2)) <$>
      (S.roSpec.randomOracle (H.chalIn (H.muRead k.tr msg ctx a) hi)).run G)
  refine RelLe.map (hash_ro _ st G hC fun h1 h2 => ?_) _ _ (fun z hz => Or.inl hz)
    fun r s g hm _ hR => ⟨rfl, fun hnb => ⟨hR, ?_, ?_⟩⟩
  · obtain ⟨k', hk', h⟩ := hC.written _ h1 h2
    have ek : k' = k := Option.some.inj (hk'.symm.trans hk)
    subst ek
    rcases h with ⟨w, hw⟩ | ⟨sid, msg', ctx', n, ph, a', hi', hs, ha', e⟩
    · exact H.cmt_ne_chal _ _ _ _ _ hw.symm
    · exact hb (Or.inr ⟨k', hk, Or.inr ⟨sid, msg', ctx', n, ph, a, a', hs, ha, ha',
        (H.chalIn_inj _ _ _ _ e).1⟩⟩)
  · exact (simHash_ext _ st (r, s) hm).1.key.trans hk
  · exact (simHash_ext _ st (r, s) hm).1.tab (fun hf => hnb (Or.inl hf)) _ _ ha

/-- **The verification of a forgery on the two sides**, under `VerifyShape`, from related
states: on the simulator's oracles and with the table of the game, the two compare until the
flag or `StepBad`. -/
theorem verify_rel (V : VerifyShape H) (h : Party) (rho : B32) (th : S.Rk) (pk : S.PK)
    (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig) (st : SimState H) (G : S.roSpec.QueryCache)
    (hC : Cpl H st G) (hk : st.key = some ⟨h, rho, th, S.trOf pk, pk⟩) :
    RelLe (fun (_ : SimState H) (_ : S.roSpec.QueryCache) => True) (VerBad H msg ctx)
      ((simulateQ (simBase H) (S.mldsa.verify pk (msg, ctx) sig)).run st)
      (schemeRun S (S.mldsa.verify pk (msg, ctx) sig) G) := by
  rw [simVerify_eq V, roVerify_eq V]
  by_cases hw : st.tab (H.muIn (S.trOf pk) msg ctx) ≠ none ∧
      G (H.muIn (S.trOf pk) msg ctx) = none
  · refine RelLe.of_bad _ fun z hz => ?_
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hb : VerBad H msg ctx st := Or.inr ⟨_, hk, Or.inl (hC.written _ hw.1 hw.2)⟩
    exact hb.ext ((simHash_ext _ st r hr).1.trans (chalSim_ext _ _ _ z hz))
  · refine RelLe.bind (hash_ro _ st G hC fun h1 h2 => hw ⟨h1, h2⟩)
      (fun a s g hm _ hR => ?_)
      (fun z hz w hw' => VerBad.ext (Or.inl hz) (chalSim_ext _ _ _ w hw'))
    obtain ⟨he, ha⟩ := simHash_ext _ st (a, s) hm
    refine RelLe.weaken (RelLe.simulateQ_run (chalSim H _) (chalRO H _)
      (fun hi s1 g1 hb hR1 => chal_step ⟨h, rho, th, S.trOf pk, pk⟩ msg ctx a hi s1 g1 hb
        hR1.1 hR1.2.1 hR1.2.2)
      (fun hi s1 hb z hz => ?_) (V.core pk _ sig) s g fun _ => ⟨hR, he.key.trans hk, ha⟩)
      fun _ _ _ => trivial
    change z ∈ support ((fun r => (H.seedRead _ hi r.1, r.2)) <$>
      (simHash H (H.chalIn _ hi)).run s1) at hz
    rw [support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact hb.ext (simHash_ext _ s1 r hr).1

/-! ## The two games -/

variable (H) (F : RejShape S) (coin : ProbComp Bool)

/-- What the simulator is told of the key, in the game on the seed `rho` and the vector `t`,
when the adversary chose the vectors `tt`. -/
def stepKey (A : IdealAdversary S) (rho : B32) (t : S.Rk) (tt : Party → S.Rk) : SimKey S :=
  ⟨A.honest, rho, t - otherSum A tt, S.trOf (S.publicKey rho t), S.publicKey rho t⟩

/-- **The simulated game on a seed and a vector, with its last state**: whether the
verification accepted; the adversary's output and the record of sessions; and the state of the
simulator after the verification. -/
def simLast (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    ProbComp (Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H)) :=
  (simulateQ (simBase H) (A.choose rho)).run (SimState.init H) >>= fun z =>
    (simulateQ (simRunImpl (paperSim H F coin))
        (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))).run
      (⟨[], []⟩, ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H)) >>= fun y =>
    (fun v : Bool × SimState H => (v.1, ((y.1, y.2.1), v.2))) <$>
      (simulateQ (simBase H)
        (S.mldsa.verify (S.publicKey rho t) (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2

/-- **The simulated game on a seed and a vector as one run**, for every simulator: the first
stage, the setup, the second stage against the one handler, the verification, the test. -/
theorem simGivenSum_eq_run (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32)
    (t : S.Rk) :
    simGivenSum sim A rho t = chooseRun sim A rho >>= fun z =>
      (sim.setup A.honest rho (t - otherSum A z.1.1) (S.publicKey rho t)).run z.2 >>= fun u =>
      (simulateQ (simRunImpl sim)
          (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))).run (⟨[], []⟩, u.2) >>=
        fun y =>
      (simulateQ sim.base
          (S.mldsa.verify (S.publicKey rho t) (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
      pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !sim.failed v.2) := by
  unfold simGivenSum simEnd simTail simRunImpl
  refine bind_congr fun z => ?_
  simp only [StateT.run_bind, bind_assoc, ← flatten_run, bind_map_left]
  rfl

/-- The simulated game of the statement is the game with its last state, and then the test of
the win. -/
theorem simGivenSum_eq_last (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    simGivenSum (paperSim H F coin) A rho t =
      simLast H F coin A rho t >>= fun w =>
        pure (w.1 && !decide ((w.2.1.1.1, w.2.1.1.2.1) ∈ w.2.1.2.signed) && !w.2.2.failed) := by
  rw [simGivenSum_eq_run]
  unfold chooseRun simLast
  rw [paperSim_base, bind_assoc]
  refine bind_congr fun z => ?_
  change (pure ((), ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H)) :
    ProbComp (Unit × SimState H)) >>= _ = _
  erw [pure_bind]
  rw [bind_assoc]
  refine bind_congr fun y => ?_
  rw [bind_map_left]
  rfl

/-- The game of the forger with the table of the game, in its three parts. -/
theorem forger_run (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    schemeRun S (stepAForger H F coin A rho t >>= fun o =>
        S.mldsa.verify (S.publicKey rho t) (o.1, o.2.1) o.2.2) ∅ =
      fr H ((simulateQ (fwdBase H) (A.choose rho)).run (SimState.init H)) ∅ >>= fun z =>
        fr H ((simulateQ (fwdImpl H F coin)
            (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))).run
          ({ z.2.1 with key := some (stepKey A rho t z.1.1) } : SimState H)) z.2.2 >>= fun y =>
        schemeRun S (S.mldsa.verify (S.publicKey rho t) (y.1.1, y.1.2.1) y.1.2.2) y.2.2 := by
  unfold stepAForger fr
  simp only [schemeRun_bind, bind_assoc, bind_map_left, pure_bind]
  rfl

/-- The empty table of the game against the first state of the simulator. -/
theorem cpl_init : Cpl H (SimState.init H) ∅ :=
  ⟨fun _ _ => rfl, fun _ _ h => (by cases h), fun _ h _ => absurd rfl h⟩

variable {H}

/-- **The simulated game and the game of the forger compare until the flag or the bad event**,
under `VerifyShape`. -/
theorem stepA_until_bad (V : VerifyShape H) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    RelLe (fun (_ : ((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H)
        (_ : S.roSpec.QueryCache) => True)
      (fun w : ((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H =>
        VerBad H w.1.1.1 w.1.1.2.1 w.2)
      (simLast H F coin A rho t)
      (schemeRun S (stepAForger H F coin A rho t >>= fun o =>
        S.mldsa.verify (S.publicKey rho t) (o.1, o.2.1) o.2.2) ∅) := by
  rw [forger_run]
  unfold simLast
  refine RelLe.bind (base_run_cpl (A.choose rho) (SimState.init H) ∅ fun _ => cpl_init H)
    (fun a s p hm _ hR => ?_) (fun z hz w hw => ?_)
  · obtain ⟨st', G⟩ := p
    obtain ⟨rfl, hC⟩ := hR
    dsimp only
    have hkn : st'.key = none := (simBase_ext _ _ (a, st') hm).key
    have hC0 : Cpl H ({ st' with key := some (stepKey A rho t a.1) } : SimState H) G :=
      ⟨hC.none_none, hC.sub, fun x h1 h2 => by
        obtain ⟨k, hk, -⟩ := hC.written x h1 h2
        rw [hkn] at hk
        cases hk⟩
    rw [runImpl_run]
    refine RelLe.bind (R := StepRel H (stepKey A rho t a.1))
      (bad := fun s : SimTrack S × SimState H => s.2.failed = true)
      (RelLe.simulateQ_run (simRunImpl (paperSim H F coin)) (runImpl H (fwdImpl H F coin))
        (fun q s1 s1' _ hR1 => main_cpl H F coin _ q s1 s1' hR1)
        (fun q s1 hs1 z hz => (paper_run_ext H F coin q s1 z hz).flag hs1) _ _ _
        fun _ => ⟨rfl, hC0, rfl⟩)
      (fun out s2 p2 _ _ hR2 => ?_) (fun z hz w hw => ?_)
    · obtain ⟨st2', G2⟩ := p2
      obtain ⟨e, hC2, hk2⟩ := hR2
      dsimp only at e
      subst e
      dsimp only
      exact RelLe.map_left _ (verify_rel V A.honest rho _ (S.publicKey rho t) out.1 out.2.1
        out.2.2 s2.2 G2 hC2 hk2) (fun z hz => hz) fun _ _ _ _ _ _ _ => trivial
    · rw [support_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact Or.inl ((simBase_ext _ _ v hv).flag hz)
  · obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine Or.inl ((simBase_ext _ _ v hv).flag ?_)
    exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
      (simRunImpl (paperSim H F coin))
      (fun s : SimTrack S × SimState H => s.2.failed = true)
      (fun q s1 hs1 z hz => (paper_run_ext H F coin q s1 z hz).flag hs1) _
      (s₀ := (⟨[], []⟩, ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H))) hz y hy

/-- **Where the flag is down and the bad event does not hold, the forger wins when the
simulated game is won**, under `VerifyShape`: the verification accepts in the simulated game,
with the flag down and without `StepBad`, at most as often as the forger's output verifies
under the oracle of the game. -/
theorem stepA_good_le (V : VerifyShape H) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    Pr{let w ← simLast H F coin A rho t}[
        w.1 = true ∧ ¬VerBad H w.2.1.1.1 w.2.1.1.2.1 w.2.2] ≤
      Pr{let z ← schemeRun S (stepAForger H F coin A rho t >>= fun o =>
        S.mldsa.verify (S.publicKey rho t) (o.1, o.2.1) o.2.2) ∅}[z.1 = true] := by
  have key := stepA_until_bad F coin V A rho t
    (fun w => pure (w.1 = true ∧ ¬VerBad H w.2.1.1.1 w.2.1.1.2.1 w.2.2))
    (fun z => pure (z.1 = true)) (fun z hz => prEvent_pure_false fun h => h.2 hz)
    (fun a s t _ _ _ => prEvent_pure_mono fun h => h.1)
  rwa [bind_pure_comp, bind_pure_comp] at key

/-- **Step A with the bad event left as a probability**, under `VerifyShape`, for every
adversary, seed and vector: the simulated game is won at most as often as the output of
`stepAForger` verifies under the oracle of the game, plus the probability that at the end of
the simulated game the flag is down, no session was started on the pair of the forgery, and
`StepBad` holds for that pair. -/
theorem stepA_transfer (V : VerifyShape H) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    Pr{let b ← simGivenSum (paperSim H F coin) A rho t}[b = true] ≤
      (schemeRuntime S).evalDist (do
        let (msg, ctx, sig) ← stepAForger H F coin A rho t
        S.mldsa.verify (S.publicKey rho t) (msg, ctx) sig) {true} +
      Pr{let w ← simLast H F coin A rho t}[
        w.2.2.failed = false ∧ (w.2.1.1.1, w.2.1.1.2.1) ∉ w.2.1.2.signed ∧
          StepBad H w.2.1.1.1 w.2.1.1.2.1 w.2.2] := by
  have e2 : (schemeRuntime S).evalDist (do
        let (msg, ctx, sig) ← stepAForger H F coin A rho t
        S.mldsa.verify (S.publicKey rho t) (msg, ctx) sig) {true} =
      Pr{let z ← schemeRun S (stepAForger H F coin A rho t >>= fun o =>
        S.mldsa.verify (S.publicKey rho t) (o.1, o.2.1) o.2.2) ∅}[z.1 = true] := by
    rw [schemeRuntime_evalDist_true]
    unfold schemeRun
    rw [StateT.run'_eq, prEvent_map]
  rw [e2, simGivenSum_eq_last, bind_pure_comp, prEvent_map]
  refine (prEvent_le_prEvent_add_prEvent_and_not (simLast H F coin A rho t) _
    (fun w => w.1 = true ∧ ¬VerBad H w.2.1.1.1 w.2.1.1.2.1 w.2.2)).trans ?_
  refine add_le_add (stepA_good_le F coin V A rho t) ?_
  refine prEvent_mono _ _ _ fun w hw => ?_
  obtain ⟨hwin, hnot⟩ := hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hwin
  obtain ⟨⟨hacc, hns⟩, hfl⟩ := hwin
  refine ⟨hfl, hns, ?_⟩
  by_contra hnb
  refine hnot ⟨hacc, fun hv => ?_⟩
  rcases hv with hv | hv
  · rw [hfl] at hv
    cases hv
  · exact hnb hv

end Group101Proof
