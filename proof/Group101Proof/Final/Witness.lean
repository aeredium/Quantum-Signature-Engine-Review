import Group101Proof.Final.Resample

/-!
# The hypotheses of the final step can be met

The final step carries two hypotheses (`Statement/Target.lean`): the simulator is faithful
to the game's oracle up to a term, for the adversaries within the budgets
(`SimTransfersUpTo`), and the law of key generation holds against the oracle (`KeygenLaw`). A
theorem under hypotheses that nothing satisfies would say nothing. This file shows that they
are met, the first in its exact form `SimTransfers`, which gives it for all budgets and every
term.

* `simTransfers_lazySim`: for every scheme, the simulator that answers hash queries by lazy
  sampling into a table of its own, refuses every signing query and never gives the game up is
  faithful to the game's oracle, for the forger that runs the adversary with every signing query
  refused. Its world and the game's are the same run. This simulator is of no use to the
  simulation lemma, since it does not sign; it shows that `SimTransfers` is not contradictory,
  and it is the base case of the proof for a simulator that does sign.
* `simTransfersUpTo_lazySim`: so the hypothesis the final step carries holds for that simulator
  and that forger, for all budgets and every term.
* `lemmaFinalStep_lazySim`: for that simulator the bound of the final step holds under the law
  of key generation alone, for every adversary and with no term.
* `keygenLaw_unitScheme`, `finalStep_hypotheses_satisfiable`: there is a scheme, with one value
  in every type, for which both hypotheses hold, the first for all budgets and every term. It
  is a check of consistency and nothing more: its verifier accepts everything.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The simulator that only keeps a table.** Hash queries are answered by lazy sampling into
its own table, the setup does nothing, every signing query is refused, and the flag is never
raised. It is marked reducible so that its state is seen to be a table. -/
@[reducible] def lazySim : SignSimulator S where
  St := S.roSpec.QueryCache
  init := ∅
  ro := S.roSpec.randomOracle
  setup := fun _ _ _ _ => pure ()
  sign := ⟨fun q => pure q.refuse⟩
  failed := fun _ => false

/-- The signer that refuses every query. -/
def refuseSign : QueryImpl (signSpec S) (SchemeComp S) := ⟨fun q => pure q.refuse⟩

/-- The oracles of that simulator are those of the game: sampling as it is, hashing by lazy
sampling. -/
theorem lazySim_base : (lazySim S).base = S.roSpec.romImpl := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- **A run against the simulator that only keeps a table is a run against the game's oracle
with every signing query refused.** Forgetting the record of started sessions, the two runs from
a table are the same program. By induction on the adversary: a hash query or a coin is answered
alike, and a signing query is refused on both sides. -/
theorem lazy_tracked_run {α : Type}
    (oa : OracleComp ((unifSpec + S.roSpec) + signSpec S) α) (tr : SimTrack S)
    (c : S.roSpec.QueryCache) :
    (fun w : (α × SimTrack S) × S.roSpec.QueryCache => (w.1.1, w.2)) <$>
        ((simulateQ (lazySim S).tracked oa).run tr).run c =
      (simulateQ S.roSpec.romImpl
        (simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S) oa)).run c := by
  induction oa using OracleComp.inductionOn generalizing tr c with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with t | q
    · have hL : (simulateQ (lazySim S).tracked
          ((liftM ((unifSpec + S.roSpec + signSpec S).query (Sum.inl t)) :
            OracleComp (unifSpec + S.roSpec + signSpec S) _) >>= k)).run tr =
          (StateT.lift ((lazySim S).base t) : StateT (SimTrack S) _ _).run tr >>= fun p =>
            (simulateQ (lazySim S).tracked (k p.1)).run p.2 := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
        rfl
      have hR : simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S)
          ((liftM ((unifSpec + S.roSpec + signSpec S).query (Sum.inl t)) :
            OracleComp (unifSpec + S.roSpec + signSpec S) _) >>= k) =
          (liftM ((unifSpec + S.roSpec).query t) : SchemeComp S _) >>= fun u =>
            simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S) (k u) := by
        simp only [simulateQ_query_bind, OracleQuery.input_query]
        rfl
      rw [hL, hR]
      have e1 : ((StateT.lift ((lazySim S).base t) : StateT (SimTrack S) _ _).run tr >>= fun p =>
          (simulateQ (lazySim S).tracked (k p.1)).run p.2).run c =
          (S.roSpec.romImpl t).run c >>= fun p =>
            ((simulateQ (lazySim S).tracked (k p.1)).run tr).run p.2 := by
        rw [lazySim_base]
        simp only [StateT.run_lift, bind_assoc, pure_bind]
        exact StateT.run_bind _ _ _
      have e2 : (simulateQ S.roSpec.romImpl ((liftM ((unifSpec + S.roSpec).query t) :
          SchemeComp S _) >>= fun u =>
            simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S) (k u))).run c =
          (S.roSpec.romImpl t).run c >>= fun p =>
            (simulateQ S.roSpec.romImpl
              (simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S) (k p.1))).run p.2 := by
        rw [simulateQ_query_bind]
        exact StateT.run_bind _ _ _
      rw [e1, e2]
      exact (map_bind _ _ _).trans (bind_congr fun p => ih _ _ _)
    · have hL : (simulateQ (lazySim S).tracked
          ((liftM ((unifSpec + S.roSpec + signSpec S).query (Sum.inr q)) :
            OracleComp (unifSpec + S.roSpec + signSpec S) _) >>= k)).run tr =
          (simulateQ (lazySim S).tracked (k q.refuse)).run (tr.after q) := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
        rfl
      have hR : simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S)
          ((liftM ((unifSpec + S.roSpec + signSpec S).query (Sum.inr q)) :
            OracleComp (unifSpec + S.roSpec + signSpec S) _) >>= k) =
          simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S) (k q.refuse) := by
        simp only [simulateQ_query_bind, OracleQuery.input_query]
        rfl
      rw [hL, hR]
      exact ih _ _ _

variable {S}

/-- **The forger of the uniform-key game built from an adversary by refusing to sign.** It
runs the first stage on the seed, sets the honest partial public key to the vector less the
adversary's two, and runs the second stage with every signing query refused. Its hash queries
are those of the adversary. -/
def refuseForger (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    SchemeComp S (S.Msg × S.Ctx × S.Sig) := do
  let (tt, st) ← A.choose rho
  simulateQ ((unifSpec + S.roSpec).passthrough + refuseSign S)
    (A.main st (t - otherSum A tt) (S.publicKey rho t))

/-- The setup of that simulator does nothing. -/
theorem lazySim_setup (h : Party) (rho : B32) (th : S.Rk) (pk : S.PK)
    (c : S.roSpec.QueryCache) : ((lazySim S).setup h rho th pk).run c = pure ((), c) := rfl

/-- **The hypothesis on the simulator is met, for every scheme.** The simulator that only keeps
a table is faithful to the game's oracle for `refuseForger`. -/
theorem simTransfers_lazySim : SimTransfers (lazySim S) refuseForger := by
  refine simTransfers_of_pointwise _ _ fun A rho t => ?_
  rw [schemeRuntime_evalDist_true]
  unfold simGivenSum chooseRun simEnd simTail refuseForger
  rw [lazySim_base]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, bind_assoc, pure_bind, map_bind]
  refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun z _ => ?_
  rw [← lazy_tracked_run S _ ⟨[], []⟩ z.2]
  simp only [bind_map_left]
  refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun y _ => ?_
  simp only [StateT.run_pure, pure_bind, Functor.map_map, Bool.not_false, Bool.and_true]
  rw [← bind_pure_comp]
  refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  simp only [map_pure]
  refine prEvent_pure_mono fun h => ?_
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **The hypothesis that the final step carries is met, for every scheme**, for all budgets
and every term: the simulator that only keeps a table is faithful to the game's oracle for
`refuseForger`, up to any term, for the adversaries within any budgets. -/
theorem simTransfersUpTo_lazySim (qS qRO : ℕ) (delta : ℝ≥0∞) :
    Statement.SimTransfersUpTo (lazySim S) refuseForger qS qRO delta :=
  simTransfersUpTo_of_exact _ _ qS qRO delta simTransfers_lazySim

/-- **The bound of the final step for the simulator that only keeps a table**, for every scheme,
under the law of key generation alone, for every adversary and with no term: the exact form of
the hypothesis on the simulator holds for it (`simTransfers_lazySim`), so no budget and no
term is needed. -/
theorem lemmaFinalStep_lazySim (R₀ : Reductions S) (hkg : KeygenLaw S) :
    ∀ A : IdealAdversary S,
      simAdvantage S (lazySim S) A ≤
        (finalReductions (lazySim S) refuseForger (KeyResampler.fibre S) R₀).finalTerms A := by
  intro A
  refine (simAdvantage_le_simSumGame (lazySim S) A).trans ?_
  refine (add_le_add ((simTransfers_lazySim A).trans
    (uniformKeyAdvantage_le_fibre hkg (refuseForger A))) le_rfl).trans ?_
  change _ ≤ keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) (refuseForger A)) +
    pieceMLWEAdvantage S (honestDistinguisher (lazySim S) A) +
      pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) (refuseForger A))
  rw [add_right_comm]

/-- A scheme in which every type has one value and the verifier accepts everything. It serves
only to show that the hypotheses of the final step are consistent. -/
def unitScheme : Scheme where
  Msg := Unit
  Ctx := Unit
  Group := Unit
  PK := Unit
  LSK := Unit
  Sig := Unit
  Rk := Unit
  Piece := Unit
  Mask := Unit
  Chal := Unit
  Resp := Unit
  ιRO := Unit
  roSpec := fun _ => Unit
  slots := 0
  maxAttempts := 0
  mldsa := ⟨pure ((), ()), fun _ _ _ => pure (), fun _ _ _ => pure true⟩
  ctxDKG := ()
  ctxTrial := ()
  msgOfHash := fun _ => ()
  expandPiece := fun _ => ()
  dealerPiece := pure ()
  partialKey := fun _ _ => ()
  publicKey := fun _ _ => ()
  trOf := fun _ => default
  sampleMask := pure ()
  sampleTarget := pure ()
  commit := fun _ _ => ()
  hashCommit := fun _ _ _ => pure default
  challenge := fun _ _ _ _ => pure ()
  respond := fun _ _ _ => pure none
  combine := fun _ _ _ _ _ => pure none

/-- **The law of key generation holds for the scheme with one value in every type.** -/
theorem keygenLaw_unitScheme : KeygenLaw unitScheme := by
  intro f
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  simp only [run'_lift_bind]
  have hk : unitScheme.mldsa.keygen = pure ((), ()) := rfl
  have hd : unitScheme.dealerPiece = pure () := rfl
  rw [hk, hd]
  simp only [map_bind]
  exact (OracleComp.prEvent_bind_const _ _).symm

/-- **The two hypotheses of the final step hold together for some scheme and simulator**, the
hypothesis on the simulator for all budgets and every term. -/
theorem finalStep_hypotheses_satisfiable :
    ∃ (S : Scheme) (sim : SignSimulator S)
      (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)),
      (∀ (qS qRO : ℕ) (delta : ℝ≥0∞), Statement.SimTransfersUpTo sim F qS qRO delta) ∧
        KeygenLaw S :=
  ⟨unitScheme, lazySim unitScheme, refuseForger, simTransfersUpTo_lazySim,
    keygenLaw_unitScheme⟩

end Group101Proof
