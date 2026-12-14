import Group101Proof.Engine.Hash2
import Group101Proof.StepA.TransferApart

/-!
# Step A for the second model, with no premise left but the budgets

`Engine/PlanStepA.md`, file 3. `StepA/TransferApart.lean` proves the faithfulness of the
simulator with an added term (`stepA_upTo`) under three premises on the hash and the verifier.
All three are proven here for the second model:

* `cmtMuApart_engine2`: for every party, no input of the commitment hash is an input of the
  message hash, from the byte `0xC1`;
* `chalMuTied_engine2`: an input of the challenge hash that is an input of the message hash
  under `tr` is at the value `tr`. An input of the challenge hash begins with the 64 bytes of
  `mu` and an input of the message hash with the 64 bytes of `tr`. The function of the
  definition is the identity of 64 bytes;
* `verifyShape_engine2`: the verifier of the model asks the message hash of the pair it is
  given under the value `tr` of the public key, and then the challenge hash once, at the value
  read and the high part it recomputes. The verifier is that of the first model, unchanged,
  and the definition `VerifyShape` is unchanged.

Then:

* `engine2_premises`: every premise of the target but the faithfulness of the simulator, for
  the second model, under a finite `negl` and `ShortLaw`, as `engine_premises'` has them for
  the first;
* `engine2_stepA`: `SimTransfersUpTo` for the simulator of the paper and the forger of step A
  on the shapes of the second model, with the term `qROs / 2^512`, for every budget of the
  simulation; `engine2_stepA_least` is the same at the least budget, with no hypothesis;
* `engine2_finalStep`: the final step with that term, for every adversary within the budgets.

None of these is about the signing code itself. `Engine/PlanStepA.md`,
section 6, lists what stands between the second model and the code.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

variable (P : EngineParams)

/-- **The commitment inputs of every party are no inputs of the message hash**, in the second
model. -/
theorem cmtMuApart_engine2 (h : Party) : CmtMuApart (engineHash2 P) h :=
  fun tr w tr' msg ctx => cmtInput2_ne_muInput P tr h w tr' msg ctx

/-- An input of the challenge hash that is an input of the message hash has, as its value
`mu`, the value `tr` of that input: both begin with 64 bytes. -/
theorem chalInput_eq_muInput (mu : B64) (hi : HighVec 6) (tr : B64) (msg : Msg) (ctx : Ctx)
    (h : chalInput P mu hi = muInput tr msg ctx) : mu = tr := by
  unfold chalInput muInput at h
  obtain ⟨h1, -⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  exact Vector.toList_inj.1 h1

/-- **A challenge input that is a message-hash input under `tr` is at the value `tr`.** -/
theorem chalMuTied_engine2 : ChalMuTied (engineHash2 P) (fun tr : B64 => tr) :=
  fun mu hi tr msg ctx h => chalInput_eq_muInput P mu hi tr msg ctx h

/-- What the verifier of the model does once the message hash is read: the challenge hash
once, at the high part recomputed from the key and the signature, and the three tests. -/
noncomputable def verifyCore2 (pk : PK) (_mu : B64) (sig : Sig) :
    OracleComp (chalSpec (engineHash2 P)) Bool :=
  (liftM ((chalSpec (engineHash2 P)).query (verifyW1 P pk (P.sampleInBall sig.1) sig)) :
      OracleComp (chalSpec (engineHash2 P)) B64) >>= fun b =>
    pure (normLt sig.2.1 524092 && decide (hintWeight sig.2.2 ≤ 55) &&
      decide (first48 b = sig.1))

/-- **The verifier of the second model has the shape**: the message hash of the pair it is
given, then one query of the challenge hash at the value read. -/
noncomputable def verifyShape_engine2 : VerifyShape (engineHash2 P) where
  core := verifyCore2 P
  verify_eq := fun pk msg ctx sig => by
    change verify P pk (msg, ctx) sig = _
    unfold verify verifyCore2
    refine bind_congr fun a => ?_
    simp only [simulateQ_bind, simulateQ_pure]
    rfl

/-- **Every premise of the target but the faithfulness of the simulator holds for the second
model**, given a finite `negl` and the law of the short challenges. -/
theorem engine2_premises (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel2 P) qS)) :
    SeedPieceLaw (engineModel2 P) ∧ HashCostBound (engineModel2 P) engineCost ∧
      IdealBudget (engineModel2 P) engineCost nC qS qRO (engineQROm2 P nC qS qRO) ∧
      RejLaw (engineRej2 P) (engineTerms engineEps negl) shortB engineCoin ∧
      ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
        (slotSessions (engineModel2 P) qS) ∧
      EntropyLaw (engineHash2 P) ∧ TermsSane (engineTerms engineEps negl) ∧
      0 < (engineModel2 P).slots ∧
      SimBudget (engineModel2 P) engineCost qS (engineQROm2 P nC qS qRO)
        (engineQROi2 P qS (engineQROm2 P nC qS qRO)) ∧
      KeygenLaw (engineModel2 P) :=
  ⟨seedPieceLaw_engine2 P, hashCostBound_engine2 P, idealBudget_engine2 P nC qS qRO,
    rejLaw_engine2 P negl, hshort, entropyLaw_engine2 P, termsSane_engine' negl hnegl,
    engine2_slots_pos P, simBudget_engine2 P qS _, keygenLaw_engine2 P⟩

/-- **The three premises of step A hold for the second model**: the shape of the verifier,
the separation of the commitment inputs of every party from the message-hash inputs, and the
tie of the challenge inputs. -/
theorem engine2_stepA_premises :
    Nonempty (VerifyShape (engineHash2 P)) ∧ (∀ h, CmtMuApart (engineHash2 P) h) ∧
      ChalMuTied (engineHash2 P) (fun tr : B64 => tr) :=
  ⟨⟨verifyShape_engine2 P⟩, cmtMuApart_engine2 P, chalMuTied_engine2 P⟩

/-- **Step A for the second model.** For every budget of the simulation: a win in the
simulated game on a uniform key is at most as likely as a forgery of the forger of step A
under the game's oracle, plus `qROs / 2^512`. -/
theorem engine2_stepA (qS qRO qROs : ℕ)
    (hb : SimBudget (engineModel2 P) engineCost qS qRO qROs) :
    SimTransfersUpTo (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
      (stepAForger (engineHash2 P) (engineRej2 P) engineCoin) qS qRO
      ((qROs : ℝ≥0∞) / 2 ^ 512) :=
  stepA_upTo (engineRej2 P) engineCoin (verifyShape_engine2 P) (chalMuTied_engine2 P)
    (cmtMuApart_engine2 P) (entropyLaw_engine2 P) (engine2_slots_pos P)
    (hashCostBound_engine2 P) hb

/-- **Step A for the second model at the least budget**, with no hypothesis: the term is
`(qRO + qS·58 + 2) / 2^512` (`engineQROi2_eq`). -/
theorem engine2_stepA_least (qS qRO : ℕ) :
    SimTransfersUpTo (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
      (stepAForger (engineHash2 P) (engineRej2 P) engineCoin) qS qRO
      (((engineQROi2 P qS qRO : ℕ) : ℝ≥0∞) / 2 ^ 512) :=
  engine2_stepA P qS qRO _ (simBudget_engine2 P qS qRO)

/-- **The final step for the second model, with the term.** For every adversary within the
budgets, the advantage against the simulator of the paper is at most the final terms of the
programs built from the forger of step A, plus `qROs / 2^512`. -/
theorem engine2_finalStep (qS qRO qROs : ℕ)
    (hb : SimBudget (engineModel2 P) engineCost qS qRO qROs)
    (R₀ : Reductions (engineModel2 P)) (A : IdealAdversary (engineModel2 P))
    (hA : A.Bounded qS qRO) :
    simAdvantage (engineModel2 P) (paperSim (engineHash2 P) (engineRej2 P) engineCoin) A ≤
      (finalReductions (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
        (stepAForger (engineHash2 P) (engineRej2 P) engineCoin)
        (KeyResampler.fibre (engineModel2 P)) R₀).finalTerms A + (qROs : ℝ≥0∞) / 2 ^ 512 :=
  finalStep_apart_all (engineRej2 P) engineCoin (verifyShape_engine2 P) (chalMuTied_engine2 P)
    (cmtMuApart_engine2 P) (entropyLaw_engine2 P) (engine2_slots_pos P)
    (hashCostBound_engine2 P) hb R₀ (keygenLaw_engine2 P) A hA

end Group101Proof.Engine
