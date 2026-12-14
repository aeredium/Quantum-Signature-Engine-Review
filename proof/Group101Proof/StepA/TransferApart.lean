import Group101Proof.StepA.BadBound

/-!
# Step A with a proven term, where the commitment inputs of the honest party are apart

`StepA/PlanRound2.md`, file 5. The candidate hypothesis `SimTransfersUpTo` of
`StepA/Repair.lean` asks its inequality of the adversaries of every honest party. The bound of
the bad event needs `CmtMuApart` for the honest party of the adversary. So the candidate is
stated here beside it for the adversaries whose honest party meets a predicate, and proven
for the simulator of the paper and the forger of step A in two forms.

* `SimTransfersUpToOn P`: the inequality of the candidate, for the adversaries within the
  budgets whose honest party meets `P`;
* `simTransfersUpToOn_of_upTo`, `simTransfersUpTo_of_on`: the candidate gives the restricted
  one for every predicate, and the restricted one gives the candidate when every party meets
  the predicate;
* `finalStepUniform_upToOn`, `finalStep_upToOn`: the final step from the restricted
  candidate, for an adversary whose honest party meets the predicate, proven as
  `finalStep_upTo` is;
* `stepA_upToOn`: form (ii). `SimTransfersUpToOn (CmtMuApart H)` for `paperSim` and
  `stepAForger`, with the term `qROs / 2^512`;
* `stepA_upTo`: form (i). If the commitment inputs of every party are apart from the
  message-hash inputs, `SimTransfersUpTo` for `paperSim` and `stepAForger` with that term;
* `finalStep_apart`, `finalStep_apart_all`: the final step with that term, in the two forms.

The premises are `VerifyShape`, `ChalMuTied`, `CmtMuApart`, and of the premises of `target`:
`EntropyLaw`, `HashCostBound`, `SimBudget`, a slot, and for the final step `KeygenLaw`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The candidate hypothesis for the adversaries whose honest party meets `P`.** For every
adversary of the ideal game whose honest party meets `P`, that starts at most `qS` signing
attempts and makes at most `qRO` hash queries: a win in the simulated game on a uniform key is
at most as likely as a forgery of `F A` under the game's oracle, plus `delta`. -/
def SimTransfersUpToOn (P : Party → Prop) (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) : Prop :=
  ∀ A : IdealAdversary S, P A.honest → A.Bounded qS qRO →
    Pr{let b ← simSumGame sim A}[b = true] ≤ uniformKeyAdvantage S (F A) + delta

/-- The candidate gives the restricted candidate, for every predicate. -/
theorem simTransfersUpToOn_of_upTo (P : Party → Prop) (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (h : SimTransfersUpTo sim F qS qRO delta) :
    SimTransfersUpToOn P sim F qS qRO delta :=
  fun A _ hA => h A hA

/-- The restricted candidate gives the candidate when every party meets the predicate. -/
theorem simTransfersUpTo_of_on (P : Party → Prop) (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (hP : ∀ h, P h)
    (h : SimTransfersUpToOn P sim F qS qRO delta) : SimTransfersUpTo sim F qS qRO delta :=
  fun A hA => h A (hP A.honest) hA

/-- **The first half of the final step under the restricted candidate**, for an adversary
within the budgets whose honest party meets the predicate. -/
theorem finalStepUniform_upToOn (P : Party → Prop) (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (h : SimTransfersUpToOn P sim F qS qRO delta)
    (A : IdealAdversary S) (hP : P A.honest) (hA : A.Bounded qS qRO) :
    simAdvantage S sim A ≤
      uniformKeyAdvantage S (F A) + pieceMLWEAdvantage S (honestDistinguisher sim A) +
        delta := by
  refine (simAdvantage_le_simSumGame sim A).trans ?_
  rw [add_right_comm]
  exact add_le_add (h A hP hA) le_rfl

/-- **The final step under the restricted candidate and the law of key generation**, for an
adversary within the budgets whose honest party meets the predicate: the advantage against
the simulator is at most the final terms of the programs
`finalReductions sim F (KeyResampler.fibre S) R₀`, plus the term. -/
theorem finalStep_upToOn (P : Party → Prop) (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞)
    (h : SimTransfersUpToOn P sim F qS qRO delta) (hkg : KeygenLaw S)
    (A : IdealAdversary S) (hP : P A.honest) (hA : A.Bounded qS qRO) :
    simAdvantage S sim A ≤
      (finalReductions sim F (KeyResampler.fibre S) R₀).finalTerms A + delta := by
  refine (finalStepUniform_upToOn P sim F qS qRO delta h A hP hA).trans ?_
  refine add_le_add ?_ le_rfl
  refine (add_le_add (uniformKeyAdvantage_le_fibre hkg (F A)) le_rfl).trans ?_
  change _ ≤ keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) (F A)) +
    pieceMLWEAdvantage S (honestDistinguisher sim A) +
      pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) (F A))
  rw [add_right_comm]

variable {H : HashShape S} (F : RejShape S) (coin : ProbComp Bool)

/-- **Step A with a proven term, form (ii): for the adversaries whose honest party has its
commitment inputs apart from the message-hash inputs.** Under `VerifyShape`, `ChalMuTied`,
`EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with a slot: the restricted
candidate holds for the simulator of the paper and the forger `stepAForger`, with the term
`qROs / 2^512`. -/
theorem stepA_upToOn (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    SimTransfersUpToOn (CmtMuApart H) (paperSim H F coin) (stepAForger H F coin) qS qRO
      ((qROs : ℝ≥0∞) / 2 ^ 512) :=
  fun A hAp hA => (stepA_sum F coin V A).trans
    (add_le_add le_rfl (stepBadEnd_le F coin hT hE hK hc hb A hA hAp))

/-- **Step A with a proven term, form (i): where the commitment inputs of every party are
apart from the message-hash inputs.** Under `VerifyShape`, `ChalMuTied`, `EntropyLaw`,
`HashCostBound`, `SimBudget` and `CmtMuApart H h` for every party `h`, in a scheme with a
slot: the candidate hypothesis `SimTransfersUpTo` holds for the simulator of the paper and
the forger `stepAForger`, with the term `qROs / 2^512`. -/
theorem stepA_upTo (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    SimTransfersUpTo (paperSim H F coin) (stepAForger H F coin) qS qRO
      ((qROs : ℝ≥0∞) / 2 ^ 512) :=
  simTransfersUpTo_of_on (CmtMuApart H) _ _ qS qRO _ hAll
    (stepA_upToOn F coin V hT hE hK hc hb)

/-- **The final step with a proven term, form (ii): for a given honest party with the
separation.** Under `VerifyShape`, `ChalMuTied`, `EntropyLaw`, `HashCostBound`, `SimBudget`
and `KeygenLaw`, in a scheme with a slot, for an adversary within the budgets whose honest
party has its commitment inputs apart from the message-hash inputs: the advantage against the
simulator of the paper is at most the final terms of the programs built from `stepAForger`,
plus `qROs / 2^512`. -/
theorem finalStep_apart (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (R₀ : Reductions S)
    (hkg : KeygenLaw S) (A : IdealAdversary S) (hAp : CmtMuApart H A.honest)
    (hA : A.Bounded qS qRO) :
    simAdvantage S (paperSim H F coin) A ≤
      (finalReductions (paperSim H F coin) (stepAForger H F coin) (KeyResampler.fibre S)
        R₀).finalTerms A + (qROs : ℝ≥0∞) / 2 ^ 512 :=
  finalStep_upToOn (CmtMuApart H) (paperSim H F coin) (stepAForger H F coin) R₀ qS qRO _
    (stepA_upToOn F coin V hT hE hK hc hb) hkg A hAp hA

/-- **The final step with a proven term, form (i): where the commitment inputs of every
party are apart from the message-hash inputs**, through `finalStep_upTo`, for every adversary
within the budgets. -/
theorem finalStep_apart_all (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (R₀ : Reductions S) (hkg : KeygenLaw S) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    simAdvantage S (paperSim H F coin) A ≤
      (finalReductions (paperSim H F coin) (stepAForger H F coin) (KeyResampler.fibre S)
        R₀).finalTerms A + (qROs : ℝ≥0∞) / 2 ^ 512 :=
  finalStep_upTo (paperSim H F coin) (stepAForger H F coin) R₀ qS qRO _
    (stepA_upTo F coin V hT hAll hE hK hc hb) hkg A hA

/-- **The premises of form (i) are met together by a scheme**: for the witness scheme
`vsScheme` of `StepA/Shape.lean`, every coin and all budgets, the candidate hypothesis holds
for the simulator of the paper and the forger of step A with the term `qROs / 2^512`, at the
number `qROs` that the budget of the simulation gives. So the theorems of this file are not
empty of cases. -/
theorem vs_stepA_upTo (coin : ProbComp Bool) (qS qRO : ℕ) :
    ∃ qROs : ℕ, SimBudget vsScheme ctrCost qS qRO qROs ∧
      SimTransfersUpTo (paperSim vsShape vsRej coin) (stepAForger vsShape vsRej coin) qS qRO
        ((qROs : ℝ≥0∞) / 2 ^ 512) := by
  obtain ⟨-, hc, -, -, -, hE, -, hK, -, ⟨V⟩, hAll, hT⟩ := vs_premises
  exact ⟨_, simBudget_exact vsScheme ctrCost qS qRO,
    stepA_upTo vsRej coin V hT hAll hE hK hc (simBudget_exact vsScheme ctrCost qS qRO)⟩

end Group101Proof
