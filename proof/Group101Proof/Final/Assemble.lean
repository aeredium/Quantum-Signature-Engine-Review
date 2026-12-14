import Group101Proof.Statement.Target

/-!
# How the propositions of the final step fit together

Nothing here looks inside a game. These are the steps of arithmetic that join the
propositions of the statement (`Final/Plan.md`, FS4):

* `lemmaFinalStep_of_halves`: the two halves of the final step give the final step;
* `idealAdvantage_le_of_lemmas`: the simulation lemma and the final step, each handed its
  hypotheses, bound the ideal advantage by the additive loss plus the factor times the final
  terms, plus the factor times the term of the hypothesis on the simulator;
* `paperTheorem_of_lemmas`: the same for the paper's game, given that the paper's game played by
  an adversary is no easier to win than the ideal game played by its image;
* `target_of_steps`: the step of the ceremony, the simulation lemma and the final step give the
  target.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The two halves give the final step.** If a forgery in the simulated game reduces to the
uniform-key game and one Module-LWE step, up to the term `delta` and for the adversaries
within the budgets, and the uniform-key game reduces to the key-only game and one more Module-LWE
step, the final step holds for the same programs, budgets and term. -/
theorem lemmaFinalStep_of_halves (sim : SignSimulator S) (R : Reductions S) (qS qRO : ℕ)
    (delta : ℝ≥0∞) (h1 : lemmaFinalStepUniform S sim R qS qRO delta)
    (h2 : uniformKeyStep S R) : lemmaFinalStep S sim R qS qRO delta := by
  intro hsim hkg A hA
  refine (h1 hsim A hA).trans (add_le_add ?_ le_rfl)
  refine (add_le_add (h2 hkg A) le_rfl).trans ?_
  unfold Reductions.finalTerms
  rw [add_right_comm]

/-- **The two lemmas bound the ideal advantage.** For an adversary of the ideal game within the
budgets, the simulation lemma and the final step, with the seven hypotheses the simulation
lemma carries and the two the final step carries, give the bound of the paper's theorem: the
additive loss, with its random-oracle terms at `qROs`, plus the factor times the final terms,
plus the factor times the term `delta` of the hypothesis on the simulator. The final step is
taken at the budgets `qS` and `qRO` of the adversary. -/
theorem idealAdvantage_le_of_lemmas (sim : SignSimulator S) (R : Reductions S) (T : Terms)
    (H : HashShape S) (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool)
    (c : HashCost) (qS qRO qROs : ℕ) (delta : ℝ≥0∞)
    (ha : lemmaSimulation S sim R T H F short coin c qS qRO qROs)
    (hb : lemmaFinalStep S sim R qS qRO delta)
    (hrej : RejLaw F T short coin) (hshort : ShortLaw H T short (slotSessions S qS))
    (hent : EntropyLaw H) (hsane : TermsSane T) (hslots : 0 < S.slots)
    (hcost : HashCostBound S c) (hbud : SimBudget S c qS qRO qROs)
    (hsim : SimTransfersUpTo sim R.toUniformKey qS qRO delta) (hkg : KeygenLaw S)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    idealAdvantage S A ≤
      T.simLoss R (slotSessions S qS) qROs A +
        T.renyi (slotSessions S qS) * R.finalTerms A +
        T.renyi (slotSessions S qS) * delta := by
  refine (ha hrej hshort hent hsane hslots hcost hbud A hA).trans ?_
  rw [add_assoc, ← mul_add, add_comm]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (hb hsim hkg A hA))

/-- **The two lemmas give the paper's theorem**, when the paper's game played by an adversary is
at most as easy to win as the ideal game played by its image `A.toIdeal`. The comparison is a
hypothesis here; `Final/Dealer.lean` proves it, as an equality, for every scheme. -/
theorem paperTheorem_of_lemmas (sim : SignSimulator S) (R : Reductions S) (T : Terms)
    (H : HashShape S) (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool)
    (c : HashCost) (qS qRO qROs : ℕ) (delta : ℝ≥0∞)
    (ha : lemmaSimulation S sim R T H F short coin c qS qRO qROs)
    (hb : lemmaFinalStep S sim R qS qRO delta)
    (hd : ∀ A : DealerAdversary S, dealerAdvantage S A ≤ idealAdvantage S A.toIdeal) :
    paperTheorem S sim R T H F short coin c qS qRO qROs delta :=
  fun hrej hshort hent hsane hslots hcost hbud hsim hkg A hA =>
    (hd A).trans (idealAdvantage_le_of_lemmas S sim R T H F short coin c qS qRO qROs delta
      ha hb hrej hshort hent hsane hslots hcost hbud hsim hkg A.toIdeal hA)

/-- **The three steps give the target.** The step of the ceremony at the budget `qROm` of hash
queries of the ideal adversary, the simulation lemma for an adversary with that budget and its
random-oracle terms at `qROi`, and the final step at the budgets `qS` and `qROm` with the
term `delta`, give the target with the same simulator, programs, terms, shapes, bounds,
budgets and term. The target carries the hypotheses of the three steps and hands each step
its own: the three of the step of the ceremony, the seven of the simulation lemma (the bounds
`c` serve both), and the two of the final step. The step of the ceremony gives that the
adversary it builds is within the budgets `qS` and `qROm`, which is what the final step asks
of it. The bound of the target is the bound of the three steps with the exact form of the
hypothesis on the simulator, plus `nC` times the factor times `delta`. -/
theorem target_of_steps (sim : SignSimulator S) (R : Reductions S) (T : Terms)
    (H : HashShape S) (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool)
    (c : HashCost) (qH nC qS qRO qROm qROi : ℕ) (delta : ℝ≥0∞)
    (hc : ceremonyStep S R c qH nC qS qRO qROm)
    (ha : lemmaSimulation S sim R T H F short coin c qS qROm qROi)
    (hb : lemmaFinalStep S sim R qS qROm delta) :
    target S sim R T H F short coin c qH nC qS qRO qROm qROi delta := by
  intro hseed hcost hbud hrej hshort hent hsane hslots hsbud hsim hkg A hA
  obtain ⟨hB, hle⟩ := hc hseed hcost hbud A hA
  refine hle.trans ?_
  rw [add_assoc, ← mul_add, add_comm]
  exact add_le_add le_rfl
    (mul_le_mul' le_rfl (idealAdvantage_le_of_lemmas S sim R T H F short coin c qS qROm qROi
      delta ha hb hrej hshort hent hsane hslots hcost hsbud hsim hkg _ hB))

end Group101Proof
