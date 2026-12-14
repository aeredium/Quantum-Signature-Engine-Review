import Group101Proof.StepA.CounterSim

/-!
# No family of forgers is faithful for the simulator of the paper, in `ctrScheme`

The hypothesis `SimTransfers sim G` of the final step
says that, for every adversary, a win in the simulated game on a uniform key is no more likely
than a forgery of the forger `G` builds. For the simulator `paperSim` of `Sim/Simulator.lean`
and the scheme `ctrScheme` it is false for every `G`:

* every forger wins the uniform-key game with probability one half
  (`ctr_uniformKeyAdvantage`);
* the adversary `ctrAdv` wins the simulated game with probability above one half
  (`ctr_simSumGame_gt`).

`ctrScheme` meets every premise that the target carries beside `SimTransfers`
(`ctr_target_premises`), and no input of its hash serves two roles
(`ctrShape_inputs_apart`). So the premises of the target do not give `SimTransfers` for
`paperSim`, with any forger, bounded or not: something must be assumed of the verifier.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **For `ctrScheme` and the simulator of the paper, `SimTransfers` fails for every family of
forgers.** Nothing is asked of the forgers: they may ask the oracle any number of times and
compute anything. -/
theorem ctr_not_simTransfers
    (G : IdealAdversary ctrScheme → B32 → ctrScheme.Rk →
      SchemeComp ctrScheme (ctrScheme.Msg × ctrScheme.Ctx × ctrScheme.Sig)) :
    ¬ SimTransfers (paperSim ctrShape ctrRej ($ᵗ Bool : ProbComp Bool)) G := fun h =>
  absurd (h ctrAdv) (not_le.mpr (by
    rw [ctr_uniformKeyAdvantage]
    exact ctr_simSumGame_gt))

/-- **The premises of the target do not give a faithful forger for the simulator of the
paper.** There is a scheme, with a shape of the hash in which no input serves two roles, a
shape of the response, terms, a coin and numbers of hash queries, for which every premise that
the target carries beside `SimTransfers` holds, with finite budgets for all values of the other
numbers, and for which `SimTransfers (paperSim H F coin) G` is false for every family of
forgers `G`. -/
theorem target_premises_without_simTransfers :
    ∃ (S : Scheme) (H : HashShape S) (F : RejShape S) (T : Terms)
      (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost),
      SeedPieceLaw S ∧ HashCostBound S c ∧
        (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
          IdealBudget S c nC qS qRO qROm ∧ SimBudget S c qS qROm qROi) ∧
        RejLaw F T short coin ∧ (∀ qS : ℕ, ShortLaw H T short (slotSessions S qS)) ∧
        EntropyLaw H ∧ TermsSane T ∧ 0 < S.slots ∧ KeygenLaw S ∧
        (∀ tr i w tr' msg ctx, H.cmtIn tr i w ≠ H.muIn tr' msg ctx) ∧
        (∀ tr msg ctx mu hi, H.muIn tr msg ctx ≠ H.chalIn mu hi) ∧
        ∀ G : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig),
          ¬ SimTransfers (paperSim H F coin) G :=
  ⟨ctrScheme, ctrShape, ctrRej, coinTerms, fun _ _ => True, _, ctrCost,
    ctr_target_premises.1, ctr_target_premises.2.1, ctr_target_premises.2.2.1,
    ctr_target_premises.2.2.2.1, ctr_target_premises.2.2.2.2.1,
    ctr_target_premises.2.2.2.2.2.1, ctr_target_premises.2.2.2.2.2.2.1,
    ctr_target_premises.2.2.2.2.2.2.2.1, ctr_target_premises.2.2.2.2.2.2.2.2,
    ctrShape_inputs_apart.1, ctrShape_inputs_apart.2, ctr_not_simTransfers⟩

/-- **So no theorem gives `SimTransfers` for `paperSim` from the premises of the target
alone.** The statement "for every scheme, shapes, terms, coin and numbers with those premises
there is a family of forgers with `SimTransfers (paperSim H F coin) G`" is false. -/
theorem not_forall_exists_simTransfers :
    ¬ ∀ (S : Scheme) (H : HashShape S) (F : RejShape S) (T : Terms)
      (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost),
      SeedPieceLaw S → HashCostBound S c →
        (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
          IdealBudget S c nC qS qRO qROm ∧ SimBudget S c qS qROm qROi) →
        RejLaw F T short coin → (∀ qS : ℕ, ShortLaw H T short (slotSessions S qS)) →
        EntropyLaw H → TermsSane T → 0 < S.slots → KeygenLaw S →
        ∃ G : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig),
          SimTransfers (paperSim H F coin) G := fun h =>
  have p := ctr_target_premises
  (h ctrScheme ctrShape ctrRej coinTerms (fun _ _ => True) _ ctrCost p.1 p.2.1 p.2.2.1
    p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
    p.2.2.2.2.2.2.2.2).elim fun G hG => ctr_not_simTransfers G hG

end Group101Proof
