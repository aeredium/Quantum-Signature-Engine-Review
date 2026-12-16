import Group101Proof.Engine.Counts
import Group101Proof.Engine.Premises

/-!
# The premises of the main theorem for the model, with the two counts proven

`Engine/PlanRound2.md`, section 6, file 4. `Premises.lean` gathered the premises under two
propositions taken there as hypotheses: `AcceptBound shortB eps` and `RadiusCount`.
`Counts.lean` proves both, the first with `eps = 2^-80` (`engineEps`). The theorems here are
those of `Premises.lean` with the two hypotheses gone and `eps` fixed.

What remains named in the statements: `ShortLaw`, the bound on the length of a challenge times
a key piece, a premise; in `engine_target'` also `SimTransfersUpTo`, with its
term `delta` in the bound, and a key resampler. Both are for the first model, whose
commitment input has no byte `0xC1` after `tr`; the theorems for the second model, which has
the layout of the signing code, are in `Engine/Target2.lean`. Neither theorem is about the
signing code itself:
`Engine/Plan.md`, section 6, lists what stands between the model and the code.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-- **The `ε` of the model**: `2^-80`. The value of the paper's formula at the radii 510387
and 510577 is near `2^-90.3`; this one is what the integer argument of `Counts.lean` proves. -/
noncomputable def engineEps : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 80)⁻¹

variable (P : EngineParams)

/-- **The terms of the model are in range**, for a finite `negl`. -/
theorem termsSane_engine' (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) :
    TermsSane (engineTerms engineEps negl) :=
  termsSane_engine engineEps negl engineEps_lt_one hnegl radiusCount

/-- **The law of the response holds for the model with its ideal sampler.** -/
theorem rejLaw_engine' (negl : ℝ≥0∞) :
    RejLaw (engineRej P) (engineTerms engineEps negl) shortB engineCoin :=
  rejLaw_engine P shortB engineEps negl acceptBound_engine

/-- **Every premise of the target but the faithfulness of the simulator holds for the model**,
given the law of the short challenges. -/
theorem engine_premises' (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel P) qS)) :
    SeedPieceLaw (engineModel P) ∧ HashCostBound (engineModel P) engineCost ∧
      IdealBudget (engineModel P) engineCost nC qS qRO (engineQROm P nC qS qRO) ∧
      RejLaw (engineRej P) (engineTerms engineEps negl) shortB engineCoin ∧
      ShortLaw (engineHash P) (engineTerms engineEps negl) shortB
        (slotSessions (engineModel P) qS) ∧
      EntropyLaw (engineHash P) ∧ TermsSane (engineTerms engineEps negl) ∧
      0 < (engineModel P).slots ∧
      SimBudget (engineModel P) engineCost qS (engineQROm P nC qS qRO)
        (engineQROi P qS (engineQROm P nC qS qRO)) ∧
      KeygenLaw (engineModel P) :=
  engine_premises P engineEps negl engineEps_lt_one hnegl acceptBound_engine radiusCount
    nC qS qRO hshort

/-- **The bound of the main theorem, for the model**, under the law of the short challenges
and the faithfulness of the simulator for the forgers `Ff` up to the term `delta`, for the
adversaries of the ideal game within the budgets `qS` and `engineQROm P nC qS qRO`. -/
theorem engine_target'
    (Ff : IdealAdversary (engineModel P) → B32 → (engineModel P).Rk →
      SchemeComp (engineModel P)
        ((engineModel P).Msg × (engineModel P).Ctx × (engineModel P).Sig))
    (K : KeyResampler (engineModel P)) (R₀ : Reductions (engineModel P))
    (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel P) qS))
    (delta : ℝ≥0∞)
    (hsim : Statement.SimTransfersUpTo (paperSim (engineHash P) (engineRej P) engineCoin) Ff
      qS (engineQROm P nC qS qRO) delta)
    (A : Adversary (engineModel P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel P) A ≤ ceremonyLoss (engineModel P) qH nC +
      nC * ((engineTerms engineEps negl).simLoss
          (asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO)
          (slotSessions (engineModel P) qS) (engineQROi P qS (engineQROm P nC qS qRO))
          ((asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO).toIdeal A) +
        (engineTerms engineEps negl).renyi (slotSessions (engineModel P) qS) *
          (asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO).finalTerms
            ((asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
              nC qS qRO).toIdeal A)) +
      nC * ((engineTerms engineEps negl).renyi (slotSessions (engineModel P) qS) * delta) :=
  engine_target P Ff K R₀ engineEps negl engineEps_lt_one hnegl acceptBound_engine radiusCount
    qH nC qS qRO hshort delta hsim A hA

end Group101Proof.Engine
