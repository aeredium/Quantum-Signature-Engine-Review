import Group101Proof.Engine.Rej
import Group101Proof.Sim.AsmChain

/-!
# The premises of the main theorem, for the model of the engine

`Engine/Plan.md`, section 2, file 8. Two theorems gather what the other files prove.

`engine_premises`: for `engineModel P`, every premise of the target except the faithfulness of
the simulator holds, given three things that are not proven here and are named in the
statement of the theorem:

* `AcceptBound shortB eps`, the acceptance bound, a count of grid points that
  `Engine/Counts.lean` proves (`acceptBound_engine`);
* `RadiusCount`, the count of the two balls, which `Engine/Counts.lean` proves too
  (`radiusCount`);
* `ShortLaw`, the bound on the length of a challenge times a key piece, which is a
  premise and is passed through unchanged.

`engine_target`: the bound of the main theorem (`target_paperSim`) for the model, under those
three, under `SimTransfersUpTo` for the simulator of the paper, a family of forgers and a term
`delta`, at the budgets of the adversary of the ideal game, and with a key resampler given.
The bound has the summand `nC` times the factor times `delta`. It is the main theorem applied to the model and adds no argument of
its own.

`engineModel P` is the first model: its commitment input has no byte `0xC1` after `tr`. It is
kept to show why the byte is needed (`cmt_meets_mu`). The second model, with the byte, has the
layout of the signing code, and its theorems are in `Engine/Target2.lean`. Neither theorem of
this file is about the signing code itself. `Engine/Plan.md`, section 6, lists what
stands between the model and the code.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

variable (P : EngineParams)

/-- **Every premise of the target but the faithfulness of the simulator holds for the model**,
given the acceptance bound, the count of the two balls and the law of the short challenges. -/
theorem engine_premises (eps negl : ℝ≥0∞) (heps : eps < 1) (hnegl : negl ≠ ⊤)
    (hacc : AcceptBound shortB eps) (hM : RadiusCount) (nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash P) (engineTerms eps negl) shortB
      (slotSessions (engineModel P) qS)) :
    SeedPieceLaw (engineModel P) ∧ HashCostBound (engineModel P) engineCost ∧
      IdealBudget (engineModel P) engineCost nC qS qRO (engineQROm P nC qS qRO) ∧
      RejLaw (engineRej P) (engineTerms eps negl) shortB engineCoin ∧
      ShortLaw (engineHash P) (engineTerms eps negl) shortB (slotSessions (engineModel P) qS) ∧
      EntropyLaw (engineHash P) ∧ TermsSane (engineTerms eps negl) ∧
      0 < (engineModel P).slots ∧
      SimBudget (engineModel P) engineCost qS (engineQROm P nC qS qRO)
        (engineQROi P qS (engineQROm P nC qS qRO)) ∧
      KeygenLaw (engineModel P) :=
  ⟨seedPieceLaw_engine P, hashCostBound_engine P, idealBudget_engine P nC qS qRO,
    rejLaw_engine P shortB eps negl hacc, hshort, entropyLaw_engine P,
    termsSane_engine eps negl heps hnegl hM, engine_slots_pos P,
    simBudget_engine P qS _, keygenLaw_engine P⟩

/-- **The bound of the main theorem, for the model.** For the simulator of the paper built
on the shapes of the model, under the acceptance bound, the count of the two balls, the law
of the short challenges and the faithfulness of the simulator for the forgers `Ff` up to the
term `delta`, for the adversaries of the ideal game within the budgets `qS` and
`engineQROm P nC qS qRO`. -/
theorem engine_target
    (Ff : IdealAdversary (engineModel P) → B32 → (engineModel P).Rk →
      SchemeComp (engineModel P)
        ((engineModel P).Msg × (engineModel P).Ctx × (engineModel P).Sig))
    (K : KeyResampler (engineModel P)) (R₀ : Reductions (engineModel P))
    (eps negl : ℝ≥0∞) (heps : eps < 1) (hnegl : negl ≠ ⊤)
    (hacc : AcceptBound shortB eps) (hM : RadiusCount) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash P) (engineTerms eps negl) shortB
      (slotSessions (engineModel P) qS))
    (delta : ℝ≥0∞)
    (hsim : Statement.SimTransfersUpTo (paperSim (engineHash P) (engineRej P) engineCoin) Ff
      qS (engineQROm P nC qS qRO) delta)
    (A : Adversary (engineModel P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel P) A ≤ ceremonyLoss (engineModel P) qH nC +
      nC * ((engineTerms eps negl).simLoss
          (asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO)
          (slotSessions (engineModel P) qS) (engineQROi P qS (engineQROm P nC qS qRO))
          ((asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO).toIdeal A) +
        (engineTerms eps negl).renyi (slotSessions (engineModel P) qS) *
          (asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
            nC qS qRO).finalTerms
            ((asmReductions (engineHash P) (engineRej P) engineCoin Ff K R₀ shortB engineCost
              nC qS qRO).toIdeal A)) +
      nC * ((engineTerms eps negl).renyi (slotSessions (engineModel P) qS) * delta) :=
  target_paperSim (H := engineHash P) (F := engineRej P) (coin := engineCoin) Ff K R₀
    (engineTerms eps negl) shortB engineCost qH nC qS qRO (engineQROm P nC qS qRO)
    (engineQROi P qS (engineQROm P nC qS qRO)) delta
    (seedPieceLaw_engine P) (hashCostBound_engine P) (idealBudget_engine P nC qS qRO)
    (rejLaw_engine P shortB eps negl hacc) hshort (entropyLaw_engine P)
    (termsSane_engine eps negl heps hnegl hM) (engine_slots_pos P) (simBudget_engine P qS _)
    hsim (keygenLaw_engine P) A hA

end Group101Proof.Engine
