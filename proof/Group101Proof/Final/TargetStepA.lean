import Group101Proof.Sim.AsmChain
import Group101Proof.StepA.TransferApart

/-!
# The target for the simulator of the paper, with the hypothesis on the simulator discharged

`Final/PlanAmend.md`, section 7. The target of the statement carries the hypothesis
`SimTransfersUpTo` on the simulator, with a term `delta` that stands in its bound.
`StepA/TransferApart.lean` proves that hypothesis for the simulator `paperSim H F coin` and
the forger `stepAForger H F coin`, with the term `qROs / 2^512`, under three premises that
the target does not carry: a shape of the verifier (`VerifyShape`), a tie of the challenge
inputs (`ChalMuTied`), and the separation of the commitment inputs of every party from the
message-hash inputs (`CmtMuApart`). Here the two are put together.

* `simTransfersUpTo_statement_eq`: the definition of the hypothesis in `Statement/Target.lean`
  and the definition of the same name in `StepA/Repair.lean` are one proposition;
* `target_stepA_reductions`: the bound of the target for that simulator and that forger, with
  the hypothesis on the simulator discharged, the programs gathered in `asmReductions`;
* `target_stepA`: the same with every term written out, down to the named games and the named
  programs;
* `paperTheorem_stepA`: the bound of the paper's theorem in the statement's terms, in the same
  way;
* `target_stepA_premises_satisfiable`: every premise of the target, with this simulator, this
  forger and this term in the hypothesis on the simulator, holds together with the three
  premises above for one scheme. So the target is not empty of cases for the simulator of the
  simulation lemma.

What these theorems do not cover: a scheme in which a commitment input of some party is a
message-hash input. For such a party `CmtMuApart` fails. The first model of the scheme
(`engineModel`) is such a scheme, for party 0; for it the hypothesis on the simulator stays a
premise (`target_paperSim`). The second model (`engineModel2`), whose commitment input carries
the byte `0xC1`, is covered (`Engine/Target2.lean`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The two definitions of the hypothesis are one.** `Statement.SimTransfersUpTo` of
`Statement/Target.lean`, which the propositions of the statement carry, and the definition of
the same name in `StepA/Repair.lean`, of which the theorems of `StepA/` speak, have the same
body. -/
theorem simTransfersUpTo_statement_eq (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) :
    Group101Proof.SimTransfersUpTo sim F qS qRO delta =
      Statement.SimTransfersUpTo sim F qS qRO delta :=
  rfl

variable {H : HashShape S} (F : RejShape S) (coin : ProbComp Bool)

/-- **The hypothesis that the target carries, for the simulator of the paper and the forger of
step A.** Under `VerifyShape`, `ChalMuTied`, `CmtMuApart H h` for every party `h`,
`EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with a slot: the hypothesis of the
statement holds with the term `qROs / 2^512`. It is `stepA_upTo`, read as the definition of
the statement. -/
theorem simTransfersUpTo_stepA (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    Statement.SimTransfersUpTo (paperSim H F coin) (stepAForger H F coin) qS qRO
      ((qROs : ℝ≥0∞) / 2 ^ 512) :=
  stepA_upTo F coin V hT hAll hE hK hc hb

/-- **The bound of the target for the simulator of the paper and the forger of step A, with
the hypothesis on the simulator discharged**, the programs gathered in `asmReductions`. The
premises are: the shape of the verifier, the tie of the challenge inputs and the separation
of the commitment inputs of every party; the three of the step of the ceremony; the seven of
the simulation lemma; and the law of key generation. The term of the hypothesis is
`qROi / 2^512`, so the bound has the summand `nC` times the factor times that. -/
theorem target_stepA_reductions (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (K : KeyResampler S) (R₀ : Reductions S) (T : Terms)
    (short : S.Chal → S.Piece → Prop) (c : HashCost) (qH nC qS qRO qROm qROi : ℕ)
    (hseed : SeedPieceLaw S) (hcost : HashCostBound S c)
    (hbud : IdealBudget S c nC qS qRO qROm) (hrej : RejLaw F T short coin)
    (hshort : ShortLaw H T short (slotSessions S qS)) (hent : EntropyLaw H)
    (hsane : TermsSane T) (hslots : 0 < S.slots) (hsbud : SimBudget S c qS qROm qROi)
    (hkg : KeygenLaw S) (A : Adversary S) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤ ceremonyLoss S qH nC +
      nC * (T.simLoss
          (asmReductions H F coin (stepAForger H F coin) K R₀ short c nC qS qRO)
          (slotSessions S qS) qROi
          ((asmReductions H F coin (stepAForger H F coin) K R₀ short c nC qS qRO).toIdeal A) +
        T.renyi (slotSessions S qS) *
          (asmReductions H F coin (stepAForger H F coin) K R₀ short c nC qS qRO).finalTerms
            ((asmReductions H F coin (stepAForger H F coin) K R₀ short c nC qS qRO).toIdeal
              A)) +
      nC * (T.renyi (slotSessions S qS) * ((qROi : ℝ≥0∞) / 2 ^ 512)) :=
  target_paperSim (H := H) (F := F) (coin := coin) (stepAForger H F coin) K R₀ T short c
    qH nC qS qRO qROm qROi ((qROi : ℝ≥0∞) / 2 ^ 512)
    hseed hcost hbud hrej hshort hent hsane hslots hsbud
    (simTransfersUpTo_stepA F coin V hT hAll hent hslots hcost hsbud) hkg A hA

/-- **The target for the simulator of the paper and the forger of step A, with every term
written out.** For a scheme `S` with shapes `H` of the hash and `F` of the response, a coin, a
key resampler `K`, terms `T`, a predicate `short`, numbers `c` of hash queries and budgets:

under the shape of the verifier (`VerifyShape H`), the tie of the challenge inputs
(`ChalMuTied H f`) and the separation of the commitment inputs of every party from the
message-hash inputs (`CmtMuApart H h` for every `h`); under the three premises of the step of
the ceremony (`SeedPieceLaw`, `HashCostBound`, `IdealBudget`); under the seven of the
simulation lemma (`RejLaw`, `ShortLaw`, `EntropyLaw`, `TermsSane`, a slot, `HashCostBound`,
`SimBudget`); and under the law of key generation (`KeygenLaw`):

for every adversary `A` of the real game within `qH`, `nC`, `qS` and `qRO`, with `B` the
adversary of the ideal game that the reduction `toIdeal` builds from it, the advantage is at
most the sum of

* `ceremonyLoss S qH nC`;
* `nC` times: `signHashLoss` at `K·qS` signing calls and `qROi` hash queries; `K·qS` times
  `(3M − 2)/(M − 1)` times the sum of the Module-LWE advantage of `asmMaskDist` for the secret
  randomness, the Module-LWE advantage of `respDist8` for the response distribution and
  `2ε/(1 − ε)`; and `negl`;
* `nC` times the factor `renyi(K·qS)` times: the advantage of the forger of ML-DSA that
  resamples a pair from the public key and runs `stepAForger`; the Module-LWE advantage for a
  key piece of the distinguisher that runs the simulated game; and the Module-LWE advantage
  for a key piece of the distinguisher that resamples and runs `stepAForger`;
* `nC` times the factor `renyi(K·qS)` times `qROi / 2^512`.

The hypothesis `SimTransfersUpTo` of the target is no premise here: `stepA_upTo` proves it for
this simulator and this forger with the term `qROi / 2^512`. -/
theorem target_stepA (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (K : KeyResampler S) (R₀ : Reductions S) (T : Terms)
    (short : S.Chal → S.Piece → Prop) (c : HashCost) (qH nC qS qRO qROm qROi : ℕ)
    (hseed : SeedPieceLaw S) (hcost : HashCostBound S c)
    (hbud : IdealBudget S c nC qS qRO qROm) (hrej : RejLaw F T short coin)
    (hshort : ShortLaw H T short (slotSessions S qS)) (hent : EntropyLaw H)
    (hsane : TermsSane T) (hslots : 0 < S.slots) (hsbud : SimBudget S c qS qROm qROi)
    (hkg : KeygenLaw S) (A : Adversary S) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤ ceremonyLoss S qH nC +
      nC * (signHashLoss (slotSessions S qS) qROi +
          ((slotSessions S qS : ℕ) : ℝ≥0∞) * ((3 * T.M - 2) / (T.M - 1)) *
            (maskMLWEAdvantage S (asmMaskDist H F coin short
                (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) qS) +
              respMLWEAdvantage S (respDist8 H F coin short
                (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) qS) +
              2 * T.eps / (1 - T.eps)) +
          T.negl +
        T.renyi (slotSessions S qS) *
          (keyOnlyAdvantage S (keyOnlyForger K (stepAForger H F coin
              (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A))) +
            pieceMLWEAdvantage S (honestDistinguisher (paperSim H F coin)
              (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A)) +
            pieceMLWEAdvantage S (keyDistinguisher K (stepAForger H F coin
              (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A))))) +
      nC * (T.renyi (slotSessions S qS) * ((qROi : ℝ≥0∞) / 2 ^ 512)) :=
  target_stepA_reductions F coin V hT hAll K R₀ T short c qH nC qS qRO qROm qROi
    hseed hcost hbud hrej hshort hent hsane hslots hsbud hkg A hA

/-- **The paper's theorem for three parties of three, in the statement's terms, for the
simulator of the paper and the forger of step A, with the hypothesis on the simulator
discharged.** Under the shape of the verifier, the tie of the challenge inputs, the
separation of the commitment inputs of every party, the seven premises of the simulation
lemma and the law of key generation: for every adversary of the paper's game whose image is
within the budgets `qS` and `qRO`, the advantage is at most `simLoss`, with its random-oracle
terms at `qROs`, plus the factor times the final terms, plus the factor times
`qROs / 2^512`. -/
theorem paperTheorem_stepA (V : VerifyShape H) {f : B64 → H.Mu} (hT : ChalMuTied H f)
    (hAll : ∀ h, CmtMuApart H h) (K : KeyResampler S) (R₀ : Reductions S) (T : Terms)
    (short : S.Chal → S.Piece → Prop) (c : HashCost) (qS qRO qROs : ℕ)
    (hrej : RejLaw F T short coin) (hshort : ShortLaw H T short (slotSessions S qS))
    (hent : EntropyLaw H) (hsane : TermsSane T) (hslots : 0 < S.slots)
    (hcost : HashCostBound S c) (hsbud : SimBudget S c qS qRO qROs) (hkg : KeygenLaw S)
    (A : DealerAdversary S) (hA : A.toIdeal.Bounded qS qRO) :
    dealerAdvantage S A ≤
      T.simLoss
          (finalReductions (paperSim H F coin) (stepAForger H F coin) K
            (simReductions H F coin short qS R₀))
          (slotSessions S qS) qROs A.toIdeal +
        T.renyi (slotSessions S qS) *
          (finalReductions (paperSim H F coin) (stepAForger H F coin) K
            (simReductions H F coin short qS R₀)).finalTerms A.toIdeal +
        T.renyi (slotSessions S qS) * ((qROs : ℝ≥0∞) / 2 ^ 512) :=
  paperTheorem_paperSim (H := H) (F := F) (coin := coin) (stepAForger H F coin) K R₀ T short
    c qS qRO qROs ((qROs : ℝ≥0∞) / 2 ^ 512)
    hrej hshort hent hsane hslots hcost hsbud
    (simTransfersUpTo_stepA F coin V hT hAll hent hslots hcost hsbud) hkg A hA

/-- **Every premise of the target holds together for the simulator of the paper and the
forger of step A, in one scheme.** For the witness scheme `vsScheme` of `StepA/Shape.lean`:
the three premises of the step of the ceremony, the seven of the simulation lemma and the law
of key generation hold; for all numbers of the real adversary there are finite budgets `qROm`
and `qROi` that meet `IdealBudget` and `SimBudget` and for which the hypothesis on the
simulator holds for `paperSim` and `stepAForger` with the term `qROi / 2^512`; and the three
premises of `target_stepA` hold. So the target, and `target_stepA`, are not empty of cases for
the simulator of the simulation lemma. It is a check of consistency: the verifier of the
witness reads one bit of the oracle. -/
theorem target_stepA_premises_satisfiable :
    ∃ (S : Scheme) (H : HashShape S) (F : RejShape S) (T : Terms)
      (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost)
      (f : B64 → H.Mu),
      SeedPieceLaw S ∧ HashCostBound S c ∧
        (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
          IdealBudget S c nC qS qRO qROm ∧ SimBudget S c qS qROm qROi ∧
            Statement.SimTransfersUpTo (paperSim H F coin) (stepAForger H F coin) qS qROm
              ((qROi : ℝ≥0∞) / 2 ^ 512)) ∧
        RejLaw F T short coin ∧ (∀ qS : ℕ, ShortLaw H T short (slotSessions S qS)) ∧
        EntropyLaw H ∧ TermsSane T ∧ 0 < S.slots ∧ KeygenLaw S ∧
        Nonempty (VerifyShape H) ∧ (∀ h, CmtMuApart H h) ∧ ChalMuTied H f := by
  obtain ⟨hseed, hc, -, hrej, hshort, hE, hT, hK, hkg, hV, hAll, hTied⟩ := vs_premises
  refine ⟨vsScheme, vsShape, vsRej, coinTerms, fun _ _ => True, _, ctrCost, _, hseed, hc,
    fun nC qS qRO => ?_, hrej, hshort, hE, hT, hK, hkg, hV, hAll, hTied⟩
  obtain ⟨qROi, hb, hs⟩ := vs_stepA_upTo ($ᵗ Bool : ProbComp Bool) qS
    (2 * (qRO + honestSchemeCost vsScheme ctrCost nC qS))
  exact ⟨_, qROi, idealBudget_double vsScheme ctrCost nC qS qRO, hb, hs⟩

end Group101Proof
