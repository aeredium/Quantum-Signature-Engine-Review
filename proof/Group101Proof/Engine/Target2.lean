import Group101Proof.Engine.StepA2
import Group101Proof.Final.TargetStepA

/-!
# The bound of the main theorem for the second model

`Engine/PlanStepA.md`, file 4. `target_stepA` of `Final/TargetStepA.lean` gives the bound of
the target for the simulator of the paper and the forger of step A, with the hypothesis on the
simulator discharged, under three premises on the hash and the verifier and the premises of
the target. For the second model, `engineModel2 P`, whose commitment hash carries the byte
`0xC1`, every one of those premises is proven but one (`engine2_stepA_premises`,
`engine2_premises`). Here they are put into `target_stepA`.

* `engine2_target_summary`: the bound for the second model, with the terms named as the
  statement names them (`ceremonyLoss`, `signHashLoss`, `renyi`);
* `engine2_target`: the same bound with those three terms written out;
* `engine2_target_fibre`: the same for the resampler that every scheme has, the uniform draw
  from the fibre of the public key, so that no resampler is an argument.

What the theorems still assume, and nothing else:

* `negl ≠ ⊤`: the term written as negligible is finite;
* `ShortLaw`, the law of the short challenges, at `9·qS` slot sessions: a premise, never
  proven here;
* a key resampler `K`, in the first two theorems. A resampler exists for every scheme
  (`KeyResampler.fibre`), and the third theorem takes it. That one is defined by classical
  choice and nothing is said of its work, and it stands inside the forger of ML-DSA and inside
  one distinguisher of the bound. The resampler of the model is built as a program in
  `Engine/Resampler.lean` (`engineResampler2`), and `engine2_target_program` of that file is
  `engine2_target` at it, with no resampler as a hypothesis. The program draws one number
  below `4097 · 8192` for every coefficient and not 13 bits, because the coefficients with
  one high part are 4,097, 8,192 or 4,096;
* the adversary of the real game is within `qH`, `nC`, `qS` and `qRO`.

The two budgets of the target are no hypotheses: they are the least values of the second
model, `engineQROm2 P nC qS qRO = 2·(qRO + nC·71 + qS·58)` (`engineQROm2_eq`) for the
adversary of the ideal game, and `engineQROi2 P qS qROm = qROm + qS·58 + 2`
(`engineQROi2_eq`) for the simulation.

None of these theorems is about the signing code itself: they are about the model.
`Engine/PlanStepA.md`, section 6, lists what stands between the second model and the code.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

variable (P : EngineParams)

/-- **The bound of the main theorem for the second model, with the terms named as in the
statement.** For a key resampler `K`, a finite `negl`, numbers `qH`, `nC`, `qS`, `qRO`, under
the law of the short challenges: for every adversary `A` of the real game within those
numbers, with `B` the adversary of the ideal game that the reduction `toIdeal` builds from it,
the advantage is at most the sum of

* `ceremonyLoss` at `qH` and `nC`;
* `nC` times: `signHashLoss` at `9·qS` signing calls and `engineQROi2` hash queries; `9·qS`
  times `(3M − 2)/(M − 1)`, with `M = gridM`, times the sum of the Module-LWE advantage of
  `asmMaskDist` for the secret randomness, the Module-LWE advantage of `respDist8` for the
  response distribution and `2ε/(1 − ε)` with `ε = 2^-80`; and `negl`;
* `nC` times the factor `renyi(9·qS)` times: the advantage of the forger of ML-DSA that
  resamples a pair from the public key and runs `stepAForger`; the Module-LWE advantage for a
  key piece of the distinguisher that runs the simulated game; and the Module-LWE advantage
  for a key piece of the distinguisher that resamples and runs `stepAForger`;
* `nC` times the factor `renyi(9·qS)` times `engineQROi2 / 2^512`.

No premise on the simulator, on the hash, on the verifier, on the response, on key generation
or on the budgets is left: each is proven for the second model. -/
theorem engine2_target_summary (K : KeyResampler (engineModel2 P))
    (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel2 P) qS))
    (A : Adversary (engineModel2 P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel2 P) A ≤ ceremonyLoss (engineModel2 P) qH nC +
      nC * (signHashLoss (slotSessions (engineModel2 P) qS)
            (engineQROi2 P qS (engineQROm2 P nC qS qRO)) +
          ((slotSessions (engineModel2 P) qS : ℕ) : ℝ≥0∞) * ((3 * gridM - 2) / (gridM - 1)) *
            (maskMLWEAdvantage (engineModel2 P)
                (asmMaskDist (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              respMLWEAdvantage (engineModel2 P)
                (respDist8 (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              2 * engineEps / (1 - engineEps)) +
          negl +
        (engineTerms engineEps negl).renyi (slotSessions (engineModel2 P) qS) *
          (keyOnlyAdvantage (engineModel2 P)
              (keyOnlyForger K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))) +
            pieceMLWEAdvantage (engineModel2 P)
              (honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A)) +
            pieceMLWEAdvantage (engineModel2 P)
              (keyDistinguisher K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))))) +
      nC * ((engineTerms engineEps negl).renyi (slotSessions (engineModel2 P) qS) *
        (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) / 2 ^ 512)) := by
  obtain ⟨hseed, hcost, hbud, hrej, hshort', hent, hsane, hslots, hsbud, hkg⟩ :=
    engine2_premises P negl hnegl nC qS qRO hshort
  -- The programs that `target_stepA` asks for and that its bound does not read.
  let R₀ : Reductions (engineModel2 P) :=
    { toIdeal := toIdeal (engineModel2 P) nC qS qRO
      toKeyOnly := fun B =>
        keyOnlyForger K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin B)
      toUniformKey := stepAForger (engineHash2 P) (engineRej2 P) engineCoin
      toMLWEHonest :=
        honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
      toMLWEKey := fun B =>
        keyDistinguisher K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin B)
      toMLWEMask :=
        honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
      toMLWEResp :=
        honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin) }
  exact target_stepA (engineRej2 P) engineCoin (verifyShape_engine2 P) (chalMuTied_engine2 P)
    (cmtMuApart_engine2 P) K R₀ (engineTerms engineEps negl) shortB engineCost
    qH nC qS qRO (engineQROm2 P nC qS qRO) (engineQROi2 P qS (engineQROm2 P nC qS qRO))
    hseed hcost hbud hrej hshort' hent hsane hslots hsbud hkg A hA

/-- **The bound of the main theorem for the second model, with every term written out.** It
is `engine2_target_summary` with `ceremonyLoss`, `signHashLoss` and `renyi` unfolded and the
number of slot sessions written as `9 * qS`. The hypotheses left are: `negl ≠ ⊤`; the law of
the short challenges at `9·qS` slot sessions; a key resampler `K`; and the adversary within
`qH`, `nC`, `qS` and `qRO`. The summands, in order:

* the loss of the ceremony, with `Q = qH + 16·nC` queries of the hash of the ceremony:
  `(Q² + 7·nC·Q + nC²)/2^256 + nC·Q·partialKeyGuess`;
* `nC` times: the five random-oracle terms of signing at `9·qS` calls and
  `qROi = engineQROi2 P qS (engineQROm2 P nC qS qRO)` queries, with `q = 8380417`,
  `n·k = 1536`, `γ2 = 261888`, 384 bits of challenge seed and 256 bits of commitment hash;
  `9·qS` times `(3M − 2)/(M − 1)` times the two Module-LWE advantages and `2ε/(1 − ε)`, with
  `M = gridM` and `ε = engineEps = 2^-80`; and `negl`;
* `nC` times `(1 + 2ε/(1 − ε))^(9·qS)` times the advantage of the forger of ML-DSA and the
  two Module-LWE advantages for a key piece;
* `nC` times `(1 + 2ε/(1 − ε))^(9·qS)` times `qROi / 2^512`.

By `engineQROm2_eq` and `engineQROi2_eq` the number `qROi` is
`2·(qRO + (nC·71 + qS·58)) + qS·58 + 2`. -/
theorem engine2_target (K : KeyResampler (engineModel2 P))
    (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel2 P) qS))
    (A : Adversary (engineModel2 P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel2 P) A ≤
      ((((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) ^ 2 +
            7 * nC * ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) + (nC : ℝ≥0∞) ^ 2) / 2 ^ 256 +
          nC * ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess (engineModel2 P)) +
      nC * ((((9 * qS : ℕ) : ℝ≥0∞) * (engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) /
                (modulusQ : ℝ≥0∞) ^ rkCoeffs +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) *
                ((9 * qS : ℕ) : ℝ≥0∞) ^ 2 *
                (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) * (9 * qS : ℕ) /
                2 ^ chalSeedBits +
              (3 * ((9 * qS : ℕ) : ℝ≥0∞) * (engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) +
                  (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) +
                    (9 * qS : ℕ)) ^ 2) / 2 ^ cmtHashBits +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512) +
          ((9 * qS : ℕ) : ℝ≥0∞) * ((3 * gridM - 2) / (gridM - 1)) *
            (maskMLWEAdvantage (engineModel2 P)
                (asmMaskDist (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              respMLWEAdvantage (engineModel2 P)
                (respDist8 (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              2 * engineEps / (1 - engineEps)) +
          negl +
        (1 + 2 * engineEps / (1 - engineEps)) ^ (9 * qS) *
          (keyOnlyAdvantage (engineModel2 P)
              (keyOnlyForger K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))) +
            pieceMLWEAdvantage (engineModel2 P)
              (honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A)) +
            pieceMLWEAdvantage (engineModel2 P)
              (keyDistinguisher K (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))))) +
      nC * ((1 + 2 * engineEps / (1 - engineEps)) ^ (9 * qS) *
        (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) / 2 ^ 512)) :=
  engine2_target_summary P K negl hnegl qH nC qS qRO hshort A hA

/-- **The bound of the main theorem for the second model, with no resampler as an
argument.** It is `engine2_target_summary` at the resampler that every scheme has, the
uniform draw from the fibre of the public key (`KeyResampler.fibre`). The hypotheses left
are: `negl ≠ ⊤`; the law of the short challenges; and the adversary within its numbers.
Nothing is said of the work of that resampler, which stands inside the forger of ML-DSA and
inside the last distinguisher of the bound: the term `keyOnlyAdvantage` is then the advantage
of a forger whose work is not bounded by anything proven here. -/
theorem engine2_target_fibre (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel2 P) qS))
    (A : Adversary (engineModel2 P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel2 P) A ≤ ceremonyLoss (engineModel2 P) qH nC +
      nC * (signHashLoss (slotSessions (engineModel2 P) qS)
            (engineQROi2 P qS (engineQROm2 P nC qS qRO)) +
          ((slotSessions (engineModel2 P) qS : ℕ) : ℝ≥0∞) * ((3 * gridM - 2) / (gridM - 1)) *
            (maskMLWEAdvantage (engineModel2 P)
                (asmMaskDist (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              respMLWEAdvantage (engineModel2 P)
                (respDist8 (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              2 * engineEps / (1 - engineEps)) +
          negl +
        (engineTerms engineEps negl).renyi (slotSessions (engineModel2 P) qS) *
          (keyOnlyAdvantage (engineModel2 P)
              (keyOnlyForger (KeyResampler.fibre (engineModel2 P))
                (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))) +
            pieceMLWEAdvantage (engineModel2 P)
              (honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A)) +
            pieceMLWEAdvantage (engineModel2 P)
              (keyDistinguisher (KeyResampler.fibre (engineModel2 P))
                (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))))) +
      nC * ((engineTerms engineEps negl).renyi (slotSessions (engineModel2 P) qS) *
        (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) / 2 ^ 512)) :=
  engine2_target_summary P (KeyResampler.fibre (engineModel2 P)) negl hnegl qH nC qS qRO
    hshort A hA

end Group101Proof.Engine
