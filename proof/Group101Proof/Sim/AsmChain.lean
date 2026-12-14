import Group101Proof.Sim.AsmDist
import Group101Proof.Final.Dealer

/-!
# The assembly of the simulation lemma

`Sim/PlanAssembly.md`, sections 3 to 5 (`Sim/Plan.md`, section 7, item 9, and section 8,
goal 6). The proven hops are put together, the sum of their terms is set against
`Terms.simLoss`, and the lemma of the statement follows for the simulator `paperSim H F coin`
and two named distinguishers.

* `chain_arith`: the addition of the hops, in the extended non-negative numbers, with
  nothing subtracted;
* `ideal_le_sim_terms`: **the chain as one theorem**, from `idealRun S A` to the simulated
  game of `paperSim H F coin`, with every term explicit, under the premises of
  `lemmaSimulation`;
* `asm_hash_le`, `asm_terms_le_simLoss`: the terms against `signHashLoss` and against
  `Terms.simLoss`;
* `simReductions`: the two programs of the lemma, `asmMaskDist` and `respDist8`, set into a
  family of programs;
* `lemmaSimulation_of_fields`, `lemmaSimulation_paperSim`: **the lemma of the statement**;
* `lemmaSimulation_final`, `paperTheorem_paperSim`, `asmReductions`, `target_paperSim`: what
  the theorems of `Final/` give with it, the step of the ceremony and the final step as they
  stand. The premise `SimTransfersUpTo` of the final step is carried by the propositions, with
  its term `delta` an argument; `Final/TargetStepA.lean` discharges it for this simulator and
  the forger of `StepA/`, under a shape of the verifier and two separations of the inputs of
  the hash.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **The hops added.** Eight inequalities between non-negative numbers, in the forms the
hops have, give the one inequality of the chain. `F2`, `F4`, `F8` and `RT` stand beside the
games before the hops and are cancelled at the end, which needs them finite. Nothing is
subtracted. -/
theorem chain_arith (g1 g2 g4 g5 g7 g8 rs F2 T2 F4 T4 F8 T8 RT RF NA RA u2 u4 w4 w5 ng e : ℝ≥0∞)
    (h2 : g1 + F2 ≤ g2 + T2 + u2) (h4 : g2 + F4 ≤ g4 + T4 + u4 + w4) (h5 : g4 ≤ g5 + w5)
    (h7 : g5 ≤ g7 + ng) (h8 : g7 + F8 + RT ≤ g8 + T8 + RF + e) (h9 : g8 ≤ rs)
    (hT : T2 + T4 + T8 ≤ F2 + F4 + F8 + NA) (hR : RF ≤ RT + RA)
    (hfin : F2 + F4 + F8 + RT ≠ ⊤) :
    g1 ≤ rs + (NA + (RA + e) + (u2 + u4 + w4 + w5) + ng) := by
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc g1 + (F2 + F4 + F8 + RT) = (g1 + F2) + (F4 + F8 + RT) := by ring
    _ ≤ (g2 + T2 + u2) + (F4 + F8 + RT) := add_le_add h2 le_rfl
    _ = (g2 + F4) + (T2 + u2 + F8 + RT) := by ring
    _ ≤ (g4 + T4 + u4 + w4) + (T2 + u2 + F8 + RT) := add_le_add h4 le_rfl
    _ = g4 + (T4 + u4 + w4 + T2 + u2 + F8 + RT) := by ring
    _ ≤ (g5 + w5) + (T4 + u4 + w4 + T2 + u2 + F8 + RT) := add_le_add h5 le_rfl
    _ = g5 + (w5 + T4 + u4 + w4 + T2 + u2 + F8 + RT) := by ring
    _ ≤ (g7 + ng) + (w5 + T4 + u4 + w4 + T2 + u2 + F8 + RT) := add_le_add h7 le_rfl
    _ = (g7 + F8 + RT) + (ng + w5 + T4 + u4 + w4 + T2 + u2) := by ring
    _ ≤ (g8 + T8 + RF + e) + (ng + w5 + T4 + u4 + w4 + T2 + u2) := add_le_add h8 le_rfl
    _ = g8 + (T8 + RF + e + ng + w5 + T4 + u4 + w4 + T2 + u2) := by ring
    _ ≤ rs + (T8 + RF + e + ng + w5 + T4 + u4 + w4 + T2 + u2) := add_le_add h9 le_rfl
    _ = rs + ((T2 + T4 + T8) + RF + (e + ng + w5 + u4 + w4 + u2)) := by ring
    _ ≤ rs + ((F2 + F4 + F8 + NA) + (RT + RA) + (e + ng + w5 + u4 + w4 + u2)) :=
        add_le_add le_rfl (add_le_add (add_le_add hT hR) le_rfl)
    _ = rs + (NA + (RA + e) + (u2 + u4 + w4 + w5) + ng) + (F2 + F4 + F8 + RT) := by ring

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- **The chain as one theorem** (`Sim/PlanAssembly.md`, section 3; the paper's Games 2 to
11). Under the seven premises of `lemmaSimulation`, for an adversary of the ideal game that
starts at most `qS` attempts and asks the hash functions at most `qRO` times: the game
`idealRun S A` is won at most `Terms.renyi T (K * qS)` times as often as the simulated game
of the statement for the simulator `paperSim H F coin`, plus

* `qS + qS * K + qS * K` times the Module-LWE advantage of the one distinguisher
  `asmMaskDist` for the secret randomness (the hops G2, G4 and G8);
* `qS * K` times the sum of `M⁻¹` times the Module-LWE advantage of `respDist8` for the
  response distribution and `ε * M⁻¹` (the hop G8);
* `qS * qROs / q^(n·k)` (the hop G2), `qS * K * (qROs + 2 (K + 1) (qS - 1))` times
  `((2γ2 + 1)/q)^(n·k)` (the hop G4), the fourth term of `signHashLoss` (the hops G3 and
  G4), and `qROs² / 2^512` (the hop G5);
* `negl` (the hop G7). -/
theorem ideal_le_sim_terms {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) {c : HashCost} {qS qRO qROs : ℕ}
    (hS : ShortLaw H T short (slotSessions S qS)) (hE : EntropyLaw H) (hT : TermsSane T)
    (hK : 0 < S.slots) (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let b ← idealRun S A}[b = true] ≤
      T.renyi (slotSessions S qS) * simAdvantage S (paperSim H F coin) A +
        (((qS + qS * S.slots + qS * S.slots : ℕ) : ℝ≥0∞) *
            maskMLWEAdvantage S (asmMaskDist H F coin short A qS) +
          (T.M⁻¹ * ((qS * S.slots : ℕ) : ℝ≥0∞) *
              respMLWEAdvantage S (respDist8 H F coin short A qS) +
            ((qS * S.slots : ℕ) : ℝ≥0∞) * (T.eps * T.M⁻¹)) +
          ((qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) +
            ((qS * S.slots : ℕ) : ℝ≥0∞) *
              (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
                (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
            (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
              ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits +
            (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512) +
          T.negl) := by
  have h2 := g2_two_sided H hE hK hc hb A hA
  have h4 := g4_two_sided H hE hK hc hb A hA
  have h5 := g4_le_g5 F hE hK hc hb A hA
  have h7 := g6_le_g7 H F coin A hS hA
  rw [← g5Run_eq_g6Run] at h7
  have h8 := g7_g8_two_sided H F coin L hT A hA
  rw [← maskMLWE_false, ← maskMLWE_true, ← respMLWE_true, ← respMLWE_false] at h8
  have h9 := g9_win_le H F coin L hT A hA
  have mt := asmMask_world H F coin short A qS true
  have mf := asmMask_world H F coin short A qS false
  have hm := le_add_distinguishAdvantage S (maskMLWEGame S (asmMaskDist H F coin short A qS))
  have hr := le_add_distinguishAdvantage' S (respMLWEGame S (respDist8 H F coin short A qS))
  have hMinv : T.M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans hT.one_lt_M).ne'
  have hqS : (qS : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hQ : ((qS * S.slots : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hf2 : (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) false) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hf4 : (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hf8 : (schemeRuntime S).evalDist
      (maskMLWEGame S (maskDist8 H F coin short A qS) false) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hrt : (schemeRuntime S).evalDist
      (respMLWEGame S (respDist8 H F coin short A qS) true) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  rw [idealRun_eq_g1Run H]
  unfold maskMLWEAdvantage respMLWEAdvantage
  refine chain_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 h4 h5 h7 h8 h9 ?_ ?_ ?_
  · rw [← mt, ← mf, ← mul_add]
    exact mul_le_mul' le_rfl hm
  · rw [← mul_add]
    exact mul_le_mul' le_rfl hr
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hqS hf2, ENNReal.mul_ne_top hQ hf4⟩, ENNReal.mul_ne_top hQ hf8⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hMinv hQ) hrt⟩

/-- **The random-oracle terms of the chain are within `signHashLoss`**, at
`Q = slotSessions S qS` and `qROs`, under `HashCostBound` and `SimBudget`, in a scheme with a
slot. Term by term: the term of G2 within the first, the term of G4 within the second, the
term of G3 and G4 is the fourth, the term of G5 is the fifth; the third is not used. No term
is used twice. -/
theorem asm_hash_le (H : HashShape S) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    (qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
            (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits +
        (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512 ≤
      signHashLoss (slotSessions S qS) qROs := by
  have h1 := g2_term_le_first hK qS qROs
  have h2 := g4_uniform_term_le_second H hK hc hb
  unfold signHashLoss
  exact add_le_add (add_le_add ((add_le_add h1 h2).trans le_self_add) le_rfl) le_rfl

/-- **The terms of the chain are within `Terms.simLoss`** (`Sim/PlanAssembly.md`,
section 4), for terms in range, under `HashCostBound` and `SimBudget`, in a scheme with a
slot, for every family of programs `R` and every adversary, with the two Module-LWE
advantages of `R` in the places of the two advantages of the chain. The middle term pays
`qS + qS * K + qS * K ≤ 3 * K * qS` uses of the game of the secret randomness. -/
theorem asm_terms_le_simLoss (H : HashShape S) {T : Terms} (hT : TermsSane T) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (R : Reductions S) (A : IdealAdversary S) :
    ((qS + qS * S.slots + qS * S.slots : ℕ) : ℝ≥0∞) * maskMLWEAdvantage S (R.toMLWEMask A) +
        (T.M⁻¹ * ((qS * S.slots : ℕ) : ℝ≥0∞) * respMLWEAdvantage S (R.toMLWEResp A) +
          ((qS * S.slots : ℕ) : ℝ≥0∞) * (T.eps * T.M⁻¹)) +
        ((qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) +
          ((qS * S.slots : ℕ) : ℝ≥0∞) *
            (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
              (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
          (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
            ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits +
          (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512) +
        T.negl ≤
      T.simLoss R (slotSessions S qS) qROs A := by
  have hh := asm_hash_le H hK hc hb
  have e : qS * S.slots = slotSessions S qS := Nat.mul_comm _ _
  have hN : ((qS + qS * S.slots + qS * S.slots : ℕ) : ℝ≥0∞) ≤
      3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) := by
    have h := (Nat.cast_le (α := ℝ≥0∞)).2 (asm_uses_le hK qS)
    rw [Nat.cast_mul] at h
    exact h
  have h8 := hop8_within_budget hT ((slotSessions S qS : ℕ) : ℝ≥0∞)
    (maskMLWEAdvantage S (R.toMLWEMask A)) (respMLWEAdvantage S (R.toMLWEResp A))
  unfold Terms.simLoss
  rw [e] at hh hN ⊢
  generalize maskMLWEAdvantage S (R.toMLWEMask A) = m at h8 ⊢
  generalize respMLWEAdvantage S (R.toMLWEResp A) = r at h8 ⊢
  generalize T.M⁻¹ = Mi at h8 ⊢
  generalize ((slotSessions S qS : ℕ) : ℝ≥0∞) = Q at hN h8 hh ⊢
  generalize ((qS + slotSessions S qS + slotSessions S qS : ℕ) : ℝ≥0∞) = N at hN ⊢
  refine add_le_add ?_ le_rfl
  rw [add_comm]
  refine add_le_add hh (le_trans ?_ h8)
  calc N * m + (Mi * Q * r + Q * (T.eps * Mi))
      ≤ 3 * Q * m + (Mi * Q * r + Q * (T.eps * Mi)) :=
        add_le_add (mul_le_mul' hN le_rfl) le_rfl
    _ = Q * (3 * m + Mi * r + T.eps * Mi) := by ring

/-- **The two programs of the simulation lemma, set into a family of programs**: the
distinguisher of the Module-LWE game of the secret randomness is `asmMaskDist` and that of
the game of the response distribution is `respDist8`. The five other programs are those of
`R₀`; the lemma does not read them. -/
noncomputable def simReductions (short : S.Chal → S.Piece → Prop) (qS : ℕ)
    (R₀ : Reductions S) : Reductions S :=
  { R₀ with
    toMLWEMask := fun A => asmMaskDist H F coin short A qS
    toMLWEResp := fun A => respDist8 H F coin short A qS }

/-- **The simulation lemma of the statement, for every family of programs with the two named
distinguishers.** For the simulator `paperSim H F coin`, and every `R` whose distinguisher of
the secret randomness is `asmMaskDist` and whose distinguisher of the response distribution
is `respDist8`: `lemmaSimulation` holds, for every scheme, shapes, terms, predicate, coin,
numbers of hash queries and budgets. Its seven premises are those the proposition carries;
nothing else is assumed. -/
theorem lemmaSimulation_of_fields (R : Reductions S) (T : Terms)
    (short : S.Chal → S.Piece → Prop) (c : HashCost) (qS qRO qROs : ℕ)
    (hmask : R.toMLWEMask = fun A => asmMaskDist H F coin short A qS)
    (hresp : R.toMLWEResp = fun A => respDist8 H F coin short A qS) :
    lemmaSimulation S (paperSim H F coin) R T H F short coin c qS qRO qROs := by
  intro L hS hE hT hK hc hb A hA
  rw [idealAdvantage_eq_idealRun]
  refine (ideal_le_sim_terms H F coin L hS hE hT hK hc hb A hA).trans
    (add_le_add le_rfl ?_)
  have h := asm_terms_le_simLoss H hT hK hc hb R A
  rw [hmask, hresp] at h
  exact h

/-- **The simulation lemma of the statement** (`lemmaSimulation`; the paper's Games 2 to 11), for
the simulator `paperSim H F coin` and the programs `simReductions H F coin short qS R₀`. Spelled
out: under `RejLaw`, `ShortLaw` at `K * qS`, `EntropyLaw`, `TermsSane`, a slot, `HashCostBound` and
`SimBudget`, for every adversary of the ideal game that starts at most `qS` attempts and asks the
hash functions at most `qRO` times, the ideal advantage is at most `Terms.renyi T (K * qS)` times
the advantage against the simulator plus `Terms.simLoss` at `K * qS` and `qROs`. -/
theorem lemmaSimulation_paperSim (R₀ : Reductions S) (T : Terms)
    (short : S.Chal → S.Piece → Prop) (c : HashCost) (qS qRO qROs : ℕ) :
    lemmaSimulation S (paperSim H F coin) (simReductions H F coin short qS R₀) T H F short
      coin c qS qRO qROs :=
  lemmaSimulation_of_fields H F coin _ T short c qS qRO qROs rfl rfl

/-- **The simulation lemma for the programs of the final step.** The programs
`finalReductions` of `Final/FinalStep.lean` keep the two distinguishers of the family they
are built on, so the lemma holds for them too, for every family of forgers `Ff` and every
resampler. -/
theorem lemmaSimulation_final
    (Ff : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (T : Terms) (short : S.Chal → S.Piece → Prop)
    (c : HashCost) (qS qRO qROs : ℕ) :
    lemmaSimulation S (paperSim H F coin)
      (finalReductions (paperSim H F coin) Ff K (simReductions H F coin short qS R₀)) T H F
      short coin c qS qRO qROs :=
  lemmaSimulation_of_fields H F coin _ T short c qS qRO qROs rfl rfl

/-- **The paper's theorem for three parties of three, in the statement's terms, for the
simulator `paperSim H F coin`** (`paperTheorem`), for every family of forgers `Ff` and every
term `delta`. It carries its premises: the seven of the simulation lemma, and the two of the
final step, of which `SimTransfersUpTo` for this simulator, the forgers `Ff`, the budgets `qS`
and `qRO` and the term `delta` is a premise here; `paperTheorem_stepA` of
`Final/TargetStepA.lean` discharges it for the forger of `StepA/`. -/
theorem paperTheorem_paperSim
    (Ff : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (T : Terms) (short : S.Chal → S.Piece → Prop)
    (c : HashCost) (qS qRO qROs : ℕ) (delta : ℝ≥0∞) :
    paperTheorem S (paperSim H F coin)
      (finalReductions (paperSim H F coin) Ff K (simReductions H F coin short qS R₀)) T H F
      short coin c qS qRO qROs delta :=
  paperTheorem_final (paperSim H F coin) Ff K _ T H F short coin c qS qRO qROs delta
    (lemmaSimulation_final H F coin Ff K R₀ T short c qS qRO qROs)

/-- **The programs of the three steps together**: the reduction `toIdeal` of the step of the
ceremony, the two distinguishers of the simulation lemma, and the programs of the final step
for the simulator `paperSim H F coin`, a family of forgers `Ff` and a resampler. -/
noncomputable def asmReductions
    (Ff : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (short : S.Chal → S.Piece → Prop) (c : HashCost)
    (nC qS qRO : ℕ) : Reductions S :=
  { finalReductions (paperSim H F coin) Ff K (simReductions H F coin short qS R₀) with
    toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) }

/-- **The target of the statement from the three steps, for the simulator
`paperSim H F coin`** (`target`, by `target_of_steps`). The step of the ceremony is
`ceremonyStep_proven`, the simulation lemma is `lemmaSimulation_of_fields`, and the final
step is `lemmaFinalStep_final`, each as it stands. The target carries every premise of the
three steps. Ten of them are laws of the scheme, relations of numbers and ranges of terms.
The eleventh, `SimTransfersUpTo (paperSim H F coin) Ff qS qROm delta`, speaks of this
simulator, of the forgers `Ff` and of the term `delta`, which are arguments here: the theorem
says something for a family `Ff` and a term for which it holds. `target_stepA` of
`Final/TargetStepA.lean` gives the family `stepAForger H F coin` and the term
`qROi / 2^512`, and discharges the premise. -/
theorem target_paperSim
    (Ff : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (T : Terms) (short : S.Chal → S.Piece → Prop)
    (c : HashCost) (qH nC qS qRO qROm qROi : ℕ) (delta : ℝ≥0∞) :
    target S (paperSim H F coin) (asmReductions H F coin Ff K R₀ short c nC qS qRO) T H F
      short coin c qH nC qS qRO qROm qROi delta :=
  target_of_steps S (paperSim H F coin) _ T H F short coin c qH nC qS qRO qROm qROi delta
    (ceremonyStep_proven S
      (finalReductions (paperSim H F coin) Ff K (simReductions H F coin short qS R₀))
      c qH nC qS qRO qROm)
    (lemmaSimulation_of_fields H F coin _ T short c qS qROm qROi rfl rfl)
    (lemmaFinalStep_final (paperSim H F coin) Ff K
      { simReductions H F coin short qS R₀ with
        toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) } qS qROm delta)

end Group101Proof
