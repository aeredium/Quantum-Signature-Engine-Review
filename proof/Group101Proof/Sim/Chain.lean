import Group101Proof.Sim.RefusedGame

/-!
# From the game G5 to the simulated game

`Sim/Plan.md`, section 5, games G5 to G10. The hops of this folder that are proven as
statements about games are chained here:

* G6 (`g5Run_eq_g6Run`): no loss;
* G7 (`g6_le_g7`): the term `negl`, under the law of the short challenges;
* G8 (`g7_le_g8`): `qS * K` times the Module-LWE advantages of `maskDist8` and `respDist8`
  and the statistical term;
* G9 and G10 (`g9_win_le`): the factor `Terms.renyi`, and the simulated game of the statement
  for the simulator `paperSim`.

`g5_le_sim` is the chain. `three_le_factor` and `hop8_within_budget` say that the additive
terms of G8, with three times the mask term, are within the middle term of `Terms.simLoss`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- **From the game G5 to the simulated game** (`Sim/Plan.md`, G6 to G10; the paper's Games 6
to 11). Under the law of the response, the law of the short challenges at `K * qS` and for
terms in range, for an adversary that starts at most `qS` attempts: the game G5 is won at
most `Terms.renyi T (K * qS)` times as often as the simulated game of the statement for the
simulator `paperSim H F coin`, plus `K * qS` times the sum of the Module-LWE advantage of
`maskDist8`, `M⁻¹` times the Module-LWE advantage of `respDist8` and `ε * M⁻¹`, plus
`negl`. -/
theorem g5_le_sim {T : Terms} {short : S.Chal → S.Piece → Prop} (L : RejLaw F T short coin)
    (A : IdealAdversary S) {qS qRO : ℕ} (hS : ShortLaw H T short (slotSessions S qS))
    (hT : TermsSane T) (hA : A.Bounded qS qRO) :
    Pr{let b ← g5Run H F A}[b = true] ≤
      T.renyi (slotSessions S qS) * simAdvantage S (paperSim H F coin) A +
        ((slotSessions S qS : ℕ) : ℝ≥0∞) *
          (maskMLWEAdvantage S (maskDist8 H F coin short A qS) +
            T.M⁻¹ * respMLWEAdvantage S (respDist8 H F coin short A qS) + T.eps * T.M⁻¹) +
        T.negl := by
  have h67 := g6_le_g7 H F coin A hS hA
  have h78 := g7_le_g8 H F coin L hT A hA
  have h89 := g9_win_le H F coin L hT A hA
  have hQ : slotSessions S qS = qS * S.slots := Nat.mul_comm _ _
  rw [g5Run_eq_g6Run, hQ]
  rw [hQ] at h89
  exact h67.trans (add_le_add (h78.trans (add_le_add h89 le_rfl)) le_rfl)

/-- **The factor of the middle term of `Terms.simLoss` is at least 3**, for terms in range:
`3 ≤ (3 M - 2) / (M - 1)`. It is what lets one factor cover the three hops that use the
Module-LWE game of the secret randomness (`Sim/Plan.md`, G2, G4 and G8). -/
theorem three_le_factor {T : Terms} (hT : TermsSane T) : 3 ≤ (3 * T.M - 2) / (T.M - 1) := by
  have h1 : T.M - 1 ≠ 0 := (tsub_pos_of_lt hT.one_lt_M).ne'
  have h2 : T.M - 1 ≠ ⊤ := ne_top_of_le_ne_top hT.M_top tsub_le_self
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1) (Or.inl h2),
    ENNReal.mul_sub (fun _ _ => by norm_num), mul_one]
  exact tsub_le_tsub_left (by norm_num) _

/-- **The additive terms of the hop G8, with the mask term taken three times, are within the
middle term of `Terms.simLoss`**: for all numbers `m` and `r` in the places of the two
Module-LWE advantages and every number `Q` of slot sessions,
`Q * (3 m + M⁻¹ r + ε M⁻¹) ≤ Q * ((3 M - 2) / (M - 1)) * (m + r + 2 ε / (1 - ε))`. -/
theorem hop8_within_budget {T : Terms} (hT : TermsSane T) (Q m r : ℝ≥0∞) :
    Q * (3 * m + T.M⁻¹ * r + T.eps * T.M⁻¹) ≤
      Q * ((3 * T.M - 2) / (T.M - 1)) * (m + r + 2 * T.eps / (1 - T.eps)) := by
  have h3 := three_le_factor hT
  have hinv : T.M⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hT.one_lt_M.le
  have h13 : (1 : ℝ≥0∞) ≤ (3 * T.M - 2) / (T.M - 1) := le_trans (by norm_num) h3
  have heps : T.eps ≤ 2 * T.eps / (1 - T.eps) := by
    rw [div_eq_mul_inv]
    calc T.eps ≤ 2 * T.eps := le_mul_of_one_le_left' (by norm_num)
      _ ≤ 2 * T.eps * (1 - T.eps)⁻¹ :=
          le_mul_of_one_le_right' (ENNReal.one_le_inv.2 tsub_le_self)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (mul_le_mul' h3 le_rfl) ?_) ?_
  · calc T.M⁻¹ * r ≤ 1 * r := mul_le_mul' hinv le_rfl
      _ ≤ (3 * T.M - 2) / (T.M - 1) * r := mul_le_mul' h13 le_rfl
  · calc T.eps * T.M⁻¹ ≤ T.eps * 1 := mul_le_mul' le_rfl hinv
      _ = T.eps := mul_one _
      _ ≤ 2 * T.eps / (1 - T.eps) := heps
      _ ≤ (3 * T.M - 2) / (T.M - 1) * (2 * T.eps / (1 - T.eps)) := le_mul_of_one_le_left' h13

end Group101Proof
