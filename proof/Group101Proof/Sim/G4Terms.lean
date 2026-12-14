import Group101Proof.Sim.G4Games

/-!
# The terms that the hop G4 is to cost, against the terms of the statement

`Sim/Plan.md`, section 5, game G4. This file does not prove the hop G4; `Sim/G4Hop.lean` does
(`g4_two_sided`, `g2_le_g4_terms`). This file compares, in numbers,
the terms that the route of the plan gives for it with the terms of `signHashLoss` at
`Q = slotSessions S qS`, the number of slot sessions, and `qROs`, the number of the budget:

* `inv_pow_le_high`: `1 / q^(n·k)` is at most `((2γ2 + 1)/q)^(n·k)`;
* `g4_seed_count`, `g4_seed_terms_le_second`: a term `Q · qROs · ((2γ2 + 1)/q)^(n·k)`, for a
  challenge input that the table holds when its seed is written, and a term
  `qS · (qS - 1) / q^(n·k)`, for the input of the commitments of an attempt that is the input
  of a message hash asked at an earlier `round2`, are together within the second term of
  `signHashLoss`, `qROs · Q² · ((2γ2 + 1)/q)^(n·k)`, under `HashCostBound` and `SimBudget`,
  in a scheme with a slot.

The comparison for the terms in `1 / 2^256` is `g3half_g4_terms_le_fourth` of
`Sim/G3Pairs.lean`. Nothing here speaks of a game, and nothing in this file proves that
the hop G4 costs these terms.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- `1 / q^(n·k)` is at most `((2γ2 + 1)/q)^(n·k)`: the chance of one stated vector is at
most the bound on the chance of one stated high part. -/
theorem inv_pow_le_high :
    ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ ≤
      (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  rw [ENNReal.inv_pow, ← one_div]
  exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.one_le_cast.2 (Nat.le_add_left 1 _)) _) _

/-- The count of the two terms of the hop G4 that use the sizes of the vectors, against the
count of the second term of the statement, in natural numbers. -/
theorem g4_seed_count (qS Q R : ℕ) (h1 : qS ≤ Q) (h2 : 4 * qS ≤ R) :
    Q * R + qS * (qS - 1) ≤ R * Q ^ 2 := by
  rcases Nat.eq_zero_or_pos qS with rfl | hpos
  · rw [Nat.zero_mul, Nat.add_zero, pow_two]
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · exact le_of_eq (by ring)
    · nlinarith [Nat.mul_le_mul_left (R * Q) hQ]
  · obtain ⟨m, rfl⟩ : ∃ m, qS = m + 1 := ⟨qS - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, Q = m + 1 + d := ⟨Q - (m + 1), by omega⟩
    have hR : 1 ≤ R := by omega
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul hR (le_refl ((m + 1) * m)), Nat.zero_le (R * m * d),
      Nat.zero_le (R * d), Nat.zero_le (R * d * d)]

variable {S : Scheme}

/-- **The two terms of the hop G4 that use the sizes of the vectors are within the second
term of `signHashLoss`**, at `Q = slotSessions S qS` and `qROs`, under `HashCostBound` and
`SimBudget`, in a scheme with a slot. It compares numbers. -/
theorem g4_seed_terms_le_second (H : HashShape S) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
        (qS : ℝ≥0∞) * ((qS - 1 : ℕ) : ℝ≥0∞) * ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ ≤
      (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  have hn := g4_seed_count qS (slotSessions S qS) qROs (Nat.le_mul_of_pos_left _ hK)
    (budget_four_le H hc hb)
  generalize qS - 1 = e at hn ⊢
  have hcast : ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs + (qS : ℝ≥0∞) * (e : ℝ≥0∞) ≤
      (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ≥0∞)).2 hn
    push_cast at h
    exact h
  calc ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
        (qS : ℝ≥0∞) * (e : ℝ≥0∞) * ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹
      ≤ ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
        (qS : ℝ≥0∞) * (e : ℝ≥0∞) * (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs :=
        add_le_add le_rfl (mul_le_mul' le_rfl inv_pow_le_high)
    _ = (((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs + (qS : ℝ≥0∞) * (e : ℝ≥0∞)) *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by rw [add_mul]
    _ ≤ (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := mul_le_mul' hcast le_rfl

end Group101Proof
