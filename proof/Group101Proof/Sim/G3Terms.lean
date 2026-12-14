import Group101Proof.Sim.G3Agree

/-!
# The terms of the hops G2 and G3 against the terms of the statement

`Sim/Plan.md`, section 5, games G2 and G3. The hops G2 and G3 are proven with terms of their
own. This file compares them with the terms of `signHashLoss` at `Q = slotSessions S qS`, the
number of slot sessions, and `qROs`, the number of the budget:

* `g2_term_le_first`, `g2_term_le_signHashLoss`: the term `qS · qROs / q^(n·k)` of the hop G2
  (`g1Run_le_g2`) is at most the first term of `signHashLoss`, in a scheme with a slot;
* `budget_four_le`: under `HashCostBound` and `SimBudget`, `qROs` is at least `4 · qS`;
* `g3_count_le`, `g3_term_le_fourth`, `g3_term_le_signHashLoss`: the term
  `(qROs + 2·qS)² / 2^256` of the hop G3 is at most the fourth term of `signHashLoss`,
  `(3·Q·qROs + (qROs + Q)²) / 2^256`, under `HashCostBound` and `SimBudget`, in a scheme with
  a slot.

Nothing here speaks of a game.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The term of the hop G2 is within the first term of `signHashLoss`**, in a scheme with a
slot: `qS · qROs / q^(n·k) ≤ Q · qROs / q^(n·k)` at `Q = slotSessions S qS`. -/
theorem g2_term_le_first (hK : 0 < S.slots) (qS qROs : ℕ) :
    (qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) ≤
      ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs / (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  have h : (qS : ℝ≥0∞) ≤ ((slotSessions S qS : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.2 (Nat.le_mul_of_pos_left _ hK)
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (mul_le_mul' h le_rfl) _

/-- **The term of the hop G2 is within `signHashLoss`** at the number of slot sessions and
the number of the budget, in a scheme with a slot. -/
theorem g2_term_le_signHashLoss (hK : 0 < S.slots) (qS qROs : ℕ) :
    (qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) ≤
      signHashLoss (slotSessions S qS) qROs := by
  refine (g2_term_le_first hK qS qROs).trans ?_
  unfold signHashLoss
  exact le_add_right (le_add_right (le_add_right le_self_add))

/-- **The number of the budget is at least four times the number of attempts**, under
`HashCostBound` and `SimBudget`: the budget counts four commitment hashes an attempt, and the
commitment hash is at least one query. -/
theorem budget_four_le (H : HashShape S) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) : 4 * qS ≤ qROs := by
  have hpos := hashCommit_pos H hc
  unfold SimBudget at hb
  have h1 : qS * 4 ≤ qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The count of the hop G3 against the count of the statement, in natural numbers. -/
theorem g3_count_le (qS Q qROs : ℕ) (h1 : qS ≤ Q) (h2 : 4 * qS ≤ qROs) :
    (qROs + 2 * qS) * (qROs + 2 * qS) ≤ 3 * Q * qROs + (qROs + Q) ^ 2 := by
  nlinarith [Nat.mul_le_mul h1 (le_refl qROs), Nat.mul_le_mul h1 h1, Nat.mul_le_mul h1 h2,
    Nat.zero_le (Q * qROs)]

/-- **The term of the hop G3 is within the fourth term of `signHashLoss`**, under
`HashCostBound` and `SimBudget`, in a scheme with a slot. -/
theorem g3_term_le_fourth (H : HashShape S) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    ((qROs + 2 * qS : ℕ) : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ≤
      (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
        ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have hn := g3_count_le qS (slotSessions S qS) qROs (Nat.le_mul_of_pos_left _ hK)
    (budget_four_le H hc hb)
  have hcast : (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((qROs + 2 * qS : ℕ) : ℝ≥0∞)) ≤
      3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
        ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ≥0∞)).2 hn
    push_cast at h
    push_cast
    exact h
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right hcast _

/-- **The term of the hop G3 is within `signHashLoss`** at the number of slot sessions and
the number of the budget, under `HashCostBound` and `SimBudget`, in a scheme with a slot. -/
theorem g3_term_le_signHashLoss (H : HashShape S) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    ((qROs + 2 * qS : ℕ) : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ≤
      signHashLoss (slotSessions S qS) qROs := by
  refine (g3_term_le_fourth H hK hc hb).trans ?_
  unfold signHashLoss
  exact le_add_right le_add_self

end Group101Proof
