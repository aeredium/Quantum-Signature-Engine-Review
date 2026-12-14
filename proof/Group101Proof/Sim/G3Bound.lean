import Group101Proof.Sim.G3Hit

/-!
# The hop G3 as one theorem

`Sim/Plan.md`, section 5, game G3 (the paper's Appendix G, Game 4). From `g2_le_g3_add_hit`
and `g3x_hit_le`:

* `g2_le_g3`: the game G2 is won with its flag down at most as often as the game G3 is won
  with its flag down, plus `(qROs + 2·qS)² / 2^256`;
* `g2_le_g3_fourth`: the same with the fourth term of `signHashLoss` at the number of slot
  sessions and the number of the budget in the place of that term, in a scheme with a slot.

The hypotheses are `HashCostBound` and `SimBudget`, and that the adversary is bounded as the
lemma asks. `EntropyLaw` is not used: the 32 bytes read off a uniform answer are uniform by
the shape of the hash.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The hop G3** (`Sim/Plan.md`, G3; the paper's Game 4). Under `HashCostBound` and
`SimBudget`, for an adversary that starts at most `qS` attempts and asks the hash functions
at most `qRO` times: the game G2 is won with its flag down at most as often as the game G3 is
won with its flag down, plus `(qROs + 2·qS) · (qROs + 2·qS) / 2^256`. The flag of G3 is the
flag of G2, or a fresh 32-byte commitment hash that repeats a value already seen, or hashes
that open at `round3` with vectors other than the ones found at `round2`. -/
theorem g2_le_g3 {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        ((qROs + 2 * qS : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) :=
  (g2_le_g3_add_hit H A).trans (add_le_add le_rfl (g3x_hit_le H hc hb A hA))

/-- **The hop G3 with the term of the statement**: under the same hypotheses and in a scheme
with a slot, the game G2 is won with its flag down at most as often as the game G3 is won
with its flag down, plus the fourth term of `signHashLoss` at `Q = slotSessions S qS` and
`qROs`, which is `(3·Q·qROs + (qROs + Q)²) / 2^256`. -/
theorem g2_le_g3_fourth (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits :=
  (g2_le_g3 H hc hb A hA).trans (add_le_add le_rfl (g3_term_le_fourth H hK hc hb))

end Group101Proof
