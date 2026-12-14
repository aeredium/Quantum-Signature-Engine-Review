import Group101Proof.Proof.RhoHop

/-!
# The step of the ceremony, reduced to the last game

`Proof/Plan.md`, section 9. The guess and the five hops are proven
(`realAdvantage_le_rhoGuess`): the real advantage is at most `nC` times the probability of a
win in the game after the five hops with the number drawn first (`rhoGuess`), plus the loss of
the ceremony. This file does not prove that this last game is won no more often than the ideal
game is won by the adversary that `toIdeal` builds (parts e and f of the plan: the
identification of the two games, and the meters of the reduction never being reached);
`Proof/CeremonyProven.lean` does (`rhoGuess_le_rawIdeal`, with `idealAdvantage_toIdeal_eq` of
`Proof/IdealRaw.lean`), and proves the step (`ceremonyStep_proven`).

`realAdvantage_le_toIdeal_of_rhoGuess` and `ceremonyStep_of_rhoGuess` state exactly that: the
inequality of the advantages and the step of the ceremony follow from the one inequality
between the last game and the ideal game, which is their hypothesis. They are reductions, not
the step: this file does not prove the hypothesis.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The inequality of the advantages, from the inequality for the last game.** If the game
after the five hops is won no more often than the ideal game against the built adversary,
then the real advantage is at most `nC` times the ideal one plus the loss of the ceremony. -/
theorem realAdvantage_le_toIdeal_of_rhoGuess (c : HashCost) (qH nC qS qRO : ℕ)
    (hlaw : SeedPieceLaw S) (A : Adversary S) (hA : A.Bounded qH nC qS qRO)
    (hlast : prEvent (rhoGuess S A nC) ≤
      idealAdvantage S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A)) :
    realAdvantage S A ≤
      nC * idealAdvantage S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) +
        ceremonyLoss S qH nC :=
  (realAdvantage_le_rhoGuess S hlaw A hA).trans
    (add_le_add (mul_le_mul' (le_refl (nC : ℝ≥0∞)) hlast) le_rfl)

/-- **The step of the ceremony, from the inequality for the last game.** For the reduction
`toIdeal` with the ceilings of the statement's budget: if, under the bounds on the hash queries
of the scheme's algorithms and the relation of the budgets, the game after the five hops is
won no more often than the ideal game against the built adversary, for every adversary within
its budgets, then the step of the ceremony holds. -/
theorem ceremonyStep_of_rhoGuess (R₀ : Reductions S) (c : HashCost) (qH nC qS qRO qROi : ℕ)
    (hlast : HashCostBound S c → IdealBudget S c nC qS qRO qROi →
      ∀ A : Adversary S, A.Bounded qH nC qS qRO →
        prEvent (rhoGuess S A nC) ≤
          idealAdvantage S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A)) :
    ceremonyStep S { R₀ with toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) }
      c qH nC qS qRO qROi :=
  ceremonyStep_of_advantage S R₀ c qH nC qS qRO qROi fun h1 h2 h3 A hA =>
    realAdvantage_le_toIdeal_of_rhoGuess S c qH nC qS qRO h1 A hA (hlast h2 h3 A hA)

end Group101Proof
