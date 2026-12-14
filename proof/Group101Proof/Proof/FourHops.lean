import Group101Proof.Proof.StringHop

/-!
# The chain so far: the guess and the first four hops

`Proof/Plan.md`, section 9. The guess (`realAdvantage_le_guess`) and the first four hops
(`logGame_le_stringGame`) under the draw of the guessed number:

    realAdvantage S A ≤ nC * Pr[stringGuess S A nC is won]
        + nC * (Q / 2^256 + Q * partialKeyGuess S + Q / 2^256)
        + Q * (Q / 2^256) + nC * (4 * (Q / 2^256)),

with `Q = qH + 16 * nC` (`realAdvantage_le_stringGuess`). `stringGuess` is the game `G^4` with
the number drawn first. These costs and `nC * Q / 2^256` for the one hop that remains are
within `ceremonyLoss` (`stringGuess_loss_le`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The game after the fourth hop, with the number drawn first.** -/
def stringGuess (A : Adversary S) (nC : ℕ) : ProbComp Prop :=
  (liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1))) >>= fun i =>
    (fun a => resWin S a ∧ resIdx S a = i.val) <$> stringGame S A i.val

/-- **The first four hops under the draw of the guessed number.** -/
theorem guessGame_le_stringGuess (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    prEvent (guessGame S A nC) ≤
      prEvent (stringGuess S A nC) +
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
            ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  unfold guessGame stringGuess
  refine prEvent_bind_le_add_const _ _ _ _ fun i => ?_
  have key := logGame_le_stringGame S hlaw A hA i.val
    (fun a => resWin S a ∧ resIdx S a = i.val)
  rw [add_assoc, add_assoc] at key
  exact key

/-- **The chain so far.** For every adversary within its budgets, under the law of the seed of
a piece: the real advantage is at most `nC` times the probability of a win in the game after
the fourth hop with the number drawn first, plus the costs of the two bad events of the real
game and of the first four hops. -/
theorem realAdvantage_le_stringGuess (hlaw : SeedPieceLaw S) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤
      (nC : ℝ≥0∞) * prEvent (stringGuess S A nC) +
        (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
            ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  refine (realAdvantage_le_guess S A hA).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← mul_add]
  gcongr
  exact guessGame_le_stringGuess S hlaw A hA

/-- **The costs so far, with that of the hop that remains, are within the loss of the
ceremony.** The costs of the two bad events of the real game, of the first four hops, and
`nC * Q / 2^256` for the hop of the matrix seed, sum to at most `ceremonyLoss S qH nC`. The
term `nC^2 / 2^256` of the loss is not used. -/
theorem stringGuess_loss_le (qH nC : ℕ) :
    (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
            ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      ceremonyLoss S qH nC := by
  rw [ceremonyLoss_eq_sum]
  generalize ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) = Q
  generalize (2 ^ 256 : ℝ≥0∞)⁻¹ = δ
  generalize partialKeyGuess S = g
  generalize (nC : ℝ≥0∞) = n
  have e : n * (Q * δ + (Q * g + Q * δ)) + Q * (Q * δ) + n * (4 * (Q * δ)) + n * (Q * δ) +
        n * (n * δ) =
      Q * (Q * δ) + n * (4 * (Q * δ)) + n * (2 * (Q * δ)) + n * (n * δ) + n * (Q * δ) +
        n * (Q * g) := by
    ring
  rw [← e]
  exact le_add_right le_rfl

end Group101Proof
