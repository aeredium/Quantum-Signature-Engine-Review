import Group101Proof.Proof.PieceHop
import Group101Proof.Proof.LossSum

/-!
# The chain so far: the guess and the first three hops

`Proof/Plan.md`, section 9. The guess (`realAdvantage_le_guess`) and the first three hops
(`logGame_le_pieceGame`) are put together under the draw of the guessed number:

    realAdvantage S A ≤ nC * Pr[pieceGuess S A nC is won]
        + nC * (Q * partialKeyGuess S + Q / 2^256) + Q * (Q / 2^256) + nC * (4 * (Q / 2^256)),

with `Q = qH + 16 * nC` (`realAdvantage_le_pieceGuess`). `pieceGuess` is the game `G^3` with
the number drawn first. What it leaves of `ceremonyLoss` is `2 * nC * Q / 2^256` for the two
hops that remain, and `nC^2 / 2^256` that this route does not use
(`pieceGuess_loss_le`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **An additive cost under a common first draw.** If every continuation `F i` is at most the
continuation `G i` plus `ε`, so are the two programs that draw `i` first. -/
theorem prEvent_bind_le_add_const {ι : Type} (mi : ProbComp ι) (F G : ι → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ i, prEvent (F i) ≤ prEvent (G i) + ε) :
    prEvent (mi >>= F) ≤ prEvent (mi >>= G) + ε := by
  classical
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  have hsum : (∑' x, Pr{let z ← mi}[z = x]) ≤ 1 := by
    have h1 := prEvent_eq_tsum_ite mi (fun _ => True)
    simp only [ite_true] at h1
    rw [← h1]
    exact prEvent_le_one _
  calc (∑' x, Pr{let z ← mi}[z = x] * prEvent (F x))
      ≤ ∑' x, (Pr{let z ← mi}[z = x] * prEvent (G x) + Pr{let z ← mi}[z = x] * ε) := by
        refine tsum_le_tsum fun x => ?_
        rw [← mul_add]
        gcongr
        exact h x
    _ = (∑' x, Pr{let z ← mi}[z = x] * prEvent (G x)) + (∑' x, Pr{let z ← mi}[z = x]) * ε := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ (∑' x, Pr{let z ← mi}[z = x] * prEvent (G x)) + ε := by
        refine add_le_add le_rfl ?_
        calc (∑' x, Pr{let z ← mi}[z = x]) * ε ≤ 1 * ε := by gcongr
          _ = ε := one_mul ε

/-- A win, read on what the game returns: a forgery, no two commitments that collide, and no
opening asked after its commitment. -/
def resWin (a : LogRes S) : Prop :=
  a.1 = true ∧ ¬ LogCollision S a.2.2.log ∧ ¬ LogOpened S a.2.2.vals a.2.2.log

/-- The number of the start query that opened the ceremony named, read on what the game
returns. -/
def resIdx (a : LogRes S) : ℕ := (a.2.2.sr.idx a.2.1).getD 0

/-- **The game after the third hop, with the number drawn first.** -/
def pieceGuess (A : Adversary S) (nC : ℕ) : ProbComp Prop :=
  (liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1))) >>= fun i =>
    (fun a => resWin S a ∧ resIdx S a = i.val) <$> pieceGame S A i.val

/-- **The first three hops under the draw of the guessed number.** -/
theorem guessGame_le_pieceGuess (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    prEvent (guessGame S A nC) ≤
      prEvent (pieceGuess S A nC) +
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
          ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold guessGame pieceGuess
  refine prEvent_bind_le_add_const _ _ _ _ fun i => ?_
  have key := logGame_le_pieceGame S hlaw A hA i.val
    (fun a => resWin S a ∧ resIdx S a = i.val)
  rw [add_assoc] at key
  exact key

/-- **The chain so far.** For every adversary within its budgets, under the law of the seed of
a piece: the real advantage is at most `nC` times the probability of a win in the game after
the third hop with the number drawn first, plus the costs of the two bad events of the real
game and of the first three hops. -/
theorem realAdvantage_le_pieceGuess (hlaw : SeedPieceLaw S) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤
      (nC : ℝ≥0∞) * prEvent (pieceGuess S A nC) +
        (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
          ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  refine (realAdvantage_le_guess S A hA).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← mul_add]
  gcongr
  exact guessGame_le_pieceGuess S hlaw A hA

/-- **The costs so far, with those of the two hops that remain, are within the loss of the
ceremony.** The costs of the two bad events of the real game, of the first three hops, and
`2 * nC * Q / 2^256` for the hops of the random string and of the matrix seed, sum to at most
`ceremonyLoss S qH nC`. The term `nC^2 / 2^256` of the loss is not used. -/
theorem pieceGuess_loss_le (qH nC : ℕ) :
    (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
          ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        (nC : ℝ≥0∞) * (2 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) ≤
      ceremonyLoss S qH nC := by
  rw [ceremonyLoss_eq_sum]
  generalize ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) = Q
  generalize (2 ^ 256 : ℝ≥0∞)⁻¹ = δ
  generalize partialKeyGuess S = g
  generalize (nC : ℝ≥0∞) = n
  have e : n * (Q * g + Q * δ) + Q * (Q * δ) + n * (4 * (Q * δ)) + n * (2 * (Q * δ)) + n * (n * δ) =
      Q * (Q * δ) + n * (4 * (Q * δ)) + n * (2 * (Q * δ)) + n * (n * δ) + n * (Q * δ) +
        n * (Q * g) := by
    ring
  rw [← e]
  exact le_add_right le_rfl

end Group101Proof
