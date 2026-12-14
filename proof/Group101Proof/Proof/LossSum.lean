import Group101Proof.Statement.Target
import VCVio.EvalDist.ProbabilityBounds

/-!
# The loss of the ceremony as a sum of six bad events

`ceremonyLoss` is the sum of the bounds of six bad events of `Proof/Plan.md`, with `Q` the number
of queries to the hash of the ceremony and `δ = 1 / 2^256`:

* a collision of two commitments (hop G1): `Q * (Q * δ)`;
* in one of `nC` ceremonies, one of four commitments opened to an input that was not queried
  before (hop G2): `nC * (4 * (Q * δ))`;
* in one ceremony, the honest random string guessed, under its commitment or in the input of the
  matrix seed (hop G3): `nC * (2 * (Q * δ))`;
* two ceremonies with the same honest random string (hop G4): `nC * (nC * δ)`;
* in one ceremony, the private value guessed (hop G6): `nC * (Q * δ)`;
* in one ceremony, the honest partial public key guessed (hop G7): `nC * (Q * partialKeyGuess)`.

`ceremonyLoss_eq_sum` is the identity, and `bad_event_union_bound` is the union bound: if each
bad event has its bound in a game, some bad event happens with probability at most
`ceremonyLoss`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The loss of the ceremony is the sum of the six bounds.** -/
theorem ceremonyLoss_eq_sum (qH nC : ℕ) :
    ceremonyLoss S qH nC =
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) * (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        (nC : ℝ≥0∞) * (2 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) +
        (nC : ℝ≥0∞) * ((nC : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S) := by
  unfold ceremonyLoss
  simp only [div_eq_mul_inv]
  ring

/-- **The union bound of the ceremony's bad events.** In any game `mx`, if the six bad events
have the six bounds of the plan, the probability that at least one of them happens is at most
`ceremonyLoss S qH nC`. -/
theorem bad_event_union_bound {α : Type} (mx : ProbComp α) (qH nC : ℕ)
    (collide opened guessR repeatR guessK guessT : α → Prop)
    (h1 : Pr{let x ← mx}[collide x] ≤
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹))
    (h2 : Pr{let x ← mx}[opened x] ≤
      (nC : ℝ≥0∞) * (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)))
    (h3 : Pr{let x ← mx}[guessR x] ≤
      (nC : ℝ≥0∞) * (2 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)))
    (h4 : Pr{let x ← mx}[repeatR x] ≤ (nC : ℝ≥0∞) * ((nC : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹))
    (h5 : Pr{let x ← mx}[guessK x] ≤
      (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹))
    (h6 : Pr{let x ← mx}[guessT x] ≤
      (nC : ℝ≥0∞) * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S)) :
    Pr{let x ← mx}[collide x ∨ opened x ∨ guessR x ∨ repeatR x ∨ guessK x ∨ guessT x] ≤
      ceremonyLoss S qH nC := by
  rw [ceremonyLoss_eq_sum]
  refine (prEvent_or_le mx _ _).trans ?_
  refine (add_le_add h1 ((prEvent_or_le mx _ _).trans (add_le_add h2
    ((prEvent_or_le mx _ _).trans (add_le_add h3 ((prEvent_or_le mx _ _).trans
      (add_le_add h4 ((prEvent_or_le mx _ _).trans (add_le_add h5 h6))))))))).trans ?_
  simp only [add_assoc, le_refl]

end Group101Proof
