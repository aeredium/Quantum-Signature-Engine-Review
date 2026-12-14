import Group101Proof.Proof.Budget
import Group101Proof.Proof.Birthday

/-!
# The real game as a run with a table, and its first bad event

The advantage of the statement is taken under the random-oracle runtime of the real world. Here
it is the probability of an event of one run of the game, with private coins and a lazily
sampled table from the empty table (`realAdvantage_eq_run`): the form in which the bounds of
this folder are stated.

With the budget of `Proof/Budget.lean`, the first bad event of `Proof/Plan.md` is bounded for
the real game itself and for every adversary within its budgets
(`realGame_collision_bound`, hop G1): two different inputs of `H` under the labels `COMMIT-R`
and `COMMIT-T` end with the same answer with probability at most `Q * (Q / 2^256)`, where
`Q = qH + 16 * nC`. So the advantage is at most the probability of a forgery in a run without
such a collision, plus that term (`realAdvantage_le_no_collision`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The run of a program of the real world with private coins and a lazily sampled table for
every hash, from the table `c`: the outcome and the final table. -/
def worldRun {α : Type} (oa : OracleComp (World S) α) (c : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (α × (S.roSpec + cerSpec S).QueryCache) :=
  (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) + (S.roSpec + cerSpec S).randomOracle) oa).run c

/-- A run of two programs in sequence is the run of the first followed by the run of the second
from the table the first left. -/
theorem worldRun_bind {α β : Type} (oa : OracleComp (World S) α)
    (f : α → OracleComp (World S) β) (c : (S.roSpec + cerSpec S).QueryCache) :
    worldRun S (oa >>= f) c = worldRun S oa c >>= fun z => worldRun S (f z.1) z.2 :=
  run_bind_eq oa f c

/-- **The advantage as the probability of a run.** The advantage of an adversary against the
scheme with the ceremony is the probability that the run of the real game from the empty table
ends with a forgery. -/
theorem realAdvantage_eq_run (A : Adversary S) :
    realAdvantage S A = Pr{let z ← worldRun S (realGame S A) ∅}[z.1 = true] := by
  have h1 : realAdvantage S A =
      Pr{let b ← (simulateQ (S.roSpec + cerSpec S).romImpl (realGame S A)).run' ∅}[b = true] := by
    unfold realAdvantage
    rw [prEvent_eq_evalDist_singleton]
    rfl
  rw [h1]
  unfold worldRun
  rw [StateT.run'_eq, Functor.map_map]

/-- **No two commitments collide in the real game** (hop G1). For every adversary within its
budgets, the probability that the run of the real game ends with two different inputs of `H`
under the labels `COMMIT-R` and `COMMIT-T` that have the same answer is at most
`Q * (Q / 2^256)`, with `Q = qH + 16 * nC`. -/
theorem realGame_collision_bound (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    Pr{let z ← worldRun S (realGame S A) ∅}[HasValueCollision (commitValue S) z.2] ≤
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) :=
  commitment_collision_bound S (realGame S A) (realGame_hash_budget S A hA)

/-- **The advantage, up to a collision of two commitments.** For every adversary within its
budgets, the advantage is at most the probability of a forgery in a run in which no two
commitments collide, plus `Q * (Q / 2^256)`. This is the first hop of the plan as an
inequality between events of one run. -/
theorem realAdvantage_le_no_collision (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤
      Pr{let z ← worldRun S (realGame S A) ∅}[
          z.1 = true ∧ ¬ HasValueCollision (commitValue S) z.2] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  rw [realAdvantage_eq_run]
  refine (prEvent_le_prEvent_add_prEvent_and_not _
    (fun z : Bool × (S.roSpec + cerSpec S).QueryCache => z.1 = true)
    (fun z => HasValueCollision (commitValue S) z.2)).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (realGame_collision_bound S A hA)

end Group101Proof
