import Group101Proof.Sim.G2Read

/-!
# The flag of G2b against the world of the masks of the distinguisher

`Sim/Plan.md`, section 5, game G2, step 3 of the route by a bad state, and section 8, goal 5,
(d3) and a part of (d6). The results of `Sim/G2Marks.lean`, `Sim/G2Stop.lean`,
`Sim/G2Dist.lean` and `Sim/G2Read.lean` are put together:

* `maskWorld_sum`: `qS` times the probability that the distinguisher says `true` in the game
  it plays in the world of the masks is the sum, over the attempt numbers below `qS`, of the
  probability that the mark of that number is set in the game G2b with its attempts counted
  and stopped at the `round2` of that attempt;
* `g2b_flag_le_maskWorld`: the flag of G2b is raised with probability at most `qS` times the
  probability that the distinguisher says `true` in the world of the masks of the Module-LWE
  game of the secret randomness;
* `g1Run_le_g2_add_maskWorld`: the game G1' is won at most as often as the game G2 is won
  with its flag down, plus that term.

Nothing here bounds the uniform world of the distinguisher. Until it is bounded, the term of
the world of the masks is not a Module-LWE advantage, and the hop G2 is not complete.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The world of the masks of the distinguisher, summed over the attempts**: `qS` times the
probability that the game it plays there says `true` is the sum, over the attempt numbers
below `qS`, of the probability that the mark of that number is set in the game G2b with its
attempts counted and stopped at the `round2` of that attempt. It uses that there is a
slot. -/
theorem maskWorld_sum (hK : 0 < S.slots) (A : IdealAdversary S) (qS : ℕ) :
    (qS : ℝ≥0∞) *
        Pr{let b ← distWorld H A qS (fun rho => S.commit rho <$> S.sampleMask)}[b = true] =
      ∑ j ∈ Finset.range qS, Pr{let b ← stopX H (fun _ => openCmt H false) j A}[b = true] := by
  have hj : ∀ j : ℕ, Pr{let b ← stopX H (fun _ => openCmt H false) j A}[b = true] =
      prEvent (($ᵗ B32 : ProbComp B32) >>= fun rho => (fun b => b = true) <$>
        stopFrom H (opJ H j (S.commit rho <$> S.sampleMask)) j A rho) := fun j => by
    rw [stopX_eq, map_bind]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ =>
      (stopFrom_opJ_eq H hK j A rho).symm
  rw [Finset.sum_congr rfl fun j _ => hj j]
  cases qS with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
  | succ n =>
    have key := prEvent_unifIdx_bind n (fun j : ℕ => ($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (fun b => b = true) <$>
        stopFrom H (opJ H j (S.commit rho <$> S.sampleMask)) j A rho)
    have e : Pr{let b ← distWorld H A (n + 1) (fun rho => S.commit rho <$> S.sampleMask)}[b = true] =
        prEvent (unifIdx n >>= fun i => ($ᵗ B32 : ProbComp B32) >>= fun rho =>
          (fun b => b = true) <$>
            stopFrom H (opJ H i.val (S.commit rho <$> S.sampleMask)) i.val A rho) := by
      unfold distWorld
      simp only [map_bind]
      exact OracleComp.prEvent_bind_bind_swap _ _ _
    exact (congrArg (fun x => ((n + 1 : ℕ) : ℝ≥0∞) * x) e).trans key

/-- **The flag of G2b against the world of the masks** (`Sim/Plan.md`, G2, (d1), (d2), (d3)
and the sum of (d6)). For an adversary that starts at most `qS` attempts, in a scheme with a
slot: the flag of G2b is raised with probability at most `qS` times the probability that the
distinguisher `maskDist2` says `true` in the world of the masks of the Module-LWE game of the
secret randomness. -/
theorem g2b_flag_le_maskWorld (hK : 0 < S.slots) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g2bRun H A}[z.2.bad = true] ≤
      (qS : ℝ≥0∞) *
        (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) true) {true} := by
  rw [maskMLWE2_true, maskWorld_sum H hK A qS]
  refine (g2b_flag_le_marks H A hA).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  exact gameX_mark_eq_stop H (fun _ => openCmt H false) (opSpec_openCmt H) j A

/-- **The game G1' against the game G2, with the world of the masks of the distinguisher as
the additive term** (`Sim/Plan.md`, G2). For an adversary that starts at most `qS` attempts,
in a scheme with a slot: G1' is won at most as often as G2 is won with its flag down, plus
`qS` times the probability that the distinguisher `maskDist2` says `true` in the world of the
masks. The uniform world of the distinguisher is not bounded here. -/
theorem g1Run_le_g2_add_maskWorld (hK : 0 < S.slots) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g1Run H A}[b = true] ≤
      Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] +
        (qS : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) true) {true} :=
  (g1Run_le_g2_add_flag H A).trans (add_le_add le_rfl (g2b_flag_le_maskWorld H hK A hA))

end Group101Proof
