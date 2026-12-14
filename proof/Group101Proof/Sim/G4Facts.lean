import Group101Proof.Sim.G3Bound

/-!
# Two facts looked at before the game G4, and the count they lead to

`Sim/Plan.md`, section 5, game G4 (the paper's Appendix G, Game 3). The route for G4 that the
plan gives rests on two facts. This file proves the first and gives, in natural numbers, the
count that the second leads to. The second fact does not hold at no cost: what it costs is
said below, and `Sim/G4Hop.lean` proves the hop with that cost inside the fourth term of
`signHashLoss` (`g4_two_sided`, through `g3half_g4_clash_le_fourth` of `Sim/G4Clash.lean`).

The first fact holds:

* `seedAns_bijective`, `seedRead_bijective`: by the two laws `seedRead_seedAns` and
  `seedAns_seedRead` of `HashShape`, a seed and an answer at an input of the challenge hash
  are in one-to-one correspondence;
* `seedAns_uniform`: a seed written from a uniform seed is a uniform answer of its input;
* `seedRead_uniform`: the seed read off a uniform answer is a uniform seed;
* `seedRead_joint`: a uniform answer with the seed read off it has the distribution of a
  uniform seed with the answer written from it;
* `seedAns_guess_eq`: an answer written from a uniform seed is a given answer exactly as
  often as a uniform answer is.

`HashShape` needs no further law for it.

The second fact is that the query at the input of the message hash may be made at `round2`
where the game G3 makes it at `round3`. It costs: an input of the message hash may be an
input of the commitment hash, so the answer drawn early carries a 32-byte value, and an
attempt that never reaches its `round3` draws in the later games a value that the game G3
never draws. The final game of the sequence (`g5Run`) loses a run in which such a value
repeats one already seen, and the flag of G3 does not count it. The chance is at most the
number of attempts times the length of the list of the values seen over `2^256`, a term of
the fourth kind of `signHashLoss`, which cannot be put under the second. With the term of the
hop G3 as it is proven, `(qROs + 2·qS)²`, the two together are compared here with the fourth
term of `signHashLoss`, `3·Q·qROs + (qROs + Q)²`, in natural numbers:

* `g4_count_short_one_slot`: with one slot (`Q = qS`) they exceed it by exactly `5·qS²`;
* `g4_count_fits_two_slots`: with two slots or more they are within it;
* `g4_count_fits_half`: with half the term of the hop G3, which is what a count of the pairs
  of values gives, they are within it for every number of slots.

Nothing here speaks of a game.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- A seed written as an answer, and an answer read as a seed, are inverse to each other:
writing is one-to-one and onto. -/
theorem seedAns_bijective (mu : H.Mu) (hi : H.High) : Function.Bijective (H.seedAns mu hi) :=
  ⟨fun a b h => by
      have h' := congrArg (H.seedRead mu hi) h
      rwa [H.seedRead_seedAns, H.seedRead_seedAns] at h',
    fun u => ⟨H.seedRead mu hi u, H.seedAns_seedRead mu hi u⟩⟩

/-- Reading is one-to-one and onto too. -/
theorem seedRead_bijective (mu : H.Mu) (hi : H.High) : Function.Bijective (H.seedRead mu hi) :=
  ⟨fun a b h => by
      have h' := congrArg (H.seedAns mu hi) h
      rwa [H.seedAns_seedRead, H.seedAns_seedRead] at h',
    fun s => ⟨H.seedAns mu hi s, H.seedRead_seedAns mu hi s⟩⟩

/-- **A seed written from a uniform seed is a uniform answer of its input** (`Sim/Plan.md`,
G4, the first of the two facts). -/
theorem seedAns_uniform (mu : H.Mu) (hi : H.High) :
    (H.seedAns mu hi <$> ($ᵗ H.Seed : ProbComp H.Seed)) =ᵈ
      ($ᵗ S.roSpec.Range (H.chalIn mu hi) : ProbComp (S.roSpec.Range (H.chalIn mu hi))) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (seedAns_bijective H mu hi)

/-- **The seed read off a uniform answer is a uniform seed.** -/
theorem seedRead_uniform (mu : H.Mu) (hi : H.High) :
    (H.seedRead mu hi <$> ($ᵗ S.roSpec.Range (H.chalIn mu hi) :
        ProbComp (S.roSpec.Range (H.chalIn mu hi)))) =ᵈ ($ᵗ H.Seed : ProbComp H.Seed) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (seedRead_bijective H mu hi)

/-- **A uniform answer with the seed read off it has the distribution of a uniform seed with
the answer written from it.** It is, for the challenge hash, what `cmtRead_joint` is for the
commitment hash. -/
theorem seedRead_joint (mu : H.Mu) (hi : H.High) :
    (($ᵗ S.roSpec.Range (H.chalIn mu hi) : ProbComp (S.roSpec.Range (H.chalIn mu hi))) >>=
        fun u => (pure (H.seedRead mu hi u, u) :
          ProbComp (H.Seed × S.roSpec.Range (H.chalIn mu hi)))) =ᵈ
      (($ᵗ H.Seed : ProbComp H.Seed) >>= fun s =>
        (pure (s, H.seedAns mu hi s) :
          ProbComp (H.Seed × S.roSpec.Range (H.chalIn mu hi)))) := by
  have h := ((seedAns_uniform H mu hi).bind_left fun u =>
    (pure (H.seedRead mu hi u, u) : ProbComp (H.Seed × S.roSpec.Range (H.chalIn mu hi)))).symm
  have e : (H.seedAns mu hi <$> ($ᵗ H.Seed : ProbComp H.Seed)) >>= (fun u =>
      (pure (H.seedRead mu hi u, u) : ProbComp (H.Seed × S.roSpec.Range (H.chalIn mu hi)))) =
      (($ᵗ H.Seed : ProbComp H.Seed) >>= fun s =>
        (pure (s, H.seedAns mu hi s) :
          ProbComp (H.Seed × S.roSpec.Range (H.chalIn mu hi)))) := by
    rw [bind_map_left]
    refine bind_congr fun s => ?_
    rw [H.seedRead_seedAns]
  rwa [e] at h

/-- **An answer written from a uniform seed is a given answer exactly as often as a uniform
answer is.** -/
theorem seedAns_guess_eq (mu : H.Mu) (hi : H.High) (u : S.roSpec.Range (H.chalIn mu hi)) :
    Pr{let s ← ($ᵗ H.Seed : ProbComp H.Seed)}[H.seedAns mu hi s = u] =
      Pr{let x ← ($ᵗ S.roSpec.Range (H.chalIn mu hi) :
        ProbComp (S.roSpec.Range (H.chalIn mu hi)))}[x = u] := by
  have h := (seedAns_uniform H mu hi).prEvent_eq (fun x => x = u)
  rwa [prEvent_map] at h

/-! ## The count that the second fact leads to -/

/-- **With one slot the two terms exceed the fourth term of `signHashLoss` by `5·qS²`.** The
term of the hop G3 as it is proven, `(qROs + 2·qS)²`, and the term that the early query at
the input of the message hash costs by the count given at the head of this file,
`qS·(qROs + 2·qS)`, are together the fourth term at `Q = qS` and `5·qS²` more. -/
theorem g4_count_short_one_slot (qS qROs : ℕ) :
    (qROs + 2 * qS) * (qROs + 2 * qS) + qS * (qROs + 2 * qS) =
      3 * qS * qROs + (qROs + qS) ^ 2 + 5 * (qS * qS) := by
  ring

/-- **With two slots or more the two terms are within the fourth term of `signHashLoss`**,
for a number of the budget that is at least four times the number of attempts. -/
theorem g4_count_fits_two_slots (qS Q qROs : ℕ) (h1 : 2 * qS ≤ Q) (h2 : 4 * qS ≤ qROs) :
    (qROs + 2 * qS) * (qROs + 2 * qS) + qS * (qROs + 2 * qS) ≤
      3 * Q * qROs + (qROs + Q) ^ 2 := by
  nlinarith [Nat.mul_le_mul h1 (le_refl qROs), Nat.mul_le_mul h1 h1, Nat.mul_le_mul h1 h2,
    Nat.mul_le_mul h2 (le_refl qS), Nat.zero_le (Q * qROs), Nat.zero_le (qS * qS)]

/-- **With half the term of the hop G3 the two terms are within the fourth term of
`signHashLoss` for every number of slots**: twice the term of the early query and the square
`(qROs + 2·qS)²` are at most twice the fourth term, for a number of the budget that is at
least four times the number of attempts. -/
theorem g4_count_fits_half (qS Q qROs : ℕ) (h1 : qS ≤ Q) (h2 : 4 * qS ≤ qROs) :
    (qROs + 2 * qS) * (qROs + 2 * qS) + 2 * (qS * (qROs + 2 * qS)) ≤
      2 * (3 * Q * qROs + (qROs + Q) ^ 2) := by
  nlinarith [Nat.mul_le_mul h1 (le_refl qROs), Nat.mul_le_mul h1 h1, Nat.mul_le_mul h1 h2,
    Nat.mul_le_mul h2 (le_refl qS), Nat.mul_le_mul h2 h2, Nat.zero_le (Q * qROs),
    Nat.zero_le (qS * qS), Nat.zero_le (qROs * qROs)]

end Group101Proof
