import Group101Proof.Sim.G3Inv

/-!
# The game G2 against the game G3, up to a repeated value

`Sim/Plan.md`, section 5, game G3 (the paper's Game 4). The comparison of the game G2 with
the game G3, from three facts proven before: the game `g3xRun`, seen without what it notes,
is the game G2 (`g3x_proj`); the flag `late` is raised only in a run in which the flag of G2
or the flag `hit` is raised (`g3x_late`); and `g3xRun` and `g3Run` agree until the flag of G3
(`g3x_g3_agree`).

* `g2_le_g3_add_hit`: the game G2 is won with its flag down at most as often as the game G3
  is won with its flag down, plus the probability that a fresh 32-byte value repeats one
  already seen in the game that still answers.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The game G2 against the game G3, up to a repeated value** (`Sim/Plan.md`, G3). The
game G2 is won with its flag down at most as often as the game G3 is won with its flag down,
plus the probability that the flag `hit` is raised in the game G3 that still answers. The
flag of G3 is the flag of G2, or `hit`, or `late`. No hypothesis. -/
theorem g2_le_g3_add_hit (A : IdealAdversary S) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        Pr{let z ← g3xRun H A}[z.2.hit = true] := by
  have e : Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] =
      Pr{let z ← g3xRun H A}[z.1 = true ∧ ¬z.2.g.bad = true] := by
    rw [← g3x_proj H A, prEvent_map]
  rw [e, ← g3x_good_eq_g3 H A]
  refine le_trans (prEvent_mono_of_support (g3xRun H A) _
    (fun z => (z.1 = true ∧ ¬z.2.flag = true) ∨ z.2.hit = true) fun z hz hw => ?_)
    (prEvent_or_le _ _ _)
  rcases hh : z.2.hit with _ | _
  · refine Or.inl ⟨hw.1, fun hf => ?_⟩
    have hb : z.2.g.bad = false := Bool.eq_false_iff.mpr hw.2
    rcases hl : z.2.late with _ | _
    · unfold G3St.flag at hf
      rw [hb, hh, hl] at hf
      cases hf
    · rcases g3x_late H A z hz hl with h1 | h1
      · rw [hb] at h1
        cases h1
      · rw [hh] at h1
        cases h1
  · exact Or.inr rfl

end Group101Proof
