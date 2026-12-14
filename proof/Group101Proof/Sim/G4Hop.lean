import Group101Proof.Sim.G4Uniform
import Group101Proof.Sim.G4Clash
import Group101Proof.Sim.G3Hop

/-!
# The hop G4 as one theorem

`Sim/Plan.md`, section 5, game G4, goal (m5) (the paper's Game 3, with its intermediary
games). The comparison of G3 with G4 is stated with the two events with marks as one event,
so that the Module-LWE game of the secret randomness is used once for each attempt and each
slot, and the two worlds of the distinguisher `maskDist4` are put on the two sides:

* `g3_le_g4_add_marked`: the game G3 against the game G4, up to the one event with marks and
  the event of the 32-byte values;
* `g3_g4_two_sided`, `g3_le_g4`: the hop from G3, by its two sides and with the advantage;
* `g4_two_sided`: **the hop G4 from G2**, by its two sides, with the hop G3 at half its
  term inside the fourth term of `signHashLoss`;
* `g2_le_g4`: its corollary with `maskMLWEAdvantage`;
* `g4_uniform_count`, `g4_uniform_term_le_second`, `g4_uniform_world_le_second`: the term of
  the uniform world against the second term of `signHashLoss`;
* `g2_le_g4_terms`: the hop with its terms as terms of `signHashLoss`.

The uniform world stands beside the game before the hop and the world of the masks beside
the game after it, as in `g2_two_sided`. The hypotheses are premises of the lemma of the
simulation: `EntropyLaw`, `HashCostBound`, `SimBudget`, a slot, and the bounds of the
adversary.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The game G3 against the game G4, up to two events of the game G4a with marks.** The
game G3 is won with its flag down at most as often as the game G4 is won with its flag down,
plus the probabilities, in the run `g4mRun`, that a mark of a slot or a mark of an attempt is
set, and that, with the flag down, an answer kept carries a 32-byte value that is seen or
kept twice. It is `g3_le_g4_add_events` with the two events with marks taken as one. No
hypothesis. -/
theorem g3_le_g4_add_marked (A : IdealAdversary S) :
    Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        (Pr{let z ← g4mRun H A}[z.2.2.SeedMarked ∨ z.2.2.CmtMarked] +
          Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1]) := by
  have e : Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] =
      Pr{let z ← g4mRun H A}[z.1 = true ∧ ¬z.2.1.flag = true] := by
    rw [← g4a_good_eq_g3 H A, ← g4m_proj H A, prEvent_map]
  rw [e]
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _
    (fun z => (z.1 = true ∧ ¬Bad4m z.2.1 z.2.2) ∨ ((z.2.2.SeedMarked ∨ z.2.2.CmtMarked) ∨
      (¬z.2.1.flag = true ∧ ValClash z.2.1))) fun z _ hw => ?_) ?_
  · by_cases hs : z.2.2.SeedMarked ∨ z.2.2.CmtMarked
    · exact Or.inr (Or.inl hs)
    · by_cases hv : ValClash z.2.1
      · exact Or.inr (Or.inr ⟨hw.2, hv⟩)
      · refine Or.inl ⟨hw.1, fun hb => ?_⟩
        rcases hb with hf | hv' | hs' | hc'
        · exact hw.2 hf
        · exact hv hv'
        · exact hs (Or.inl hs')
        · exact hs (Or.inr hc')
  · exact le_trans (prEvent_or_le _ _ _)
      (add_le_add (g4m_good_le_g4 H A) (prEvent_or_le _ _ _))

/-- Four terms in another order. -/
theorem add_rearr4 (a m v t x : ℝ≥0∞) : a + (m + v) + t + x = a + m + x + (t + v) := by
  ring

/-- Three terms in another order. -/
theorem add_rearr3 (a m v t : ℝ≥0∞) : a + (m + v) + t = a + m + (t + v) := by
  ring

/-- **The hop from G3 to G4, by its two sides.** Under `EntropyLaw`, `HashCostBound` and
`SimBudget`, in a scheme with a slot, for an adversary bounded as the lemma asks: the
probability that the game G3 is won with its flag down, and `qS · slots` times the uniform
world of the Module-LWE game of the distinguisher `maskDist4`, weigh at most as much as the
probability that the game G4 is won with its flag down, `qS · slots` times the world of the
masks of the same game, `qS · slots` times the bound of the uniform world, and the bound of
the event of the 32-byte values. Nothing is subtracted. -/
theorem g3_g4_two_sided (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) true) {true} +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
            (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
        (qS : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have h1 := g3_le_g4_add_marked H A
  have h2 := g4m_marked_le_maskWorld H hK A hA
  have h3 := g4m_clash_le H hK hc hb A hA
  have h4 := maskMLWE4_false_le H hE hK hc hb A hA
  refine le_trans (add_le_add (h1.trans (add_le_add le_rfl (add_le_add h2 h3)))
    (mul_le_mul' le_rfl h4)) (le_of_eq ?_)
  rw [← add_assoc, add_right_comm]

/-- **The hop from G3 to G4**, with the advantage. Under the same hypotheses: the game G3 is
won with its flag down at most as often as the game G4 is won with its flag down, plus
`qS · slots` times the Module-LWE advantage of the distinguisher `maskDist4` for the secret
randomness, plus `qS · slots` times the bound of the uniform world, plus the bound of the
event of the 32-byte values. -/
theorem g3_le_g4 (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) * maskMLWEAdvantage S (maskDist4 H A qS) +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
            (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
        (qS : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have h1 := g3_le_g4_add_marked H A
  have h2 := g4m_marked_le_maskWorld H hK A hA
  have h3 := g4m_clash_le H hK hc hb A hA
  have h4 := maskMLWE4_false_le H hE hK hc hb A hA
  have h5 := le_add_distinguishAdvantage S (maskMLWEGame S (maskDist4 H A qS))
  unfold maskMLWEAdvantage
  refine h1.trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← add_assoc]
  refine add_le_add (h2.trans ?_) h3
  rw [← mul_add]
  refine mul_le_mul' le_rfl (h5.trans ?_)
  rw [add_comm]
  exact add_le_add le_rfl h4

/-- **The hop G4, by its two sides** (`Sim/Plan.md`, G4, goal (m5); the paper's Game 3 with
its intermediary games). Under `EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme
with a slot, for an adversary that starts at most `qS` attempts and asks the hash functions
at most `qRO` times: the probability that the game G2 is won with its flag down, and
`qS · slots` times the uniform world of the Module-LWE game of the distinguisher
`maskDist4`, weigh at most as much as the probability that the game G4 is won with its flag
down, `qS · slots` times the world of the masks of the same game, `qS · slots` times the
bound of the uniform world, and the fourth term of `signHashLoss` at
`Q = slotSessions S qS` and `qROs`. Nothing is subtracted. The uniform world stands beside
the game before the hop and the world of the masks beside the game after it, as in
`g2_two_sided`. -/
theorem g4_two_sided (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) true) {true} +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
            (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have h0 := g2_le_g3_add_hit H A
  have h1 := g3_le_g4_add_marked H A
  have h2 := g4m_marked_le_maskWorld H hK A hA
  have h3 := g3half_g4_clash_le_fourth H hK hc hb A hA
  have h4 := maskMLWE4_false_le H hE hK hc hb A hA
  refine le_trans (add_le_add (h0.trans (add_le_add h1 le_rfl)) (mul_le_mul' le_rfl h4)) ?_
  rw [add_rearr4]
  exact add_le_add (add_le_add (add_le_add le_rfl h2) le_rfl) h3

/-- **The hop G4** (`Sim/Plan.md`, G4; the paper's Game 3 with its intermediary games).
Under the same hypotheses: the game G2 is won with its flag down at most as often as the
game G4 is won with its flag down, plus `qS · slots` times the Module-LWE advantage of the
distinguisher `maskDist4` for the secret randomness, plus `qS · slots` times the bound of the
uniform world, plus the fourth term of `signHashLoss` at `Q = slotSessions S qS` and
`qROs`. -/
theorem g2_le_g4 (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) * maskMLWEAdvantage S (maskDist4 H A qS) +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
            (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have h0 := g2_le_g3_add_hit H A
  have h1 := g3_le_g4_add_marked H A
  have h2 := g4m_marked_le_maskWorld H hK A hA
  have h3 := g3half_g4_clash_le_fourth H hK hc hb A hA
  have h4 := maskMLWE4_false_le H hE hK hc hb A hA
  have h5 := le_add_distinguishAdvantage S (maskMLWEGame S (maskDist4 H A qS))
  unfold maskMLWEAdvantage
  have h6 := mul_le_mul' (le_refl ((qS * S.slots : ℕ) : ℝ≥0∞))
    (h5.trans (add_le_add h4 le_rfl))
  rw [mul_add, add_comm] at h6
  refine (h0.trans (add_le_add h1 le_rfl)).trans ?_
  refine le_trans (le_of_eq (add_rearr3 _ _ _ _)) ?_
  refine le_trans (add_le_add (add_le_add le_rfl (h2.trans h6)) h3) (le_of_eq ?_)
  congr 1
  exact (add_assoc _ _ _).symm

/-! ## The term of the uniform world against the second term of the statement -/

/-- The count of the term of the uniform world of the hop G4 against the count of the second
term of the statement, in natural numbers. -/
theorem g4_uniform_count (K qS R : ℕ) (hK : 1 ≤ K) (hR : 4 * qS ≤ R) :
    qS * K * (R + 2 * ((K + 1) * (qS - 1))) ≤ R * (K * qS) ^ 2 := by
  rcases Nat.eq_zero_or_pos qS with h0 | hpos
  · rw [h0, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [Nat.succ_sub_one]
    have h4 : 4 * K ≤ R * K := Nat.mul_le_mul_right K (by omega)
    have h1 : 2 * (K + 1) ≤ R * K := by omega
    have h2 : 2 * (K + 1) * m ≤ R * K * m := Nat.mul_le_mul_right m h1
    have h3 : R ≤ R * K := Nat.le_mul_of_pos_right R hK
    have hN : R + 2 * ((K + 1) * m) ≤ R * (K * (m + 1)) := by
      have e1 : R * (K * (m + 1)) = R * K * m + R * K := by ring
      have e2 : 2 * ((K + 1) * m) = 2 * (K + 1) * m := by ring
      omega
    calc (m + 1) * K * (R + 2 * ((K + 1) * m))
        ≤ (m + 1) * K * (R * (K * (m + 1))) := Nat.mul_le_mul_left _ hN
      _ = R * (K * (m + 1)) ^ 2 := by ring

/-- **The term of the uniform world of the hop G4 is within the second term of
`signHashLoss`**, at `Q = slotSessions S qS` and `qROs`, under `HashCostBound` and
`SimBudget`, in a scheme with a slot. It compares numbers. -/
theorem g4_uniform_term_le_second (H : HashShape S) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    ((qS * S.slots : ℕ) : ℝ≥0∞) *
        (((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs) ≤
      (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  have hn := g4_uniform_count S.slots qS qROs hK (budget_four_le H hc hb)
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  unfold slotSessions
  exact_mod_cast hn

/-- **The uniform world of the distinguisher of the hop G4, taken once for each attempt and
each slot, is within the second term of `signHashLoss`**, at `Q = slotSessions S qS` and
`qROs`, as a bound of a probability. Under `EntropyLaw`, `HashCostBound` and `SimBudget`, in
a scheme with a slot, for an adversary bounded as the lemma asks. -/
theorem g4_uniform_world_le_second (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    ((slotSessions S qS : ℕ) : ℝ≥0∞) *
        (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} ≤
      (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  have e : slotSessions S qS = qS * S.slots := Nat.mul_comm _ _
  refine le_trans ?_ (g4_uniform_term_le_second H hK hc hb)
  rw [e]
  exact mul_le_mul' le_rfl (maskMLWE4_false_le H hE hK hc hb A hA)

/-- **The hop G4 with its terms as terms of the statement** (`Sim/Plan.md`, G4). Under
`EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary
bounded as the lemma asks: the game G2 is won with its flag down at most as often as the
game G4 is won with its flag down, plus `slotSessions S qS` times the Module-LWE advantage of
the distinguisher `maskDist4` for the secret randomness, plus the second and the fourth term
of `signHashLoss` at `Q = slotSessions S qS` and `qROs`. -/
theorem g2_le_g4_terms (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        ((slotSessions S qS : ℕ) : ℝ≥0∞) * maskMLWEAdvantage S (maskDist4 H A qS) +
        (qROs : ℝ≥0∞) * ((slotSessions S qS : ℕ) : ℝ≥0∞) ^ 2 *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
        (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
          ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have e : qS * S.slots = slotSessions S qS := Nat.mul_comm _ _
  have h := g2_le_g4 H hE hK hc hb A hA
  rw [e] at h
  have ht := g4_uniform_term_le_second H hK hc hb
  rw [e] at ht
  exact h.trans (add_le_add (add_le_add le_rfl ht) le_rfl)

end Group101Proof
