import Group101Proof.Proof.SeedLaw
import VCVio.OracleComp.EvalDist.Sum

/-!
# The guess of one ceremony among `nC`

`Proof/Plan.md`, hop G8 and section 7.4, part b. The reduction draws a number below `nC`
before anything else, as `toIdeal` does with one query for a uniform element of
`Fin (nC - 1 + 1)`, and hopes that the forgery names the ceremony opened by the start query
of that number. Here is the count behind the factor `nC`, for any game.

`guess_bound`: a game ends with a win and with a number; in every run that is won the number
is below `nC`. Then the probability of a win is at most `nC` times the probability that the
game is won with the number that was drawn beforehand. With `nC = 0` no run is won.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

/-- **The guess.** `mx` is a game, `win` the event that it is won, `idx` a number read from
what it returns, below `nC` in every run that is won. A number is drawn uniformly below `nC`
apart from the game. The probability of a win is at most `nC` times the probability of a win
with the drawn number. -/
theorem guess_bound {α : Type} (mx : ProbComp α) (win : α → Prop) (idx : α → ℕ) (nC : ℕ)
    (h : ∀ a ∈ support mx, win a → idx a < nC) :
    Pr{let a ← mx}[win a] ≤ (nC : ℝ≥0∞) *
      prEvent ((liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1))) >>= fun i =>
        (fun a => win a ∧ idx a = i.val) <$> mx) := by
  rcases Nat.eq_zero_or_pos nC with h0 | hpos
  · subst h0
    refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun a ha hw =>
      absurd (h a ha hw) (Nat.not_lt_zero _)
  · have hcard : nC - 1 + 1 = nC := by omega
    have hmass : ∀ i : Fin (nC - 1 + 1),
        Pr{let y ← (liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1)))}[y = i] =
          (nC : ℝ≥0∞)⁻¹ := by
      intro i
      have key := prEvent_liftM_query_eq_card_div (spec := unifSpec) (nC - 1) (fun y => y = i)
      refine key.trans ?_
      have h1 : (Finset.univ.filter fun y : unifSpec.Range (nC - 1) => y = i).card = 1 := by
        rw [Finset.filter_eq' Finset.univ i]
        simp
      have h2 : Fintype.card (unifSpec.Range (nC - 1)) = nC := by
        change Fintype.card (Fin (nC - 1 + 1)) = nC
        rw [Fintype.card_fin, hcard]
      rw [h1, h2]
      simp
    rw [prEvent_bind_eq_tsum_prEvent]
    simp only [hmass]
    rw [ENNReal.tsum_mul_left, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top nC), one_mul,
      tsum_fintype]
    refine le_trans (prEvent_mono_of_support mx _
      (fun a => ∃ i ∈ (Finset.univ : Finset (Fin (nC - 1 + 1))), win a ∧ idx a = i.val)
      fun a ha hw => ?_) (prEvent_exists_finset_le Finset.univ mx _)
    exact ⟨⟨idx a, by have := h a ha hw; omega⟩, Finset.mem_univ _, hw, rfl⟩

end Group101Proof
