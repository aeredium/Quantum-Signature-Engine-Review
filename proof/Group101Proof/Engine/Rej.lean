import Group101Proof.Engine.Entropy

/-!
# The shape and the law of the response, for the model with its ideal sampler

`Engine/Plan.md`, section 2, file 7.

**The shape, proven.** `engineRej P : RejShape (engineModel P)`: the response is the tested
full response by definition, and the commitment of the full response is the commitment of the
mask plus the challenge times the partial public key (`commit_zOf`). The second fact is exact
arithmetic: rounding a grid point commutes with adding an integer (`rndV_add_embV`), and the
matrix is linear over a commutative ring. The model has no floating point
(`Engine/Grid.lean`), and the fact is not claimed of floating-point addition.

**The law, as far as it is a count.** The ideal sampler draws uniformly among the grid
points of the ball of radius `r' = 510577`, the target among those of the ball of radius
`r = 510387`. With `gridM` the quotient of the two numbers of grid points:

* `coin_true_engine`: the coin that draws a mask and says whether it lies in the small ball
  says `true` with probability exactly `gridM⁻¹`;
* `ratio_engine`: for every challenge and piece, short or not, and every event, an accepted
  full response is at most `gridM⁻¹` times as likely as a draw of the target. The shift by
  the challenge times the piece is one-to-one, so the accepted full responses in the event
  are no more than the grid points of the small ball in the event;
* `accept_engine`: the test accepts with probability at least `(1 - ε)·gridM⁻¹` **if**
  `AcceptBound short ε` holds: for a short pair, the grid points of the small ball that the
  shifted large ball does not cover are at most `ε` times the grid points of the small ball.

**What is stated here and proven in `Engine/Counts.lean`.** `AcceptBound` for an `ε` that
says something, and `RadiusCount` (the large ball has at least 3/2 as many grid points as the
small one, which `TermsSane` asks of `gridM`). Both are statements about counts of grid points
in two balls of dimension 2,816. This file states them as propositions and proves neither;
`Engine/Counts.lean` proves both by an argument that stays in the integers
(`acceptBound_engine`, with `ε = 2^-80`, and `radiusCount`), and `Engine/PlanRound2.md` gives
that argument. `acceptBound_one` of this file shows only that `AcceptBound` is not
contradictory: it holds with `ε = 1`, where it says nothing.

The number `M` of the terms is `gridM`, not the number `engineM = (r'/r)^2816` of the
statement. The two are close when the grid is fine; that too is a count of grid points and
is not proven.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-! ## The shape -/

/-- The shift of a full response: the challenge times the piece, as a grid point. -/
noncomputable def shift (c : R) (p : Piece) : Mask := (embV (c • p.1), embV (c • p.2))

theorem zOf_eq (c : R) (p : Piece) : zOf c p = fun m => m + shift c p := rfl

/-- **The commitment is linear**: the commitment of the full response is that of the mask
plus the challenge times the partial public key. -/
theorem commit_zOf (A : Matrix (Fin 6) (Fin 5) R) (c : R) (p : Piece) (m : Mask) :
    commitOf A (zOf c p m) = commitOf A m + c • partialKeyOf A p := by
  unfold commitOf zOf partialKeyOf
  simp only [rndV_add_embV]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

variable (P : EngineParams)

/-- **The shape of the response of the model.** -/
noncomputable def engineRej : RejShape (engineModel P) where
  zOf := zOf
  acc := accOf
  out := outOf
  mulc := fun (c : R) (t : Vec 6) => c • t
  respond_eq := fun _ _ _ => rfl
  commit_zOf := fun rho c p m => commit_zOf (P.expandA rho) c p m

/-! ## The counts -/

/-- **The rejection parameter of the model**: the grid points of the large ball over those
of the small ball. -/
noncomputable def gridM : ℝ≥0∞ := ((ball radius').card : ℝ≥0∞) / ((ball radius).card : ℝ≥0∞)

theorem ball_card_ne_zero (rad : ℕ) : ((ball rad).card : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 (ball_card_pos rad).ne'

theorem gridM_inv :
    gridM⁻¹ = ((ball radius).card : ℝ≥0∞) / ((ball radius').card : ℝ≥0∞) :=
  ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inl (ball_card_ne_zero _))

theorem gridM_ne_top : gridM ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (ball_card_ne_zero _)

/-- The coin of the sampler that does not use the piece: draw a mask, say whether it lies in
the small ball. -/
noncomputable def engineCoin : ProbComp Bool := accOf <$> sampleBall radius'

theorem accOf_eq_true {z : Mask} : accOf z = true ↔ inBall radius z := by
  simp [accOf]

/-- The grid points of the large ball that lie in the small ball are the small ball. -/
theorem filter_ball_small :
    (ball radius').filter (fun m => accOf m = true) = ball radius := by
  ext m
  rw [Finset.mem_filter, accOf_eq_true, mem_ball, mem_ball]
  exact ⟨fun h => h.2, fun h => ⟨mem_ball.1 (ball_mono (by norm_num) (mem_ball.2 h)), h⟩⟩

/-- **The coin says `true` with probability exactly `gridM⁻¹`.** -/
theorem coin_true_engine : Pr{let b ← engineCoin}[b = true] = gridM⁻¹ := by
  unfold engineCoin
  rw [prEvent_map, prEvent_sampleBall, filter_ball_small, gridM_inv]

/-- **An accepted full response is at most `gridM⁻¹` times as likely as under the target**,
for every shift and every event. -/
theorem ratio_shift (d : Mask) (q : Mask → Prop) :
    Pr{let z ← (fun m => m + d) <$> sampleBall radius'}[accOf z = true ∧ q z] ≤
      gridM⁻¹ * Pr{let z ← sampleBall radius}[q z] := by
  classical
  rw [prEvent_map, prEvent_sampleBall, prEvent_sampleBall, gridM_inv]
  have hc : ((ball radius').filter fun m => accOf (m + d) = true ∧ q (m + d)).card ≤
      ((ball radius).filter q).card := by
    refine Finset.card_le_card_of_injOn (fun m => m + d) ?_ ?_
    · intro m hm
      have hm' := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_ball.2 (accOf_eq_true.1 hm'.1), hm'.2⟩)
    · intro m _ m' _ h
      exact add_right_cancel h
  calc (((ball radius').filter fun m => accOf (m + d) = true ∧ q (m + d)).card : ℝ≥0∞) /
        ((ball radius').card : ℝ≥0∞)
      ≤ (((ball radius).filter q).card : ℝ≥0∞) / ((ball radius').card : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = ((ball radius).card : ℝ≥0∞) / ((ball radius').card : ℝ≥0∞) *
          ((((ball radius).filter q).card : ℝ≥0∞) / ((ball radius).card : ℝ≥0∞)) := by
        rw [div_eq_mul_inv ((ball radius).card : ℝ≥0∞) ((ball radius').card : ℝ≥0∞),
          mul_right_comm,
          ENNReal.mul_div_cancel (ball_card_ne_zero _) (ENNReal.natCast_ne_top _),
          div_eq_mul_inv]

/-! ## Acceptance: the statement that needs geometry -/

/-- The grid points of the small ball that the large ball, shifted by `d`, does not cover. -/
noncomputable def uncovered (d : Mask) : Finset Mask :=
  (ball radius).filter fun z => ¬ inBall radius' (z - d)

/-- **The acceptance bound, as a proposition** (`Engine/Counts.lean` proves it for the short
pairs of the model, `acceptBound_engine`). For every challenge and piece that are
`short` together, the grid points of the small ball that the large ball shifted by the
challenge times the piece does not cover are at most `eps` times the grid points of the
small ball. It is the paper's Lemma 2.4 with Lemma 3.1 (Section 2.6, page 6, and Section
3.2, page 9) for the grid in the place of the ball. -/
def AcceptBound (short : R → Piece → Prop) (eps : ℝ≥0∞) : Prop :=
  ∀ c p, short c p →
    ((uncovered (shift c p)).card : ℝ≥0∞) ≤ eps * ((ball radius).card : ℝ≥0∞)

/-- The acceptance bound is not contradictory: with `eps = 1` it holds and says nothing. -/
theorem acceptBound_one (short : R → Piece → Prop) : AcceptBound short 1 := by
  intro c p _
  rw [one_mul]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The masks whose shift is accepted are as many as the grid points of the small ball that
the shifted large ball covers. -/
theorem card_accepted (d : Mask) :
    ((ball radius').filter fun m => accOf (m + d) = true).card + (uncovered d).card =
      (ball radius).card := by
  have h1 : ((ball radius').filter fun m => accOf (m + d) = true).card =
      ((ball radius).filter fun z => inBall radius' (z - d)).card := by
    refine Finset.card_bij (fun m _ => m + d) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hb, ha⟩ := Finset.mem_filter.1 hm
      refine Finset.mem_filter.2 ⟨mem_ball.2 (accOf_eq_true.1 ha), ?_⟩
      rw [add_sub_cancel_right]
      exact mem_ball.1 hb
    · intro m _ m' _ h
      exact add_right_cancel h
    · intro z hz
      obtain ⟨hb, hc⟩ := Finset.mem_filter.1 hz
      refine ⟨z - d, Finset.mem_filter.2 ⟨mem_ball.2 hc, ?_⟩, sub_add_cancel z d⟩
      rw [sub_add_cancel]
      exact accOf_eq_true.2 (mem_ball.1 hb)
  rw [h1]
  exact Finset.card_filter_add_card_filter_not _

/-- **The test accepts with probability at least `(1 - ε)·gridM⁻¹`**, for a shift whose
uncovered part is at most `ε` of the small ball. -/
theorem accept_shift (d : Mask) (eps : ℝ≥0∞)
    (h : ((uncovered d).card : ℝ≥0∞) ≤ eps * ((ball radius).card : ℝ≥0∞)) :
    (1 - eps) * gridM⁻¹ ≤ Pr{let z ← (fun m => m + d) <$> sampleBall radius'}[accOf z = true] := by
  rw [prEvent_map, prEvent_sampleBall, gridM_inv, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have hc := card_accepted d
  have h2 : (((ball radius').filter fun m => accOf (m + d) = true).card : ℝ≥0∞) +
      ((uncovered d).card : ℝ≥0∞) = ((ball radius).card : ℝ≥0∞) := by
    exact_mod_cast hc
  calc (1 - eps) * ((ball radius).card : ℝ≥0∞)
      ≤ ((ball radius).card : ℝ≥0∞) - eps * ((ball radius).card : ℝ≥0∞) := by
        rw [ENNReal.sub_mul fun _ _ => ENNReal.natCast_ne_top _, one_mul]
    _ ≤ ((ball radius).card : ℝ≥0∞) - ((uncovered d).card : ℝ≥0∞) := tsub_le_tsub_left h _
    _ = (((ball radius').filter fun m => accOf (m + d) = true).card : ℝ≥0∞) := by
        rw [← h2, ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top _)]

/-! ## The law -/

/-- The terms of the model: `eps` and `negl` are given, and `M` is `gridM`. -/
noncomputable def engineTerms (eps negl : ℝ≥0∞) : Terms := ⟨eps, gridM, negl⟩

/-- **The law of the response holds for the model with its ideal sampler, given the
acceptance bound.** The coin and the ratio are proven; acceptance is `AcceptBound`. -/
theorem rejLaw_engine (short : R → Piece → Prop) (eps negl : ℝ≥0∞)
    (hacc : AcceptBound short eps) :
    RejLaw (engineRej P) (engineTerms eps negl) short engineCoin where
  coin_true := coin_true_engine
  ratio := fun c p _ q => ratio_shift (shift c p) q
  accept := fun c p hs => accept_shift (shift c p) eps (hacc c p hs)

/-- **The count that `TermsSane` asks of `gridM`, as a proposition** (`Engine/Counts.lean`
proves it, `radiusCount`): the large ball has
at least 3/2 as many grid points as the small one. For the balls of real space the quotient
is `(r'/r)^2816`, about 2.852. -/
def RadiusCount : Prop := 3 * (ball radius).card ≤ 2 * (ball radius').card

/-- **The terms of the model are in range**, given the count of the two balls, an `ε` below
1 and a finite `negl`. -/
theorem termsSane_engine (eps negl : ℝ≥0∞) (heps : eps < 1) (hnegl : negl ≠ ⊤)
    (hM : RadiusCount) : TermsSane (engineTerms eps negl) where
  eps_lt := heps
  M_ge := by
    change (3 : ℝ≥0∞) / 2 ≤ gridM
    unfold gridM
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm, ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (Or.inl (ball_card_ne_zero _))
        (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hM
  M_top := gridM_ne_top
  negl_top := hnegl

/-! ## The short pairs -/

/-- The sum of the squares of the centred coefficients of a vector. -/
def sqSumV {k : ℕ} (v : Vec k) : ℕ := ∑ i, ∑ j, cabs (coeffs (v i) j) ^ 2

/-- **The short pairs of the model**: the challenge times the piece, with its first part
divided by `ν = 6`, has length at most `B = 931.45` (the paper, Section 3.2, page 9, and
Section 3.4, page 12). Times 36 and in integers:
`36·B² = 31233567.69…`. -/
def shortB (c : R) (p : Piece) : Prop :=
  sqSumV (c • p.1) + 36 * sqSumV (c • p.2) ≤ 31233567

end Group101Proof.Engine
