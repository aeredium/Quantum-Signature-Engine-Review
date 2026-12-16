import Group101Proof.Engine.Arith

/-!
# The masks of the model: a fine grid, the weighted ball and the ideal sampler

`Engine/Plan.md`, section 2, file 2. In the signing code a mask is 2,816 floating-point
numbers, the first 1,280 of them (5 polynomials) made 6 times as long as the others, drawn in a
ball (the routine `SampleHyperball` of the adopted code; the paper, Table 2, the distribution of the
secret randomness). The model has no floating point. A mask here is a point of a grid: each
coordinate is a multiple of `1/N` taken modulo `q`, with `N = 2^32 + 1`, so the masks are a
finite group and a vector of integers modulo `q` can be added to one.

* `G` is one coordinate: the numerator `a` of `a / N`, modulo `q·N`.
* `rndC` rounds a coordinate to the nearest integer modulo `q`, and `embC` reads an integer
  modulo `q` as a grid coordinate. Rounding commutes with adding an integer
  (`rndC_add_embC`), exactly.
* `wnorm` is the weighted squared length in the units of the grid, read on centred values:
  the squares of the first part, plus 36 times the squares of the second part. A mask lies in
  the ball of radius `ρ` when `wnorm ≤ 36·N²·ρ²`, which says that the squares of the first
  part divided by `ν² = 36`, plus the squares of the second part, are at most `ρ²`
  (the routine `Excess` of the adopted code; the paper, Section 3.2, page 9).
* `sampleBall ρ` draws uniformly among the grid points of the ball. It is the ideal sampler.
  `prEvent_sampleBall` gives every probability under it as a quotient of two counts.

A grid point is rounded half upward. `N` is odd, so no grid point lies half way between two
integers, and rounding half upward is rounding to the nearest integer however halves are
treated.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-- The denominator of the grid: `2^32 + 1`. -/
abbrev gridDen : ℕ := 4294967297

/-- The modulus of a grid coordinate: `q · N`. -/
abbrev gridMod : ℕ := 35993616950222849

theorem gridMod_eq : gridMod = q * gridDen := by norm_num

theorem gridDen_odd : gridDen % 2 = 1 := by norm_num

instance : NeZero gridMod := ⟨by decide⟩

/-- One coordinate of a mask: the numerator of a multiple of `1/N`, modulo `q·N`. -/
abbrev G : Type := ZMod gridMod

/-- A grid coordinate rounded to the nearest integer, modulo `q`. -/
def rndC (a : G) : ZMod q := (((2 * a.val + gridDen) / (2 * gridDen) : ℕ) : ZMod q)

/-- An integer modulo `q` as a grid coordinate. -/
def embC (x : ZMod q) : G := ((gridDen * x.val : ℕ) : G)

/-- The arithmetic of `rndC_add_embC` on natural numbers: adding `N·x` to a numerator below
`q·N` and reducing modulo `q·N` moves the rounded value by `x`, up to one `q`. -/
theorem rnd_shift (a x : ℕ) (ha : a < 35993616950222849) (hx : x < 8380417) :
    (2 * ((a + 4294967297 * x) % 35993616950222849) + 4294967297) / (2 * 4294967297) =
        (2 * a + 4294967297) / (2 * 4294967297) + x ∨
      (2 * ((a + 4294967297 * x) % 35993616950222849) + 4294967297) / (2 * 4294967297) +
          8380417 =
        (2 * a + 4294967297) / (2 * 4294967297) + x := by
  omega

/-- **Rounding commutes with adding an integer**, in exact arithmetic. -/
theorem rndC_add_embC (a : G) (x : ZMod q) : rndC (a + embC x) = rndC a + x := by
  have ha : a.val < gridMod := ZMod.val_lt a
  have hx : x.val < q := ZMod.val_lt x
  have hv : (a + embC x).val = (a.val + gridDen * x.val) % gridMod := by
    rw [ZMod.val_add, embC, ZMod.val_natCast, Nat.add_mod_mod]
  have key := rnd_shift a.val x.val ha hx
  have hxc : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
  unfold rndC
  rw [hv]
  rcases key with h | h
  · rw [h, Nat.cast_add, hxc]
  · have h2 := congrArg (fun n : ℕ => (n : ZMod q)) h
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero, hxc] at h2
    exact h2

/-- Grid vectors of `k` polynomials. -/
abbrev GVec (k : ℕ) : Type := Fin k → Fin 256 → G

/-- **The masks**: a grid vector of 5 polynomials, which is the part that is 6 times as long,
and one of 6 polynomials. -/
abbrev Mask : Type := GVec 5 × GVec 6

/-- A grid vector rounded to a vector. -/
def rndV {k : ℕ} (m : GVec k) : Vec k := fun i => ofCoeffs fun j => rndC (m i j)

/-- A vector as a grid vector. -/
def embV {k : ℕ} (v : Vec k) : GVec k := fun i j => embC (coeffs (v i) j)

/-- Rounding commutes with adding a vector of integers. -/
theorem rndV_add_embV {k : ℕ} (m : GVec k) (v : Vec k) : rndV (m + embV v) = rndV m + v := by
  funext i
  apply coeffs.injective
  funext j
  rw [Pi.add_apply, coeffs_add_apply]
  simp only [rndV, ofCoeffs, Equiv.apply_symm_apply, Pi.add_apply, embV, rndC_add_embC]

/-- The sum of the squares of the centred coordinates of a grid vector. -/
def sqSum {k : ℕ} (m : GVec k) : ℕ := ∑ i, ∑ j, (m i j).valMinAbs.natAbs ^ 2

/-- The weighted squared length of a mask, in the units of the grid and times 36. -/
def wnorm (m : Mask) : ℕ := sqSum m.1 + 36 * sqSum m.2

/-- A mask lies in the weighted ball of radius `rad`. It is a structure so that the bound,
a product of large numbers, is unfolded only where a proof asks for it. -/
structure inBall (rad : ℕ) (m : Mask) : Prop where
  /-- The weighted squared length is at most `36·N²·rad²`. -/
  le : wnorm m ≤ 36 * gridDen ^ 2 * rad ^ 2

theorem inBall_iff {rad : ℕ} {m : Mask} : inBall rad m ↔ wnorm m ≤ 36 * gridDen ^ 2 * rad ^ 2 :=
  ⟨fun h => h.le, fun h => ⟨h⟩⟩

instance (rad : ℕ) : DecidablePred (inBall rad) := fun _ => decidable_of_iff _ inBall_iff.symm

/-- The grid points of the weighted ball of radius `rad`. It is irreducible: unfolding it
would list the grid, which has more than `2^8900` points. -/
@[irreducible] def ball (rad : ℕ) : Finset Mask := Finset.univ.filter (inBall rad)

theorem mem_ball {rad : ℕ} {m : Mask} : m ∈ ball rad ↔ inBall rad m := by
  unfold ball
  simp

/-- The origin lies in every ball. -/
theorem zero_inBall (rad : ℕ) : inBall rad 0 := by
  rw [inBall_iff]
  simp [wnorm, sqSum]

theorem ball_nonempty (rad : ℕ) : (ball rad).Nonempty := ⟨_, mem_ball.2 (zero_inBall rad)⟩

theorem ball_card_pos (rad : ℕ) : 0 < (ball rad).card := Finset.card_pos.2 (ball_nonempty rad)

/-- A smaller ball lies in a larger one. -/
theorem ball_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : ball r₁ ⊆ ball r₂ := by
  intro m hm
  rw [mem_ball, inBall_iff] at hm ⊢
  exact le_trans hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))

/-- The grid points of a ball, as a type. -/
abbrev BallPt (rad : ℕ) : Type := {m : Mask // inBall rad m}

instance (rad : ℕ) : Nonempty (BallPt rad) := ⟨⟨0, zero_inBall rad⟩⟩

/-- **The ideal sampler**: a uniform draw among the grid points of the weighted ball. -/
noncomputable def sampleBall (rad : ℕ) : ProbComp Mask :=
  letI : SampleableType (BallPt rad) := SampleableType.ofFintype (BallPt rad)
  Subtype.val <$> ($ᵗ (BallPt rad) : ProbComp (BallPt rad))

/-- **Every probability under the ideal sampler is a quotient of two counts.** -/
theorem prEvent_sampleBall (rad : ℕ) (p : Mask → Prop) [DecidablePred p] :
    Pr{let m ← sampleBall rad}[p m] =
      (((ball rad).filter p).card : ℝ≥0∞) / ((ball rad).card : ℝ≥0∞) := by
  let _ : SampleableType (BallPt rad) := SampleableType.ofFintype (BallPt rad)
  change Pr{let m ← Subtype.val <$> ($ᵗ (BallPt rad) : ProbComp (BallPt rad))}[p m] = _
  rw [prEvent_map]
  have h := SampleableType.prEvent_uniformSample (α := BallPt rad) (fun x => p x.1)
  refine h.trans ?_
  have h1 : Fintype.card (BallPt rad) = (ball rad).card :=
    Fintype.card_of_subtype (ball rad) fun _ => mem_ball
  have h2 : (Finset.univ.filter fun x : BallPt rad => p x.1).card =
      ((ball rad).filter p).card := by
    have hm : (Finset.univ.filter fun x : BallPt rad => p x.1).map
        (Function.Embedding.subtype _) = (ball rad).filter p := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, mem_ball]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hb, hp⟩
        exact ⟨⟨m, hb⟩, hp, rfl⟩
    rw [← hm, Finset.card_map]
  rw [h1, h2]

/-- The radius of the target: `r = 510387` (the paper, Appendix A, ML-DSA 65, three of three;
the routine `GetThresholdParams` of the adopted code). -/
abbrev radius : ℕ := 510387

/-- The radius of the masks: `r' = 510577`. It is wider than the radius `510504` of the paper's
Appendix A, so that the count of `Engine/Counts.lean` gives `ε = 2^-80`. -/
abbrev radius' : ℕ := 510577

end Group101Proof.Engine
