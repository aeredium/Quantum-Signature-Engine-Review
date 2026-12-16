import Group101Proof.Engine.IntBall

/-!
# The two counts of the model: the quotient of the two balls, and the acceptance bound

`Engine/PlanRound2.md`, sections 2 and 5. A mask is read as the integer vector of its 2,816
centred coordinates (`toZ`), with weight 1 on the first 1,280 and 36 on the others; its
weighted square length `wnorm` is then `qf wgt`. For a threshold up to that of the large ball
the masks below the threshold are as many as the integer vectors below it (`card_eq_ballZ`).

* `radiusCount : RadiusCount`: the large ball has at least 3/2 as many grid points as the
  small one. It is the chain of `IntBall.lean` with 104 steps (`ratioJ`).
* `acceptBound_engine : AcceptBound shortB (2 ^ 80)⁻¹`. For a short pair, a grid point of the
  small ball that the shifted large ball does not cover, moved by 111 times the shift
  (`capMul`), lies in a ball whose threshold `capThr` is 0.95875 of the small one (`qf_cap`,
  an identity). The chain with 5,808 steps (`chainJ`) bounds the points of that ball by
  `2^-80` of the small ball.

No real number is used. The numbers were checked with exact integers before they were
written here.

**The literals that depend on the radius of the masks** are gathered in one block below:
`thrR'`, `coordBound`, `capMul`, `capThr`, `chainJ`, `epsBits` and `ratioJ`. Each has one
checked line beside it. For another radius `radius'` of `Engine/Grid.lean` these literals
change, with the exponent and the number of steps written in the statements of
`card_ball_ratio_lower`, `card_cap_le`, `acceptBound_engine` and `engineEps_lt_one`, which the
compiler compares with the block.
-/

open Finset ENNReal

namespace Group101Proof.Engine

/-! ## The masks as integer vectors -/

/-- The 2,816 coordinates of a mask. -/
abbrev Coord : Type := (Fin 5 × Fin 256) ⊕ (Fin 6 × Fin 256)

theorem card_Coord : Fintype.card Coord = 2816 := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- The weights: 1 on the first part, 36 on the second. -/
def wgt : Coord → ℕ := Sum.elim (fun _ => 1) (fun _ => 36)

theorem one_le_wgt (c : Coord) : 1 ≤ wgt c := by
  rcases c with c | c <;> simp [wgt]

theorem wgt_le (c : Coord) : wgt c ≤ 36 := by
  rcases c with c | c <;> simp [wgt]

/-- The centred coordinates of a mask. -/
def toZ (m : Mask) : Coord → ℤ :=
  Sum.elim (fun p => (m.1 p.1 p.2).valMinAbs) (fun p => (m.2 p.1 p.2).valMinAbs)

theorem toZ_injective : Function.Injective toZ := by
  intro m m' h
  refine Prod.ext ?_ ?_
  · funext i j
    have := congrFun h (Sum.inl (i, j))
    exact ZMod.valMinAbs_inj.1 this
  · funext i j
    have := congrFun h (Sum.inr (i, j))
    exact ZMod.valMinAbs_inj.1 this

/-- The weighted square length of a mask is that of its integer vector. -/
theorem qf_toZ (m : Mask) : qf wgt (toZ m) = (wnorm m : ℤ) := by
  unfold qf wnorm sqSum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [wgt, toZ, Sum.elim_inl, Sum.elim_inr]
  push_cast
  simp only [sq_abs, one_mul, Finset.mul_sum]

/-- A coordinate of an integer vector is no longer than the root of the weighted length. -/
theorem coord_abs_le {x : Coord → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : qf wgt x ≤ b ^ 2) (c : Coord) :
    |x c| ≤ b := by
  have h1 := term_le_qf wgt x c
  have h2 : (1 : ℤ) ≤ wgt c := by exact_mod_cast one_le_wgt c
  refine abs_le_of_sq_le_sq ?_ hb
  nlinarith [sq_nonneg (x c)]

/-- The threshold of the small ball: `36·N²·510387²`. -/
abbrev thrR : ℕ := 172990172387360078066116465045956

theorem thrR_eq : 36 * gridDen ^ 2 * radius ^ 2 = thrR := by norm_num

/-- The bound on the weighted square length of the shift of a short pair, in the units of the
grid: `31233567·N²`. -/
abbrev shiftThr : ℕ := 576157617226354516574377503

/-! ## The literals that depend on the radius of the masks

Seven literals, each with its checked line. -/

/-- The threshold of the large ball: `36·N²·510577²`. -/
abbrev thrR' : ℕ := 173118993264876725224559601701796

theorem thrR'_eq : 36 * gridDen ^ 2 * radius' ^ 2 = thrR' := by norm_num

/-- The bound of a coordinate of a point of the large ball: `6·N·510577`. -/
abbrev coordBound : ℕ := 13157469105602214

/-- The square of the coordinate bound covers the threshold of the large ball, and twice the
bound is below the modulus of a grid coordinate. -/
theorem coordBound_spec : thrR' ≤ coordBound ^ 2 ∧ 2 * coordBound < gridMod := by
  constructor <;> norm_num

/-- The multiple of the shift by which an uncovered point is moved. It is the whole number
that makes `capThr` least. -/
abbrev capMul : ℕ := 111

/-- The threshold of the ball that holds the moved cap:
`(k+1)·thrR - k·(thrR' + 1) + (k² + k)·shiftThr` with `k = capMul`. -/
abbrev capThr : ℕ := 165853846480370282828980957364901

theorem capThr_eq :
    capThr + capMul * (thrR' + 1) = (capMul + 1) * thrR + (capMul ^ 2 + capMul) * shiftThr := by
  norm_num

/-- The number of steps of the chain from `capThr` to `thrR`. -/
abbrev chainJ : ℕ := 5808

theorem chainJ_spec : 253440000000000000000000000000000 ≤ 3 * capThr ∧
    281601 * capThr + chainJ * (2 * thrR + 281601) ≤ 281601 * thrR := by
  constructor <;> norm_num

/-- The exponent of the acceptance bound: `ε = 2^-epsBits`. One factor 2 takes 72 steps. -/
abbrev epsBits : ℕ := 80

theorem epsBits_spec : 72 * epsBits ≤ chainJ := by norm_num

/-- The number of steps of the chain from `thrR` to `thrR'`. -/
abbrev ratioJ : ℕ := 104

theorem ratioJ_spec : 281601 * thrR + ratioJ * (2 * thrR' + 281601) ≤ 281601 * thrR' ∧
    3 * 5000 ^ ratioJ ≤ 2 * 5049 ^ ratioJ := by
  constructor <;> norm_num

/-- An integer vector below the threshold of the large ball is the vector of the mask it is
read as. -/
theorem toZ_ofZ {x : Coord → ℤ} (h : qf wgt x ≤ thrR') :
    toZ (fun i j => ((x (Sum.inl (i, j)) : ℤ) : G), fun i j => ((x (Sum.inr (i, j)) : ℤ) : G)) =
      x := by
  have hsq : ((thrR' : ℕ) : ℤ) ≤ ((coordBound : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast coordBound_spec.1
  have hmod : 2 * ((coordBound : ℕ) : ℤ) < ((gridMod : ℕ) : ℤ) := by
    exact_mod_cast coordBound_spec.2
  have hb : ∀ c, |x c| ≤ ((coordBound : ℕ) : ℤ) :=
    coord_abs_le (Int.natCast_nonneg _) (le_trans h hsq)
  generalize ((coordBound : ℕ) : ℤ) = b at hmod hb
  push_cast at hmod
  funext c
  rcases c with ⟨i, j⟩ | ⟨i, j⟩
  · have h1 := abs_le.1 (hb (Sum.inl (i, j)))
    change (((x (Sum.inl (i, j)) : ℤ) : G)).valMinAbs = x (Sum.inl (i, j))
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    constructor <;> push_cast <;> linarith [h1.1, h1.2, hmod]
  · have h1 := abs_le.1 (hb (Sum.inr (i, j)))
    change (((x (Sum.inr (i, j)) : ℤ) : G)).valMinAbs = x (Sum.inr (i, j))
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    constructor <;> push_cast <;> linarith [h1.1, h1.2, hmod]

/-- **The masks below a threshold are as many as the integer vectors below it**, up to the
threshold of the large ball. -/
theorem card_eq_ballZ (s : Finset Mask) (T : ℕ) (hT : T ≤ thrR')
    (hs : ∀ m, m ∈ s ↔ wnorm m ≤ T) : s.card = (ballZ wgt T).card := by
  refine Finset.card_bij (fun m _ => toZ m) ?_ ?_ ?_
  · intro m hm
    rw [mem_ballZ one_le_wgt, qf_toZ]
    exact_mod_cast (hs m).1 hm
  · intro m _ m' _ h
    exact toZ_injective h
  · intro x hx
    rw [mem_ballZ one_le_wgt] at hx
    have hx' : qf wgt x ≤ thrR' := le_trans hx (by exact_mod_cast hT)
    refine ⟨_, ?_, toZ_ofZ hx'⟩
    rewrite [hs]
    have := qf_toZ (fun i j => ((x (Sum.inl (i, j)) : ℤ) : G),
      fun i j => ((x (Sum.inr (i, j)) : ℤ) : G))
    rewrite [toZ_ofZ hx'] at this
    rewrite [this] at hx
    exact_mod_cast hx

theorem card_ball_small : (ball radius).card = (ballZ wgt thrR).card :=
  card_eq_ballZ _ _ (by norm_num) fun m => by rw [mem_ball, inBall_iff, thrR_eq]

theorem card_ball_large : (ball radius').card = (ballZ wgt thrR').card :=
  card_eq_ballZ _ _ le_rfl fun m => by rw [mem_ball, inBall_iff, thrR'_eq]

/-! ## The quotient of the two balls -/

/-- From a chain of `J` steps and a comparison of the two powers. -/
theorem cancel_pow {a b c d J X Y : ℕ} (h : a ^ J * X ≤ b ^ J * Y) (hn : c * b ^ J ≤ d * a ^ J)
    (hb : 0 < b) : c * X ≤ d * Y := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hb : 0 < b ^ J)
  calc b ^ J * (c * X) = c * b ^ J * X := by ring
    _ ≤ d * a ^ J * X := Nat.mul_le_mul_right _ hn
    _ = d * (a ^ J * X) := by ring
    _ ≤ d * (b ^ J * Y) := Nat.mul_le_mul_left _ h
    _ = b ^ J * (d * Y) := by ring

/-- **The large ball has at least 3/2 as many grid points as the small one.** -/
theorem radiusCount : RadiusCount := by
  unfold RadiusCount
  rewrite [card_ball_small, card_ball_large]
  exact cancel_pow
    (ballZ_chain one_le_wgt wgt_le card_Coord thrR' ratioJ thrR thrR' (by norm_num) le_rfl
      ratioJ_spec.1)
    ratioJ_spec.2 (by norm_num)

/-- **A lower bound of the quotient of the two counts**: the large ball has at least
`(5049/5000)^104`, more than 2.757, times the grid points of the small one. 104 is the
largest number of steps the chain allows between the two thresholds (`ratioJ`). The number of
the statement, `(510577/510387)^2816`, is about 2.852. An upper bound is not proven. -/
theorem card_ball_ratio_lower :
    5049 ^ 104 * (ball radius).card ≤ 5000 ^ 104 * (ball radius').card := by
  rewrite [card_ball_small, card_ball_large]
  have h := ballZ_chain one_le_wgt wgt_le card_Coord thrR' ratioJ thrR thrR' (by norm_num)
    le_rfl ratioJ_spec.1
  have he : ratioJ = 104 := rfl
  rewrite [he] at h
  exact h

/-! ## The cap -/

/-- The identity of the cap, for every multiple `k`: the length of `x + k·δ` from those of
`x`, `x - δ` and `δ`. -/
theorem qf_cap {ι : Type} [Fintype ι] (w : ι → ℕ) (x δ : ι → ℤ) (k : ℤ) :
    qf w (fun c => x c + k * δ c) =
      (k + 1) * qf w x - k * qf w (fun c => x c - δ c) + (k ^ 2 + k) * qf w δ := by
  unfold qf
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The centred value of an embedded integer is `N` times its centred value. -/
theorem valMinAbs_embC (x : ZMod q) : (embC x).valMinAbs = gridDen * x.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  have hm0 := x.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at hm0
  have hm : -(8380417 : ℤ) < x.valMinAbs * 2 ∧ x.valMinAbs * 2 ≤ 8380417 := hm0
  constructor
  · have h0 : ((q * gridDen : ℕ) : G) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨1, by norm_num⟩
    unfold embC
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · push_cast
      rfl
    · push_cast at h0 ⊢
      linear_combination h0
  · rw [Set.mem_Ioc]
    constructor <;> push_cast <;> linarith [hm.1, hm.2]

theorem sqSum_embV {k : ℕ} (v : Vec k) : sqSum (embV v) = gridDen ^ 2 * sqSumV v := by
  unfold sqSum sqSumV embV cabs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valMinAbs_embC, Int.natAbs_mul, mul_pow]
  rfl

/-- The shift of a short pair is short, in the units of the grid. -/
theorem wnorm_shift {c : R} {p : Piece} (h : shortB c p) : wnorm (shift c p) ≤ shiftThr := by
  have h1 : wnorm (shift c p) = gridDen ^ 2 * (sqSumV (c • p.1) + 36 * sqSumV (c • p.2)) := by
    unfold wnorm shift
    rw [sqSum_embV, sqSum_embV]
    ring
  have h2 : gridDen ^ 2 * 31233567 = shiftThr := by norm_num
  rewrite [h1, ← h2]
  exact Nat.mul_le_mul_left _ h

/-- The integer vector of a difference, when nothing wraps around. -/
theorem toZ_sub {z d : Mask} (hz : qf wgt (toZ z) ≤ thrR)
    (hd : qf wgt (toZ d) ≤ shiftThr) :
    toZ (z - d) = fun c => toZ z c - toZ d c := by
  have hbz : ∀ c, |toZ z c| ≤ 13152572842883634 :=
    coord_abs_le (by norm_num) (le_trans hz (by norm_num))
  have hbd : ∀ c, |toZ d c| ≤ 24004572222933 :=
    coord_abs_le (by norm_num) (le_trans hd (by norm_num))
  funext c
  rcases c with ⟨i, j⟩ | ⟨i, j⟩
  · have h1 := abs_le.1 (hbz (Sum.inl (i, j)))
    have h2 := abs_le.1 (hbd (Sum.inl (i, j)))
    change (z.1 i j - d.1 i j).valMinAbs = (z.1 i j).valMinAbs - (d.1 i j).valMinAbs
    change _ ≤ (z.1 i j).valMinAbs ∧ (z.1 i j).valMinAbs ≤ _ at h1
    change _ ≤ (d.1 i j).valMinAbs ∧ (d.1 i j).valMinAbs ≤ _ at h2
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp, ?_⟩
    rw [Set.mem_Ioc]
    constructor <;> push_cast <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := abs_le.1 (hbz (Sum.inr (i, j)))
    have h2 := abs_le.1 (hbd (Sum.inr (i, j)))
    change (z.2 i j - d.2 i j).valMinAbs = (z.2 i j).valMinAbs - (d.2 i j).valMinAbs
    change _ ≤ (z.2 i j).valMinAbs ∧ (z.2 i j).valMinAbs ≤ _ at h1
    change _ ≤ (d.2 i j).valMinAbs ∧ (d.2 i j).valMinAbs ≤ _ at h2
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp, ?_⟩
    rw [Set.mem_Ioc]
    constructor <;> push_cast <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The uncovered points lie, after a translation, in a smaller ball.** -/
theorem card_uncovered_le {d : Mask} (hd : wnorm d ≤ shiftThr) :
    (uncovered d).card ≤ (ballZ wgt capThr).card := by
  have hd' : qf wgt (toZ d) ≤ shiftThr := by
    rewrite [qf_toZ]
    exact_mod_cast hd
  refine Finset.card_le_card_of_injOn (fun z c => toZ z c + (capMul : ℤ) * toZ d c) ?_ ?_
  · intro z hz
    have hz2 : z ∈ (ball radius).filter fun z => ¬ inBall radius' (z - d) := hz
    have hb : z ∈ ball radius := (Finset.mem_filter.1 hz2).1
    have hn : ¬ inBall radius' (z - d) := (Finset.mem_filter.1 hz2).2
    rewrite [mem_ball, inBall_iff, thrR_eq] at hb
    rewrite [inBall_iff, thrR'_eq, not_le] at hn
    have hz' : qf wgt (toZ z) ≤ thrR := by
      rewrite [qf_toZ]
      exact_mod_cast hb
    have hsub : (thrR' : ℤ) + 1 ≤ qf wgt (fun c => toZ z c - toZ d c) := by
      rewrite [← toZ_sub hz' hd', qf_toZ]
      exact_mod_cast hn
    have hcap : ((capThr : ℕ) : ℤ) + ((capMul : ℕ) : ℤ) * (((thrR' : ℕ) : ℤ) + 1) =
        (((capMul : ℕ) : ℤ) + 1) * ((thrR : ℕ) : ℤ) +
          (((capMul : ℕ) : ℤ) ^ 2 + ((capMul : ℕ) : ℤ)) * ((shiftThr : ℕ) : ℤ) := by
      exact_mod_cast capThr_eq
    rewrite [Finset.mem_coe, mem_ballZ one_le_wgt, qf_cap]
    have hk : (0 : ℤ) ≤ ((capMul : ℕ) : ℤ) := Int.natCast_nonneg _
    have hk2 : (0 : ℤ) ≤ ((capMul : ℕ) : ℤ) ^ 2 + ((capMul : ℕ) : ℤ) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hz' (by linarith : (0 : ℤ) ≤ ((capMul : ℕ) : ℤ) + 1)
    have e2 := mul_le_mul_of_nonneg_left hsub hk
    have e3 := mul_le_mul_of_nonneg_left hd' hk2
    linarith
  · intro z _ z' _ h
    apply toZ_injective
    funext c
    have := congrFun h c
    simpa using this

/-! ## The acceptance bound -/

/-- `2^e` steps of `b` fit in `J` steps of `a` when `J` is at least `72·e`, from 72 steps
for one factor 2. -/
theorem pow_split (a b e J : ℕ) (h : 2 * b ^ 72 ≤ a ^ 72) (hab : b ≤ a) (hJ : 72 * e ≤ J) :
    2 ^ e * b ^ J ≤ a ^ J := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hJ
  have e' : ∀ x : ℕ, x ^ (72 * e + m) = (x ^ 72) ^ e * x ^ m := fun x => by
    rw [← pow_mul, ← pow_add]
  rw [e' a, e' b]
  calc 2 ^ e * ((b ^ 72) ^ e * b ^ m) = (2 * b ^ 72) ^ e * b ^ m := by
        rw [mul_pow, mul_assoc]
    _ ≤ (a ^ 72) ^ e * a ^ m :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h e) (Nat.pow_le_pow_left hab m)

/-- The ball that holds the moved cap has at most `2^-epsBits` of the points of the small
ball, in the literals of the block. -/
theorem card_cap_le_bits : 2 ^ epsBits * (ballZ wgt capThr).card ≤ (ball radius).card := by
  rewrite [card_ball_small, ← Nat.one_mul (ballZ wgt thrR).card]
  exact cancel_pow
    (ballZ_chain one_le_wgt wgt_le card_Coord thrR chainJ capThr thrR chainJ_spec.1 le_rfl
      chainJ_spec.2)
    (le_trans (pow_split 5049 5000 epsBits chainJ (by norm_num) (by norm_num) epsBits_spec)
      (Nat.one_mul _).ge)
    (by norm_num)

/-- The ball that holds the moved cap has at most `2^-80` of the points of the small ball. -/
theorem card_cap_le : 2 ^ 80 * (ballZ wgt capThr).card ≤ (ball radius).card := by
  have h := card_cap_le_bits
  have he : epsBits = 80 := rfl
  rewrite [he] at h
  exact h

/-- **The acceptance bound of the model, with `ε = 2^-80`.** For a short pair, the grid
points of the small ball that the shifted large ball does not cover are at most `2^-80` of the
grid points of the small ball. -/
theorem acceptBound_engine : AcceptBound shortB ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  intro c p hs
  have h1 := card_uncovered_le (wnorm_shift hs)
  have h2 := card_cap_le
  have h3 : (uncovered (shift c p)).card * 2 ^ 80 ≤ (ball radius).card :=
    le_trans (le_of_eq (Nat.mul_comm _ _)) (le_trans (Nat.mul_le_mul_left _ h1) h2)
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl (by norm_num))]
  exact_mod_cast h3

/-- `2^-80` is below 1. -/
theorem engineEps_lt_one : ((2 : ℝ≥0∞) ^ 80)⁻¹ < 1 :=
  ENNReal.inv_lt_one.2 (by norm_num)

end Group101Proof.Engine
