import Group101Proof.Engine.Rej

/-!
# Functions of one integer coordinate, for the count of the points of a ball

`Engine/PlanRound2.md`, section 3. Every constant is written as a numeral, so that each fact is
linear arithmetic with division by a numeral: `K = 281600`, `K + 1 = 281601`, `P = 283800`,
`L0 = 128 · P = 36326400`.

* `strF` stretches a coordinate by `1 + 1/K`, rounding toward zero; `strG` is `strF` moved one
  unit toward zero; `strC` gives the coordinate back from either; `strGap` says which of the two
  a value came from.
* `muK` sends a coordinate to a nonzero multiple of `K` that is no longer than the larger of
  the coordinate and `L0`, and takes each value on at most `P` consecutive integers, which
  begin at `muLo`.
* `halfZ` halves toward zero.

Nothing here is about probability.
-/

namespace Group101Proof.Engine

/-- The stretch of one coordinate by `1 + 1/K`, toward zero. -/
def strF (t : ℤ) : ℤ := if 0 ≤ t then t + t / 281600 else t - (-t) / 281600

/-- The stretch moved one unit toward zero. -/
def strG (t : ℤ) : ℤ := if 0 ≤ t then strF t - 1 else strF t + 1

/-- The coordinate back from its stretch. -/
def strC (y : ℤ) : ℤ := if 0 ≤ y then y - y / 281601 else y + (-y) / 281601

/-- A value that the stretch misses. -/
def strGap (y : ℤ) : Prop := (if 0 ≤ y then y else -y) % 281601 = 281600

instance : DecidablePred strGap := fun y => by unfold strGap; infer_instance

theorem strC_strF (t : ℤ) : strC (strF t) = t := by
  unfold strC strF
  split_ifs <;> omega

theorem not_strGap_strF (t : ℤ) : ¬ strGap (strF t) := by
  unfold strGap strF
  split_ifs <;> omega

theorem strC_strG {t : ℤ} (h0 : t ≠ 0) (hK : t % 281600 = 0) : strC (strG t) = t := by
  unfold strC strG strF
  split_ifs <;> omega

theorem strGap_strG {t : ℤ} (h0 : t ≠ 0) (hK : t % 281600 = 0) : strGap (strG t) := by
  unfold strGap strG strF
  split_ifs <;> omega

/-- The stretch is at most `1 + 1/K` times as long. -/
theorem strF_sq (t : ℤ) : 281600 ^ 2 * strF t ^ 2 ≤ 281601 ^ 2 * t ^ 2 := by
  have h : |281600 * strF t| ≤ |281601 * t| := by
    rw [abs_le, le_abs, neg_le, le_abs]
    unfold strF
    split_ifs <;> constructor <;> omega
  have := sq_le_sq.2 h
  nlinarith [this]

/-- The moved stretch is no longer than the stretch. -/
theorem strG_sq {t : ℤ} (h0 : t ≠ 0) : strG t ^ 2 ≤ strF t ^ 2 := by
  apply sq_le_sq.2
  rw [abs_le, le_abs, neg_le, le_abs]
  unfold strG strF
  split_ifs <;> constructor <;> omega

/-- A nonzero multiple of `K` near a coordinate. -/
def muK (t : ℤ) : ℤ :=
  if 0 ≤ t then 281600 * (1 + t / 283800) else -(281600 * (1 + (-t - 1) / 283800))

/-- Where the integers that `muK` sends to a value begin. -/
def muLo (z : ℤ) : ℤ := if 0 < z then (z / 281600 - 1) * 283800 else z / 281600 * 283800

theorem muK_ne_zero (t : ℤ) : muK t ≠ 0 := by
  unfold muK
  split_ifs <;> omega

theorem muK_mod (t : ℤ) : muK t % 281600 = 0 := by
  unfold muK
  split_ifs <;> omega

/-- `muK` is no longer than the coordinate, or no longer than `L0`. -/
theorem muK_sq (t : ℤ) : muK t ^ 2 ≤ t ^ 2 ∨ muK t ^ 2 ≤ 36326400 ^ 2 := by
  have h : |muK t| ≤ |t| ∨ |muK t| ≤ |(36326400 : ℤ)| := by
    rw [abs_le, abs_le, le_abs, neg_le, le_abs]
    unfold muK
    norm_num
    split_ifs <;> omega
  rcases h with h | h
  · exact Or.inl (sq_le_sq.2 h)
  · exact Or.inr (sq_le_sq.2 h)

/-- The integers that `muK` sends to one value lie in `P` consecutive ones. -/
theorem muK_fiber (t : ℤ) : muLo (muK t) ≤ t ∧ t ≤ muLo (muK t) + 283799 := by
  unfold muLo muK
  split_ifs <;> omega

/-- Half of a coordinate, toward zero. -/
def halfZ (t : ℤ) : ℤ := if 0 ≤ t then t / 2 else -((-t) / 2)

theorem halfZ_rem (t : ℤ) : -1 ≤ t - 2 * halfZ t ∧ t - 2 * halfZ t ≤ 1 := by
  unfold halfZ
  split_ifs <;> omega

theorem halfZ_sq (t : ℤ) : 4 * halfZ t ^ 2 ≤ t ^ 2 := by
  have h : |2 * halfZ t| ≤ |t| := by
    rw [abs_le, le_abs, neg_le, le_abs]
    unfold halfZ
    split_ifs <;> constructor <;> omega
  have := sq_le_sq.2 h
  nlinarith [this]

end Group101Proof.Engine
