import Group101Proof.Engine.Target2

/-!
# The resampler of the model, as a program

`Engine/PlanResampler.md`. The bound of the target for the second model (`engine2_target`) takes
a `KeyResampler` as an argument: a program that, from a public key, draws a seed and a vector
among those that give that public key. The only one built so far, `KeyResampler.fibre`, is
defined by classical choice and nothing is known of its work. This file builds the resampler of
the model as a program and proves its law.

**What the public key keeps.** `publicKeyOf rho t` is the seed `rho` and, for each of the 1,536
coefficients of `t`, its high part `power2C`, the high part of Power2Round of FIPS 204. Nothing
else. So from a public key the seed is known, and the vector is any vector with those high
parts.

**The fibres of the rounding.** On the representative between `0` and `q - 1` the high part is
`(x + 4095) / 8192`. The coefficients with high part `h` are the `lowSize h` consecutive
representatives from `lowBase h` on (`power2C_eq_iff`, `card_power2C_fibre`):

* `h = 0`: from `0` to `4096`, 4,097 values;
* `1 ≤ h ≤ 1022`: from `8192·h − 4095` to `8192·h + 4096`, 8,192 values;
* `h = 1023`: from `8376321` to `q − 1 = 8380416`, 4,096 values.

The three sizes are not equal. Each of them divides `lowDraws = 4097 · 8192 = 33562624`
(`lowSize_dvd`).

**The program.** `engineResample pk` draws one number below `lowDraws` for each of the 1,536
coefficients, with the uniform sampler of the library for a table of `Fin lowDraws`, and
returns the seed of `pk` and the vector whose coefficient is `lowBase h` plus the drawn number
modulo `lowSize h`, for `h` the high part that `pk` holds at that place. Because `lowSize h`
divides `lowDraws`, the drawn number modulo `lowSize h` is uniform among the `lowSize h` low
parts, whatever the size. The program is a `def` that Lean compiles. It makes no classical
choice, enumerates nothing and does not read the parameters of the model.

**The law** (`engineResample_law`) is proven by a bijection, without counting: on one
coefficient, `swapLow` exchanges the low part of the coefficient with the drawn number modulo
the size of the fibre, and keeps the high part; it is its own inverse (`swapLow_swapLow`). On
every coefficient at once (`swapV`) it carries a uniform pair of a vector and a table of drawn
numbers to a uniform pair, and the vector of its image is the vector the program returns.

* `engineResampler2 P : KeyResampler (engineModel2 P)` and `engineResampler P` for the first
  model: the two models have the same public key, so the program and the law are the same;
* `engine2_target_program`: `engine2_target` at that resampler. No resampler is left as a
  hypothesis and none is defined by choice.

What this does not say: the uniform draw of a number below `lowDraws` is one query to the
uniform oracle of the library, taken as one step. `lowDraws` is not a power of two; a machine
that has only fair bits draws 13 of them and one number below 4,097, and the second draw has
no fixed ceiling on its bits. No count of the queries of the program is proven here.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-! ## The fibres of Power2Round, in the natural numbers -/

/-- The least representative whose high part is `h`: `8192·h − 4095`, and `0` for `h = 0`. -/
def lowBase (h : ℕ) : ℕ := 8192 * h - 4095

/-- The number of representatives whose high part is `h`. -/
def lowSize (h : ℕ) : ℕ := if h = 0 then 4097 else if h = 1023 then 4096 else 8192

/-- The range of one draw of the resampler: `4097 · 8192`, a multiple of every `lowSize h`. -/
abbrev lowDraws : ℕ := 33562624

instance : NeZero lowDraws := ⟨by decide⟩

theorem lowDraws_eq : lowDraws = 4097 * 8192 := by norm_num

/-- The size of a fibre is one of three numbers. -/
theorem lowSize_cases (h : ℕ) : lowSize h = 4097 ∨ lowSize h = 4096 ∨ lowSize h = 8192 := by
  unfold lowSize
  split_ifs <;> simp

theorem lowSize_pos (h : ℕ) : 0 < lowSize h := by
  rcases lowSize_cases h with e | e | e <;> rw [e] <;> norm_num

/-- **Every size of fibre divides the range of a draw**, so a draw reduced modulo the size is
uniform. -/
theorem lowSize_dvd (h : ℕ) : lowSize h ∣ lowDraws := by
  rcases lowSize_cases h with e | e | e <;> rw [e]
  · exact ⟨8192, by norm_num⟩
  · exact ⟨8194, by norm_num⟩
  · exact ⟨4097, by norm_num⟩

/-- A representative lies in the interval of its high part. -/
theorem power2_fibre (v : ℕ) (hv : v < 8380417) :
    lowBase ((v + 4095) / 8192 % 1024) ≤ v ∧
      v < lowBase ((v + 4095) / 8192 % 1024) + lowSize ((v + 4095) / 8192 % 1024) := by
  unfold lowBase lowSize
  split_ifs <;> omega

/-- A number of the interval of `h` is a representative, and its high part is `h`. -/
theorem power2_back (h r : ℕ) (hh : h < 1024) (hr : r < lowSize h) :
    lowBase h + r < 8380417 ∧ (lowBase h + r + 4095) / 8192 % 1024 = h := by
  unfold lowBase
  unfold lowSize at hr
  split_ifs at hr <;> omega

/-- The sizes of the fibres add up to the modulus: one fibre of 4,097, 1,022 of 8,192 and one
of 4,096. -/
theorem lowSize_sum : 4097 + 1022 * 8192 + 4096 = q := by norm_num

/-- The number that `swapLow` writes back is below the range of a draw. -/
theorem swap_lt (s u r : ℕ) (hs : s = 4097 ∨ s = 4096 ∨ s = 8192) (hu : u < 33562624)
    (hr : r < s) : u / s * s + r < 33562624 := by
  rcases hs with rfl | rfl | rfl <;> omega

/-- The arithmetic of the exchange of two low parts, done twice. -/
theorem swap_arith (s b u v : ℕ) (hs : s = 4097 ∨ s = 4096 ∨ s = 8192) (hb : b ≤ v)
    (hv : v < b + s) :
    b + (u / s * s + (v - b)) % s = v ∧
      (u / s * s + (v - b)) / s * s + (b + u % s - b) = u := by
  rcases hs with rfl | rfl | rfl <;> omega

/-! ## One coefficient -/

/-- The coefficient with high part `h` and the low part that the drawn number `u` gives:
`lowBase h` plus `u` modulo `lowSize h`. -/
def recombine (h : Fin 1024) (u : Fin lowDraws) : ZMod q :=
  ((lowBase h.val + u.val % lowSize h.val : ℕ) : ZMod q)

theorem val_recombine (h : Fin 1024) (u : Fin lowDraws) :
    (recombine h u).val = lowBase h.val + u.val % lowSize h.val :=
  ZMod.val_natCast_of_lt
    (power2_back h.val _ h.isLt (Nat.mod_lt _ (lowSize_pos _))).1

/-- **The recombined coefficient has the high part it was made from.** -/
theorem power2C_recombine (h : Fin 1024) (u : Fin lowDraws) : power2C (recombine h u) = h := by
  apply Fin.ext
  change ((recombine h u).val + 4095) / 8192 % 1024 = h.val
  rw [val_recombine]
  exact (power2_back h.val _ h.isLt (Nat.mod_lt _ (lowSize_pos _))).2

/-- **The fibre of a high part**: the coefficients with high part `h` are those whose
representative lies in the `lowSize h` consecutive numbers from `lowBase h` on. -/
theorem power2C_eq_iff (x : ZMod q) (h : Fin 1024) :
    power2C x = h ↔ lowBase h.val ≤ x.val ∧ x.val < lowBase h.val + lowSize h.val := by
  constructor
  · rintro rfl
    exact power2_fibre x.val (ZMod.val_lt x)
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    change (x.val + 4095) / 8192 % 1024 = h.val
    have hb := (power2_back h.val (x.val - lowBase h.val) h.isLt (by omega)).2
    rwa [Nat.add_sub_cancel' h1] at hb

/-- The coefficients with high part `h`, numbered from `0` to `lowSize h − 1`. -/
def fibreEquiv (h : Fin 1024) : {x : ZMod q // power2C x = h} ≃ Fin (lowSize h.val) where
  toFun x := ⟨x.1.val - lowBase h.val, by
    have := (power2C_eq_iff x.1 h).1 x.2
    omega⟩
  invFun r := ⟨((lowBase h.val + r.val : ℕ) : ZMod q), by
    have hb := power2_back h.val r.val h.isLt r.isLt
    apply Fin.ext
    change (((lowBase h.val + r.val : ℕ) : ZMod q).val + 4095) / 8192 % 1024 = h.val
    rw [ZMod.val_natCast_of_lt hb.1]
    exact hb.2⟩
  left_inv x := by
    have := (power2C_eq_iff x.1 h).1 x.2
    apply Subtype.ext
    change ((lowBase h.val + (x.1.val - lowBase h.val) : ℕ) : ZMod q) = x.1
    rw [Nat.add_sub_cancel' this.1, ZMod.natCast_zmod_val]
  right_inv r := by
    have hb := power2_back h.val r.val h.isLt r.isLt
    apply Fin.ext
    change ((lowBase h.val + r.val : ℕ) : ZMod q).val - lowBase h.val = r.val
    rw [ZMod.val_natCast_of_lt hb.1]
    omega

/-- **The size of the fibre of a high part**: 4,097 for `h = 0`, 4,096 for `h = 1023`, 8,192
otherwise. -/
theorem card_power2C_fibre (h : Fin 1024) :
    Fintype.card {x : ZMod q // power2C x = h} = lowSize h.val := by
  rw [Fintype.card_congr (fibreEquiv h), Fintype.card_fin]

/-- **The exchange of low parts on one coefficient.** Of a coefficient `x` with high part `h`
and a drawn number `u`: the coefficient becomes `lowBase h` plus `u` modulo `lowSize h`, and
the drawn number keeps its quotient by `lowSize h` and takes the low part of `x` as its
remainder. -/
def swapLow (z : ZMod q × Fin lowDraws) : ZMod q × Fin lowDraws :=
  (recombine (power2C z.1) z.2,
    ⟨z.2.val / lowSize (power2C z.1).val * lowSize (power2C z.1).val +
        (z.1.val - lowBase (power2C z.1).val),
      swap_lt _ _ _ (lowSize_cases _) z.2.isLt (by
        have := power2_fibre z.1.val (ZMod.val_lt z.1)
        change z.1.val - lowBase ((z.1.val + 4095) / 8192 % 1024) <
          lowSize ((z.1.val + 4095) / 8192 % 1024)
        omega)⟩)

/-- The exchange keeps the high part. -/
theorem power2C_swapLow (z : ZMod q × Fin lowDraws) : power2C (swapLow z).1 = power2C z.1 :=
  power2C_recombine _ _

/-- **The exchange is its own inverse.** -/
theorem swapLow_swapLow (z : ZMod q × Fin lowDraws) : swapLow (swapLow z) = z := by
  obtain ⟨x, u⟩ := z
  have hp : power2C (swapLow (x, u)).1 = power2C x := power2C_swapLow _
  have hf : lowBase (power2C x).val ≤ x.val ∧
      x.val < lowBase (power2C x).val + lowSize (power2C x).val :=
    power2_fibre x.val (ZMod.val_lt x)
  have ha := swap_arith (lowSize (power2C x).val) (lowBase (power2C x).val) u.val x.val
    (lowSize_cases _) hf.1 hf.2
  refine Prod.ext ?_ (Fin.ext ?_)
  · apply ZMod.val_injective q
    change (recombine (power2C (swapLow (x, u)).1) (swapLow (x, u)).2).val = x.val
    rw [hp, val_recombine]
    exact ha.1
  · change (swapLow (x, u)).2.val / lowSize (power2C (swapLow (x, u)).1).val *
        lowSize (power2C (swapLow (x, u)).1).val +
          ((swapLow (x, u)).1.val - lowBase (power2C (swapLow (x, u)).1).val) = u.val
    rw [hp]
    change (u.val / lowSize (power2C x).val * lowSize (power2C x).val +
        (x.val - lowBase (power2C x).val)) / lowSize (power2C x).val *
          lowSize (power2C x).val +
        ((recombine (power2C x) u).val - lowBase (power2C x).val) = u.val
    rw [val_recombine]
    exact ha.2

/-! ## The vector -/

/-- The numbers drawn by the resampler: one below `lowDraws` for each of the 1,536
coefficients. -/
abbrev LowDraws : Type := Fin 6 → Fin 256 → Fin lowDraws

theorem coeffs_ofCoeffs (f : Fin 256 → ZMod q) : coeffs (ofCoeffs f) = f :=
  coeffs.apply_symm_apply f

theorem ofCoeffs_coeffs (r : R) : ofCoeffs (coeffs r) = r := coeffs.symm_apply_apply r

/-- The vector with the high parts `t1` and the low parts that the drawn numbers give. -/
def recombineV (t1 : Fin 6 → Fin 256 → Fin 1024) (u : LowDraws) : Vec 6 :=
  fun i => ofCoeffs fun j => recombine (t1 i j) (u i j)

/-- **The recombined vector gives the public key it was made from.** -/
theorem publicKeyOf_recombineV (rho : B32) (t1 : Fin 6 → Fin 256 → Fin 1024) (u : LowDraws) :
    publicKeyOf rho (recombineV t1 u) = (rho, t1) := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change power2C (coeffs (ofCoeffs fun j => recombine (t1 i j) (u i j)) j) = t1 i j
  rw [coeffs_ofCoeffs]
  exact power2C_recombine _ _

/-- The exchange of low parts on every coefficient of a vector and a table of drawn numbers. -/
def swapV (z : Vec 6 × LowDraws) : Vec 6 × LowDraws :=
  (fun i => ofCoeffs fun j => (swapLow (coeffs (z.1 i) j, z.2 i j)).1,
    fun i j => (swapLow (coeffs (z.1 i) j, z.2 i j)).2)

theorem swapV_coeff (z : Vec 6 × LowDraws) (i : Fin 6) (j : Fin 256) :
    (coeffs ((swapV z).1 i) j, (swapV z).2 i j) = swapLow (coeffs (z.1 i) j, z.2 i j) := by
  change (coeffs (ofCoeffs fun j => (swapLow (coeffs (z.1 i) j, z.2 i j)).1) j, _) = _
  rw [coeffs_ofCoeffs]
  rfl

/-- **The exchange on vectors is its own inverse**, so it is a bijection. -/
theorem swapV_swapV (z : Vec 6 × LowDraws) : swapV (swapV z) = z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · change (ofCoeffs fun j =>
      (swapLow (coeffs ((swapV z).1 i) j, (swapV z).2 i j)).1) = z.1 i
    simp only [swapV_coeff, swapLow_swapLow]
    exact ofCoeffs_coeffs _
  · change (swapLow (coeffs ((swapV z).1 i) j, (swapV z).2 i j)).2 = z.2 i j
    rw [swapV_coeff, swapLow_swapLow]

theorem swapV_bijective : Function.Bijective swapV :=
  (show Function.Involutive swapV from swapV_swapV).bijective

/-- The vector of the exchange is the vector recombined from the high parts of the public
key. -/
theorem swapV_fst (rho : B32) (t : Vec 6) (u : LowDraws) :
    (swapV (t, u)).1 = recombineV (publicKeyOf rho t).2 u := rfl

/-! ## The program and its law -/

/-- **The resampler of the model, as a program.** From a public key it draws one number below
`lowDraws = 4097 · 8192` for each of the 1,536 coefficients and returns the seed of the public
key and the vector whose coefficient is the least coefficient with the high part of the public
key, plus the drawn number modulo the size of the fibre of that high part. -/
def engineResample (pk : PK) : ProbComp (B32 × Vec 6) := do
  let u ← ($ᵗ LowDraws : ProbComp LowDraws)
  pure (pk.1, recombineV pk.2 u)

/-- The pair of the law for the vector of the exchange. -/
theorem resample_pair (rho : B32) (t : Vec 6) (u : LowDraws) :
    (publicKeyOf rho t, ((publicKeyOf rho t).1, recombineV (publicKeyOf rho t).2 u)) =
      (fun w : Vec 6 × LowDraws => (publicKeyOf rho w.1, (rho, w.1))) (swapV (t, u)) := by
  change _ = (publicKeyOf rho (swapV (t, u)).1, (rho, (swapV (t, u)).1))
  rw [swapV_fst rho t u, publicKeyOf_recombineV]
  rfl

/-- **The law of the resampler**, for any uniform sampler of the vectors. For a uniform seed and
a uniform vector, the public key together with the pair that `engineResample` draws from it is
distributed as the public key together with the seed and the vector it was formed from. -/
theorem engineResample_law (inst : SampleableType (Vec 6)) :
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← (@uniformSample (Vec 6) inst : ProbComp (Vec 6))
      let r ← engineResample (publicKeyOf rho t)
      pure (publicKeyOf rho t, r) : ProbComp (PK × (B32 × Vec 6))) =ᵈ
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← (@uniformSample (Vec 6) inst : ProbComp (Vec 6))
      pure (publicKeyOf rho t, (rho, t)) : ProbComp (PK × (B32 × Vec 6))) := by
  let _ := inst
  refine EvalDistEq.bind_right _ fun rho => ?_
  have h1 : (do
      let t ← ($ᵗ (Vec 6) : ProbComp (Vec 6))
      let r ← engineResample (publicKeyOf rho t)
      pure (publicKeyOf rho t, r) : ProbComp (PK × (B32 × Vec 6))) =
      (fun w : Vec 6 × LowDraws => (publicKeyOf rho w.1, (rho, w.1))) <$>
        (swapV <$> ($ᵗ (Vec 6 × LowDraws) : ProbComp (Vec 6 × LowDraws))) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [engineResample, bind_assoc, pure_bind, map_bind, map_pure, resample_pair]
  have h2 : (fun w : Vec 6 × LowDraws => (publicKeyOf rho w.1, (rho, w.1))) <$>
        (swapV <$> ($ᵗ (Vec 6 × LowDraws) : ProbComp (Vec 6 × LowDraws))) =ᵈ
      (fun w : Vec 6 × LowDraws => (publicKeyOf rho w.1, (rho, w.1))) <$>
        ($ᵗ (Vec 6 × LowDraws) : ProbComp (Vec 6 × LowDraws)) :=
    EvalDistEq.map_congr _
      (SampleableType.map_uniformSample_evalDistEq_of_bijective swapV_bijective)
  have h3 : (fun w : Vec 6 × LowDraws => (publicKeyOf rho w.1, (rho, w.1))) <$>
        ($ᵗ (Vec 6 × LowDraws) : ProbComp (Vec 6 × LowDraws)) =
      (do
        let t ← ($ᵗ (Vec 6) : ProbComp (Vec 6))
        let _ ← ($ᵗ LowDraws : ProbComp LowDraws)
        pure (publicKeyOf rho t, (rho, t)) : ProbComp (PK × (B32 × Vec 6))) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  exact EvalDistEq.bind_right _ fun t => OracleComp.EvalDistEq.bind_const _ _

variable (P : EngineParams)

/-- **The resampler of the second model**: the program `engineResample`, with its law. It is
not defined by choice. -/
def engineResampler2 : KeyResampler (engineModel2 P) where
  resample := engineResample
  law := engineResample_law (engineModel2 P).sampRk

/-- **The resampler of the first model**: the same program. The two models have the same
public key and the same vectors. -/
def engineResampler : KeyResampler (engineModel P) where
  resample := engineResample
  law := engineResample_law (engineModel P).sampRk

/-! ## The bound of the target with the resampler as a program -/

/-- **The bound of the main theorem for the second model, with the resampler given as a
program.** It is `engine2_target` at `engineResampler2 P`, so no resampler is left as a
hypothesis and none is defined by choice. The resampler keeps the seed of the public key and,
for each of the 1,536 coefficients, draws one number below `4097 · 8192` and returns the least
coefficient with the high part that the public key holds, plus the drawn number modulo the
size of the fibre of that high part (4,097, 8,192 or 4,096), which is a uniform draw among the
coefficients with that high part. It stands inside the forger of ML-DSA (`keyOnlyForger`) and
inside the last distinguisher of the bound (`keyDistinguisher`); beyond the forger
`stepAForger` that they run, the two do the work of that program and of forming or verifying
one public key. The hypotheses left are: `negl ≠ ⊤`; the law of the short challenges at `9·qS`
slot sessions; and the adversary within `qH`, `nC`, `qS` and `qRO`. The summands are those of
`engine2_target`, in the same order. -/
theorem engine2_target_program (negl : ℝ≥0∞) (hnegl : negl ≠ ⊤) (qH nC qS qRO : ℕ)
    (hshort : ShortLaw (engineHash2 P) (engineTerms engineEps negl) shortB
      (slotSessions (engineModel2 P) qS))
    (A : Adversary (engineModel2 P)) (hA : A.Bounded qH nC qS qRO) :
    realAdvantage (engineModel2 P) A ≤
      ((((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) ^ 2 +
            7 * nC * ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) + (nC : ℝ≥0∞) ^ 2) / 2 ^ 256 +
          nC * ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess (engineModel2 P)) +
      nC * ((((9 * qS : ℕ) : ℝ≥0∞) * (engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) /
                (modulusQ : ℝ≥0∞) ^ rkCoeffs +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) *
                ((9 * qS : ℕ) : ℝ≥0∞) ^ 2 *
                (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) * (9 * qS : ℕ) /
                2 ^ chalSeedBits +
              (3 * ((9 * qS : ℕ) : ℝ≥0∞) * (engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) +
                  (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) +
                    (9 * qS : ℕ)) ^ 2) / 2 ^ cmtHashBits +
              ((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512) +
          ((9 * qS : ℕ) : ℝ≥0∞) * ((3 * gridM - 2) / (gridM - 1)) *
            (maskMLWEAdvantage (engineModel2 P)
                (asmMaskDist (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              respMLWEAdvantage (engineModel2 P)
                (respDist8 (engineHash2 P) (engineRej2 P) engineCoin shortB
                  (toIdeal (engineModel2 P) nC qS
                    (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A) qS) +
              2 * engineEps / (1 - engineEps)) +
          negl +
        (1 + 2 * engineEps / (1 - engineEps)) ^ (9 * qS) *
          (keyOnlyAdvantage (engineModel2 P)
              (keyOnlyForger (engineResampler2 P)
                (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))) +
            pieceMLWEAdvantage (engineModel2 P)
              (honestDistinguisher (paperSim (engineHash2 P) (engineRej2 P) engineCoin)
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A)) +
            pieceMLWEAdvantage (engineModel2 P)
              (keyDistinguisher (engineResampler2 P)
                (stepAForger (engineHash2 P) (engineRej2 P) engineCoin
                (toIdeal (engineModel2 P) nC qS
                  (qRO + honestSchemeCost (engineModel2 P) engineCost nC qS) A))))) +
      nC * ((1 + 2 * engineEps / (1 - engineEps)) ^ (9 * qS) *
        (((engineQROi2 P qS (engineQROm2 P nC qS qRO) : ℕ) : ℝ≥0∞) / 2 ^ 512)) :=
  engine2_target P (engineResampler2 P) negl hnegl qH nC qS qRO hshort A hA

end Group101Proof.Engine
