import Group101Proof.Engine.Hash

/-!
# The sizes that the random-oracle terms use, for the model

`Engine/Plan.md`, section 2, file 6. `entropyLaw_engine P : EntropyLaw (engineHash P)`:

* `rk_guess`: a vector of the model is one of `q^1536`, so a uniform one is a given one with
  probability `1 / q^1536`;
* `mu_guess`: the message hash reads all 64 bytes of an answer, so a uniform answer is a
  given value with probability at most `1 / 2^512`;
* `high_guess`: a count. On one coefficient, the residues with a given high part differ from
  `2γ2` times that high part by at most `γ2` in centred absolute value (`highC_fiber`), so
  they are at most `2γ2 + 1 = 523777` (the value 0 has exactly that many, the fifteen others
  one fewer). The 1,536 coefficients of a vector are independent, so the vectors with a given
  high part are at most `523777^1536` (`card_highV_fiber_le`).

The count is proven here from the definition of the high part in `Engine/Arith.lean`. The
library's lemma of the same content (`MLDSA.Primitives.natCard_highBits_fiber_le`) is stated
for abstract primitives under laws, and the library's concrete rounding module has no
compiled object in this copy, so it is not used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-- `q` is zero modulo `q`. -/
theorem q_cast_zero : ((8380417 : ℤ) : ZMod q) = 0 := by
  have h := ZMod.natCast_self q
  exact_mod_cast h

/-- An integer of absolute value at most `γ2` is its own centred representative. -/
theorem valMinAbs_small (r : ℤ) (h1 : -261888 ≤ r) (h2 : r ≤ 261888) :
    ((r : ℤ) : ZMod q).valMinAbs = r := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  rw [Set.mem_Ioc]
  constructor
  · have : ((q : ℕ) : ℤ) = 8380417 := rfl
    omega
  · have : ((q : ℕ) : ℤ) = 8380417 := rfl
    omega

/-- **The fibre of the high part, on one coefficient.** A coefficient with high part `h`
differs from `2γ2·h` by at most `γ2` in centred absolute value. -/
theorem highC_fiber (x : ZMod q) (h : Fin 16) (hx : highC x = h) :
    (x - ((523776 * h.val : ℕ) : ZMod q)).valMinAbs ∈ Finset.Icc (-261888 : ℤ) 261888 := by
  have hv : x.val < 8380417 := ZMod.val_lt x
  have hh : ((x.val + 261887) / 523776) % 16 = h.val := by rw [← hx]; rfl
  have hxc : ((x.val : ℤ) : ZMod q) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Finset.mem_Icc]
  by_cases hm : (x.val + 261887) / 523776 = 16
  · have h0 : h.val = 0 := by omega
    have e : x - ((523776 * h.val : ℕ) : ZMod q) = (((x.val : ℤ) - 8380417 : ℤ) : ZMod q) := by
      rw [h0, Int.cast_sub, hxc, q_cast_zero]
      simp
    rw [e, valMinAbs_small _ (by omega) (by omega)]
    omega
  · have e : x - ((523776 * h.val : ℕ) : ZMod q) =
        (((x.val : ℤ) - 523776 * (h.val : ℤ) : ℤ) : ZMod q) := by
      rw [Int.cast_sub, hxc]
      push_cast
      rfl
    rw [e, valMinAbs_small _ (by omega) (by omega)]
    omega

/-- The candidates for the difference of a coefficient from `2γ2` times its high part. -/
abbrev LowRange : Type := Finset.Icc (-261888 : ℤ) 261888

theorem card_LowRange : Fintype.card LowRange = 523777 := by
  rw [Fintype.card_coe, Int.card_Icc]
  norm_num

/-- **The vectors with a given high part are at most `(2γ2 + 1)^1536`.** -/
theorem card_highV_fiber_le (hi : HighVec 6) :
    Fintype.card {u : Vec 6 // highV u = hi} ≤ 523777 ^ 1536 := by
  let f : {u : Vec 6 // highV u = hi} → (Fin 6 → Fin 256 → LowRange) := fun u i j =>
    ⟨(coeffs (u.1 i) j - ((523776 * (hi i j).val : ℕ) : ZMod q)).valMinAbs,
      highC_fiber _ _ (congrFun (congrFun u.2 i) j)⟩
  have hf : Function.Injective f := by
    intro u u' h
    refine Subtype.ext (funext fun i => coeffs.injective (funext fun j => ?_))
    have h1 := congrArg Subtype.val (congrFun (congrFun h i) j)
    exact sub_left_injective (ZMod.valMinAbs_inj.1 h1)
  refine (Fintype.card_le_of_injective f hf).trans (le_of_eq ?_)
  rw [Fintype.card_pi_const, Fintype.card_pi_const, card_LowRange, ← pow_mul]

/-- A uniform vector is a given one with probability `1 / q^1536`. -/
theorem vec6_guess (x : Vec 6) :
    Pr{let u ← ($ᵗ (Vec 6) : ProbComp (Vec 6))}[u = x] = ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ := by
  have h1 : rkCoeffs = 1536 := rfl
  have h2 : modulusQ = q := rfl
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_Vec6, h1, h2, Nat.cast_pow]

/-- The number of the bound, as a quotient of two natural numbers. -/
theorem high_bound_eq : (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs =
    ((523777 ^ 1536 : ℕ) : ℝ≥0∞) / ((q ^ 1536 : ℕ) : ℝ≥0∞) := by
  have h1 : rkCoeffs = 1536 := rfl
  have h2 : modulusQ = q := rfl
  have h3 : 2 * gamma2 + 1 = 523777 := rfl
  rw [h1, h2, h3, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow,
    ENNReal.inv_pow]

/-- **The high part of a uniform vector is a given value with probability at most
`((2γ2 + 1)/q)^1536`.** -/
theorem highV_guess (hi : HighVec 6) :
    Pr{let u ← ($ᵗ (Vec 6) : ProbComp (Vec 6))}[highV u = hi] ≤
      (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  rw [SampleableType.prEvent_uniformSample, card_Vec6, high_bound_eq]
  have hc : (Finset.univ.filter fun u : Vec 6 => highV u = hi).card ≤ 523777 ^ 1536 := by
    rw [← Fintype.card_subtype]
    exact card_highV_fiber_le hi
  exact ENNReal.div_le_div_right (by exact_mod_cast hc) _

/-- A uniform answer is read as a given value of the message hash with probability at most
`1 / 2^512`. -/
theorem muVal_guess (t : List UInt8) (m : B64) :
    Pr{let u ← ($ᵗ B64 : ProbComp B64)}[muVal t u = some m] ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ :=
  le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => eq_of_muVal t u m hu) (b64_guess m).le

variable (P : EngineParams)

/-- **The sizes hold for the model.** -/
theorem entropyLaw_engine : EntropyLaw (engineHash P) where
  rk_guess := fun x => (vec6_guess x).le
  high_guess := fun hi => highV_guess hi
  mu_guess := fun t m => muVal_guess t m

end Group101Proof.Engine
