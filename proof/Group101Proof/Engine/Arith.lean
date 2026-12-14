import Group101Proof.Sim.ShapeWitness
import LatticeCrypto.MLDSA.Arithmetic

/-!
# The arithmetic of the model of the engine

`Engine/Plan.md`, section 2, file 1. The ring of ML-DSA is the library's `MLDSA.Rq`, the
polynomials modulo `q = 8380417` of degree below 256 with multiplication modulo `X^256 + 1`.
It is taken here under one name `R` that carries one ring structure, the commutative ring the
library proves, so that the algebra of matrices and vectors has one addition to speak of.

The rounding functions of FIPS 204 are written on one coefficient, in exact arithmetic on the
representative between `0` and `q - 1`:

* `highC`, the high part (FIPS 204, Algorithm 37 through Algorithm 36): with `γ2 = 261888`,
  the number `m = ⌊(r + γ2 - 1) / 2γ2⌋` is the quotient of `r` less its centred remainder by
  `2γ2`; it lies between 0 and 16, and 16 is read as 0, as the standard says.
* `lowC`, the low part: `r` less `2γ2` times the high part, modulo `q`.
* `useHintC` (Algorithm 40) and `power2C` (Algorithm 35, the high part with 13 bits dropped).

Nothing in this file is a theorem about security. The definitions are transcribed from the
standard by hand; `Engine/Plan.md`, section 6, says what that leaves open.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-- The modulus of ML-DSA. It is the library's `MLDSA.modulus` and the statement's
`modulusQ`. -/
abbrev q : ℕ := 8380417

theorem q_eq_modulus : q = MLDSA.modulus := rfl

theorem q_eq_modulusQ : q = modulusQ := rfl

instance : NeZero q := ⟨by decide⟩

/-- The ring of ML-DSA: the library's `MLDSA.Rq` under a name of its own, so that it carries
exactly one ring structure. -/
def R : Type := MLDSA.Rq

/-- The commutative ring structure the library proves for `MLDSA.Rq`
(`LatticeCrypto.vectorNegacyclicRing_instCommRing`). -/
noncomputable instance : CommRing R :=
  LatticeCrypto.vectorNegacyclicRing_instCommRing MLDSA.Coeff MLDSA.ringDegree

instance : DecidableEq R := inferInstanceAs (DecidableEq MLDSA.Rq)

instance : SampleableType R := inferInstanceAs (SampleableType MLDSA.Rq)

instance : Fintype R := inferInstanceAs (Fintype MLDSA.Rq)

/-- The 256 coefficients of a polynomial, and back. -/
def coeffs : R ≃ (Fin 256 → ZMod q) := MLDSA.polyBackend.equivPi

/-- The coefficients of a sum are the sums of the coefficients. -/
theorem coeffs_add_apply (f g : R) (i : Fin 256) : coeffs (f + g) i = coeffs f i + coeffs g i :=
  MLDSA.coeffRing.coeff_add (f : MLDSA.Rq) g i

theorem coeffs_add (f g : R) : coeffs (f + g) = coeffs f + coeffs g :=
  funext fun i => coeffs_add_apply f g i

/-- The ring has `q^256` elements. -/
theorem card_R : Fintype.card R = q ^ 256 := by
  rw [Fintype.card_congr coeffs]
  simp

/-- Vectors of `k` polynomials. At `k = 6` they are the commitments and the partial public
keys, at `k = 5` the first part of a secret or of a response. -/
abbrev Vec (k : ℕ) : Type := Fin k → R

/-- The vectors of 6 polynomials are `q^1536`. -/
theorem card_Vec6 : Fintype.card (Vec 6) = q ^ 1536 := by
  rw [Fintype.card_pi_const, card_R, ← pow_mul]

/-! ## Rounding, on one coefficient -/

/-- The high part of a coefficient for `γ2 = 261888`: FIPS 204, `HighBits`. -/
def highC (x : ZMod q) : Fin 16 :=
  ⟨((x.val + 261887) / 523776) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The low part of a coefficient: FIPS 204, `LowBits`, as a residue. -/
def lowC (x : ZMod q) : ZMod q := x - ((523776 * (highC x).val : ℕ) : ZMod q)

/-- The centred absolute value of a coefficient. -/
def cabs (x : ZMod q) : ℕ := x.valMinAbs.natAbs

/-- The high part corrected by one bit of hint: FIPS 204, `UseHint`. -/
def useHintC (h : Bool) (x : ZMod q) : Fin 16 :=
  if h then (if 0 < (lowC x).valMinAbs then highC x + 1 else highC x - 1) else highC x

/-- The high part of a coefficient with 13 bits dropped: FIPS 204, `Power2Round`. -/
def power2C (x : ZMod q) : Fin 1024 :=
  ⟨((x.val + 4095) / 8192) % 1024, Nat.mod_lt _ (by norm_num)⟩

/-! ## The same on vectors -/

/-- The high parts of a vector: 16 values for each of the `256 k` coefficients. -/
abbrev HighVec (k : ℕ) : Type := Fin k → Fin 256 → Fin 16

/-- The high part of a vector. -/
def highV {k : ℕ} (w : Vec k) : HighVec k := fun i j => highC (coeffs (w i) j)

/-- Whether every coefficient of a vector is below `b` in centred absolute value. -/
def normLt {k : ℕ} (v : Vec k) (b : ℕ) : Bool :=
  decide (∀ i j, cabs (coeffs (v i) j) < b)

/-- A polynomial from its coefficients. -/
def ofCoeffs (f : Fin 256 → ZMod q) : R := coeffs.symm f

/-- A vector with every coefficient mapped. -/
def mapV {k : ℕ} (f : ZMod q → ZMod q) (v : Vec k) : Vec k :=
  fun i => ofCoeffs fun j => f (coeffs (v i) j)

end Group101Proof.Engine
