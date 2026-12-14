import Group101Proof.Final.Assemble
import Group101Proof.Final.HonestHop
import Group101Proof.Final.KeyHop

/-!
# The final step for the named programs

`lemmaFinalStep` of the statement, proven for the programs of this folder. The proposition
carries two hypotheses as its premises, each of which is needed (`Final/Plan.md`, section 1):

* `SimTransfersUpTo sim F qS qRO delta`: the simulator is faithful to the game's oracle, for
  the forgers `F`, up to the term `delta`, for the adversaries within the budgets `qS` and
  `qRO`;
* `KeygenLaw S`: the law of key generation holds against the oracle.

The theorems also take a `KeyResampler S`, a way to draw a full vector from a public key. That
is no hypothesis on the scheme: `Final/Resample.lean` builds one for every scheme.

The programs are `finalReductions sim F K R₀`. `F` is given with the simulator; the three other
programs of the final step are built from `sim`, `F` and the resampler `K`. The programs of the
other steps are taken from `R₀` unchanged.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The programs of the final step.** The forger of the uniform-key game is `F`. The first
Module-LWE distinguisher runs the simulated game on the vector it is given. The second resamples
a pair from the public key of the vector it is given and runs `F`. The forger of ML-DSA
resamples a pair from the public key it is given and runs `F`. -/
def finalReductions (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) : Reductions S :=
  { R₀ with
    toKeyOnly := fun A => keyOnlyForger K (F A)
    toUniformKey := F
    toMLWEHonest := honestDistinguisher sim
    toMLWEKey := fun A => keyDistinguisher K (F A) }

/-- **The first half, for the named programs**: `lemmaFinalStepUniform`, whose one premise is
the hypothesis on the simulator, for the forgers `F`, at the budgets and the term given. -/
theorem lemmaFinalStepUniform_final (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞) :
    lemmaFinalStepUniform S sim (finalReductions sim F K R₀) qS qRO delta :=
  lemmaFinalStepUniform_of_simTransfers sim _ rfl qS qRO delta

/-- **The second half, for the named programs**: `uniformKeyStep`, whose one premise is the law
of key generation. -/
theorem uniformKeyStep_final (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) :
    uniformKeyStep S (finalReductions sim F K R₀) :=
  uniformKeyStep_of K _ rfl rfl

/-- **The final step, for the named programs.** `lemmaFinalStep` holds for every scheme with a
resampler, every simulator, every family of forgers `F`, all budgets and every term. Spelled
out with its two premises: if the simulator is faithful to the game's oracle for `F` up to
`delta`, for the adversaries within the budgets, and the law of key generation holds, then for
such an adversary a forgery in the simulated game is at most as likely as a forgery of ML-DSA
by a forger that is given the public key only, plus the Module-LWE advantage for a key piece,
twice, plus `delta`. -/
theorem lemmaFinalStep_final (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞) :
    lemmaFinalStep S sim (finalReductions sim F K R₀) qS qRO delta :=
  lemmaFinalStep_of_halves S sim _ qS qRO delta
    (lemmaFinalStepUniform_final sim F K R₀ qS qRO delta) (uniformKeyStep_final sim F K R₀)

/-- **The bound of the final step from `Laws S`.** `Laws S` and a key generation that makes no
hash query give the law of key generation; so with a resampler and a simulator faithful to the
game's oracle up to `delta`, for the adversaries within the budgets, the bound of the final
step holds for every such adversary. The conclusion is that of `lemmaFinalStep` with its two
premises discharged. -/
theorem lemmaFinalStep_of_laws (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞)
    (hsim : Statement.SimTransfersUpTo sim F qS qRO delta) (L : Laws S)
    (kg : ProbComp (S.PK × S.LSK))
    (hkg : S.mldsa.keygen = (liftM kg : SchemeComp S (S.PK × S.LSK))) :
    ∀ A : IdealAdversary S, A.Bounded qS qRO →
      simAdvantage S sim A ≤ (finalReductions sim F K R₀).finalTerms A + delta :=
  lemmaFinalStep_final sim F K R₀ qS qRO delta hsim (keygenLaw_of_lift L kg hkg)

end Group101Proof
