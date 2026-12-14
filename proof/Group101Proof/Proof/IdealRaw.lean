import Group101Proof.Proof.MeterGone

/-!
# The ideal game of the reduction is the ideal game without the meters

`Proof/Plan.md`, section 10, step 2. `rawIdeal S A nC` is the adversary of the ideal game
whose two stages are those of `toIdeal` without the meters. Under `HashCostBound S c`, for an
adversary within its budgets and the ceiling of the statement, the ideal game played by
`toIdeal` is, as a program, the ideal game played by `rawIdeal` (`idealGame_toIdeal_eq`), so
the two advantages are equal (`idealAdvantage_toIdeal_eq`). What remains of the step of the
ceremony can therefore be shown for the program without meters (`ceremonyStep_of_rawIdeal`,
a reduction: its hypothesis is the inequality that `Proof/CeremonyProven.lean` proves,
`rhoGuess_le_rawIdeal`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The reduction without its meters.** -/
def rawIdeal (A : Adversary S) (nC : ℕ) : IdealAdversary S where
  honest := A.honest
  St := RedSt S
  choose := chooseRaw S A nC
  main st th _ := mainRaw S A st th

/-- **The ideal game of the reduction is the ideal game of the reduction without its
meters**, as a program. -/
theorem idealGame_toIdeal_eq {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    idealGame S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) =
      idealGame S (rawIdeal S A nC) := by
  unfold idealGame idealKeyGen
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun rho => ?_
  rw [toIdeal_choose_eq S hc A hA rho]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
  obtain ⟨t, st⟩ := z
  refine bind_congr fun piece => ?_
  have hreach : RedReach S c nC qS qRO st := chooseRaw_reach S hc A hA rho (t, st) hz
  simp only [toIdeal_main_eq S hc A st hreach]
  rfl

/-- **The two advantages are equal.** -/
theorem idealAdvantage_toIdeal_eq {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    idealAdvantage S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) =
      idealAdvantage S (rawIdeal S A nC) := by
  unfold idealAdvantage
  rw [idealGame_toIdeal_eq S hc A hA]

/-- **The step of the ceremony, from the inequality for the reduction without its meters.**
If the game after the five hops is won no more often than the ideal game against the
reduction without its meters, for every adversary within its budgets, then the step of the
ceremony holds for `toIdeal` with the ceilings of the statement. The hypothesis is the one
inequality that this file does not prove (`Proof/CeremonyProven.lean` does,
`rhoGuess_le_rawIdeal`); it no longer mentions a meter, a ceiling or a bound on the
hash queries of the scheme's algorithms. -/
theorem ceremonyStep_of_rawIdeal (R₀ : Reductions S) (c : HashCost) (qH nC qS qRO qROi : ℕ)
    (hlast : ∀ A : Adversary S, A.Bounded qH nC qS qRO →
      prEvent (rhoGuess S A nC) ≤ idealAdvantage S (rawIdeal S A nC)) :
    ceremonyStep S { R₀ with toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) }
      c qH nC qS qRO qROi :=
  ceremonyStep_of_rhoGuess S R₀ c qH nC qS qRO qROi fun hc _ A hA => by
    rw [idealAdvantage_toIdeal_eq S hc A hA]
    exact hlast A hA

end Group101Proof
