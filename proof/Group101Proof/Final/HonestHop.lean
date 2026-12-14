import Group101Proof.Final.Runtime
import VCVio.EvalDist.Monad.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# The honest partial public key becomes a uniform vector, and the uniform vector is the sum

The first half of the final step, up to the place where the simulator's oracle meets the game's
oracle (`Final/Plan.md`, hops S1 to S4; the paper's Appendix G, Game 12).

The simulated game is cut into the run of the adversary's first stage (`chooseRun`) and what
follows it (`simEnd`). With these:

* `simAdvantage_eq_real`: the piece may be drawn before the first stage;
* `simAdvantage_le_uniform`: replacing the honest partial public key by a uniform vector costs
  the Module-LWE advantage of `honestDistinguisher`, a program that makes no hash query;
* `simUniformGame_eq_simSumGame`: a uniform honest vector added to the adversary's two vectors
  is a uniform sum from which the adversary's two vectors are subtracted. The adversary's
  vectors are fixed before the honest one is drawn, and that is all the argument uses;
* `simTransfersUpTo_of_exact`, `simTransfersUpTo_mono_term`: the exact form of the hypothesis
  on the simulator gives the form with a term, and a larger term meets it too;
* `lemmaFinalStepUniform_of_simTransfers`: the first half of the final step, for the named
  programs. The proposition carries its one hypothesis, `SimTransfersUpTo` on the simulator.

No property of the scheme is used in this file.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-! ## The simulated game in two parts

The parts themselves (`chooseRun`, `simTail`, `simEnd`, `keySum`, `otherSum`, `simGivenSum`,
`simSumGame`) and the hypothesis `SimTransfersUpTo`, with its exact form `SimTransfers`, are
definitions of the statement (`Statement/Target.lean`), so that the propositions there can
name the hypothesis. -/

/-- **The simulated game for a given seed and a given honest partial public key.** Everything
of `simGame` but the draw of the seed and of the piece. -/
def simGivenKey (sim : SignSimulator S) (A : IdealAdversary S) (rho : B32) (th : S.Rk) :
    ProbComp Bool :=
  chooseRun sim A rho >>= fun z => simEnd sim A rho z th (S.publicKey rho (keySum A z.1.1 th))

/-- The simulated game of the statement, written with the two parts. -/
theorem simGame_eq (sim : SignSimulator S) (A : IdealAdversary S) :
    simGame S sim A = (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let z ← chooseRun sim A rho
      let piece ← S.dealerPiece
      simEnd sim A rho z (S.partialKey rho piece)
        (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))) := by
  unfold simGame chooseRun simEnd simTail keySum
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

/-- **The piece may be drawn before the adversary's first stage.** The first stage does not read
the piece, so the two draws commute (hop S1). -/
theorem simAdvantage_eq_real (sim : SignSimulator S) (A : IdealAdversary S) :
    simAdvantage S sim A =
      Pr{let rho ← ($ᵗ B32 : ProbComp B32)
         let piece ← S.dealerPiece
         let b ← simGivenKey sim A rho (S.partialKey rho piece)}[b = true] := by
  unfold simAdvantage
  rw [simGame_eq]
  simp only [← map_bind]
  refine prEvent_bind_congr _ _ _ _ _ fun rho => ?_
  unfold simGivenKey
  simp only [map_bind]
  exact prEvent_bind_bind_swap _ _ _

/-! ## The Module-LWE step for the honest partial public key -/

/-- **The distinguisher of the first Module-LWE step** (the paper's Game 12). Given a seed and a
vector, it runs the whole simulated game with that vector as the honest partial public key and
says whether the adversary won. It only samples: every hash query of the adversary is answered
by the simulator, so the program makes no query to the hash functions of the scheme. -/
def honestDistinguisher (sim : SignSimulator S) (A : IdealAdversary S) :
    B32 → S.Rk → SchemeComp S Bool :=
  fun rho th => liftM (simGivenKey sim A rho th)

/-- In the world of the dealer's piece the distinguisher plays the simulated game. -/
theorem pieceMLWEGame_honest_true (sim : SignSimulator S) (A : IdealAdversary S) :
    (schemeRuntime S).evalDist (pieceMLWEGame S (honestDistinguisher sim A) true) {true} =
      simAdvantage S sim A := by
  rw [simAdvantage_eq_real, schemeRuntime_evalDist_true]
  unfold pieceMLWEGame honestDistinguisher
  simp only [↓reduceIte, run'_lift_bind, run'_lift]
  simp

/-- **The simulated game with a uniform honest partial public key.** -/
def simUniformGame (sim : SignSimulator S) (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let u ← ($ᵗ S.Rk : ProbComp S.Rk)
  simGivenKey sim A rho u

/-- In the uniform world the distinguisher plays the simulated game with a uniform honest
partial public key. -/
theorem pieceMLWEGame_honest_false (sim : SignSimulator S) (A : IdealAdversary S) :
    (schemeRuntime S).evalDist (pieceMLWEGame S (honestDistinguisher sim A) false) {true} =
      Pr{let b ← simUniformGame sim A}[b = true] := by
  rw [schemeRuntime_evalDist_true]
  unfold pieceMLWEGame honestDistinguisher simUniformGame
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]

/-- **The honest partial public key becomes uniform** (hop S2). For every scheme, simulator and
adversary: the advantage in the simulated game is at most the probability of a win with a
uniform honest partial public key, plus the Module-LWE advantage for a key piece of
`honestDistinguisher`. -/
theorem simAdvantage_le_uniform (sim : SignSimulator S) (A : IdealAdversary S) :
    simAdvantage S sim A ≤
      Pr{let b ← simUniformGame sim A}[b = true] +
        pieceMLWEAdvantage S (honestDistinguisher sim A) := by
  rw [← pieceMLWEGame_honest_true, ← pieceMLWEGame_honest_false]
  exact le_add_distinguishAdvantage S _

/-! ## The uniform vector is the sum -/

/-- The vector of the public key is the honest partial public key plus the adversary's sum. -/
theorem keySum_eq (A : IdealAdversary S) (t : Party → S.Rk) (th : S.Rk) :
    keySum A t th = th + otherSum A t := by
  unfold otherSum keySum
  generalize A.honest = h
  fin_cases h <;> simp [Function.update] <;> abel

/-- Adding a fixed vector to a uniform vector gives a uniform vector. -/
theorem prEvent_uniform_add {β : Type} (o : S.Rk) (f : S.Rk → ProbComp β) (p : β → Prop) :
    Pr{let y ← ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => f (u + o)}[p y] =
      Pr{let y ← ($ᵗ S.Rk : ProbComp S.Rk) >>= f}[p y] := by
  let _ : MeasurableSpace S.Rk := ⊤
  have h := evalDist_bind_bijective_of_uniform ($ᵗ S.Rk : ProbComp S.Rk)
    (SampleableType.evalDist_selectElem_eq_uniform) (fun u => u + o)
    (AddGroup.addRight_bijective o) (fun x => p <$> f x)
  simp only [prEvent_def, map_bind]
  exact congrArg (fun μ => μ {True}) h

/-- **The uniform vector is the sum** (hop S3). A uniform honest partial public key, added to
two vectors that were fixed before it was drawn, is a uniform sum; so the game with a uniform
honest vector is the game with a uniform sum. The adversary's two vectors may be any vectors. -/
theorem simUniformGame_eq_simSumGame (sim : SignSimulator S) (A : IdealAdversary S) :
    Pr{let b ← simUniformGame sim A}[b = true] = Pr{let b ← simSumGame sim A}[b = true] := by
  unfold simUniformGame simSumGame
  refine prEvent_bind_congr _ _ _ _ _ fun rho => ?_
  unfold simGivenKey simGivenSum
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  conv_rhs => rw [prEvent_bind_bind_swap]
  simp only [← map_bind]
  refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
  have h := prEvent_uniform_add (otherSum A z.1.1)
    (fun t => simEnd sim A rho z (t - otherSum A z.1.1) (S.publicKey rho t)) (· = true)
  simp only [add_sub_cancel_right] at h
  simp only [keySum_eq]
  exact h

/-- **Up to one Module-LWE step, the simulated game is the simulated game on a uniform key**
(hops S1 to S3). For every scheme, simulator and adversary. -/
theorem simAdvantage_le_simSumGame (sim : SignSimulator S) (A : IdealAdversary S) :
    simAdvantage S sim A ≤
      Pr{let b ← simSumGame sim A}[b = true] +
        pieceMLWEAdvantage S (honestDistinguisher sim A) := by
  rw [← simUniformGame_eq_simSumGame]
  exact simAdvantage_le_uniform sim A

/-! ## From the simulator's oracle to the game's oracle -/

/-- **The pointwise form implies it.** If for every seed and every vector the simulated game on
that key is won no more often than `F A` forges under that key with the game's oracle, the
simulator is faithful. -/
theorem simTransfers_of_pointwise (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (h : ∀ (A : IdealAdversary S) (rho : B32) (t : S.Rk),
      Pr{let b ← simGivenSum sim A rho t}[b = true] ≤
        (schemeRuntime S).evalDist (do
          let (msg, ctx, sig) ← F A rho t
          S.mldsa.verify (S.publicKey rho t) (msg, ctx) sig) {true}) :
    SimTransfers sim F := by
  intro A
  unfold uniformKeyAdvantage
  rw [schemeRuntime_evalDist_true]
  unfold uniformKeyGame simSumGame
  simp only [run'_lift_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun rho => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun t => ?_
  have := h A rho t
  rwa [schemeRuntime_evalDist_true] at this

/-- **The exact form gives the form with a term**, for all budgets and every term: an
inequality that holds for every adversary with no slack holds for the adversaries within any
budgets with any term added. -/
theorem simTransfersUpTo_of_exact (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) (delta : ℝ≥0∞) (h : SimTransfers sim F) :
    Statement.SimTransfersUpTo sim F qS qRO delta :=
  fun A _ => (h A).trans le_self_add

/-- **A larger term meets the hypothesis too.** -/
theorem simTransfersUpTo_mono_term (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (qS qRO : ℕ) {delta delta' : ℝ≥0∞} (hd : delta ≤ delta')
    (h : Statement.SimTransfersUpTo sim F qS qRO delta) :
    Statement.SimTransfersUpTo sim F qS qRO delta' :=
  fun A hA => (h A hA).trans (add_le_add le_rfl hd)

/-- **The first half of the final step.** For every scheme, all budgets, every term, and any
programs `R` whose first Module-LWE distinguisher is `honestDistinguisher sim`:
`lemmaFinalStepUniform` holds. Its hypothesis, that the simulator is faithful to the game's
oracle for the forgers `R.toUniformKey` up to the term, for the adversaries within the
budgets, is the premise the proposition carries. -/
theorem lemmaFinalStepUniform_of_simTransfers (sim : SignSimulator S) (R : Reductions S)
    (hD : R.toMLWEHonest = honestDistinguisher sim) (qS qRO : ℕ) (delta : ℝ≥0∞) :
    lemmaFinalStepUniform S sim R qS qRO delta := by
  intro h A hA
  rw [hD]
  refine (simAdvantage_le_simSumGame sim A).trans ?_
  rw [add_right_comm]
  exact add_le_add (h A hA) le_rfl

end Group101Proof
