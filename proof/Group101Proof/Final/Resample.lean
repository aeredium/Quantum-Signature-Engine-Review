import Group101Proof.Final.FinalStep
import VCVio.OracleComp.Constructions.UniformPreimage

/-!
# Every scheme has a resampler

`KeyResampler S` asks for a way to draw a seed and a vector among those that give a stated
public key (`Final/Plan.md`, H-RND; the conditional draw of the paper's Game 13). Such a program
exists for every scheme: the seeds and the vectors are finitely many, and a pair drawn uniformly
from the fibre of the public key has the law that is asked. The library proves the law of that
draw (`OracleComp.UniformPreimage.bind_uniform_fiber_observe`).

So the final step needs two hypotheses and not three (`lemmaFinalStep_fibre`); they are the
two premises of the proposition `lemmaFinalStep`. The resampler
built here enumerates a fibre and says nothing about work. For ML-DSA the fibre of a public key
is: the same seed, the same high part, any low part; a program that draws the low part is a
resampler that does little work, and every theorem of `Final/KeyHop.lean` holds for it as for
any other. That program is built for the model of the signing code in `Engine/Resampler.lean`
(`engineResample`, with its law `engineResample_law`). No count of its work is proven there.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement OracleComp.UniformPreimage

variable (S : Scheme)

/-- The public key of a pair of a seed and a vector. -/
def keyOfPair (u : B32 × S.Rk) : S.PK := S.publicKey u.1 u.2

open Classical in
/-- A pair drawn uniformly among the pairs that give the public key `pk`. Where no pair gives
`pk` the draw is uniform among all pairs; that case never arises in a game. -/
noncomputable def resampleFibre (pk : S.PK) : ProbComp (B32 × S.Rk) :=
  letI : Fintype S.Rk := Fintype.ofFinite S.Rk
  if h : Nonempty (Preimage (keyOfPair S) pk) then sampleUniformPreimage (keyOfPair S) pk h
  else ($ᵗ (B32 × S.Rk) : ProbComp (B32 × S.Rk))

/-- **The law of the uniform draw from the fibre.** For a uniform seed and a uniform vector, the
public key together with a pair drawn uniformly from its fibre is distributed as the public key
together with the pair it was formed from. -/
theorem resampleFibre_law :
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← ($ᵗ S.Rk : ProbComp S.Rk)
      let r ← resampleFibre S (S.publicKey rho t)
      pure (S.publicKey rho t, r) : ProbComp (S.PK × (B32 × S.Rk))) =ᵈ
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← ($ᵗ S.Rk : ProbComp S.Rk)
      pure (S.publicKey rho t, (rho, t)) : ProbComp (S.PK × (B32 × S.Rk))) := by
  classical
  let _ : Fintype S.Rk := Fintype.ofFinite S.Rk
  let _ : MeasurableSpace (S.PK × (B32 × S.Rk)) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  have key := bind_uniform_fiber_observe (keyOfPair S)
    (fun a b => (pure (a, b) : ProbComp (S.PK × (B32 × S.Rk))))
  rw [SampleableType.uniformSample_prod_eq_bind] at key
  simp only [bind_assoc, pure_bind] at key
  have hre : ∀ rho t, resampleFibre S (S.publicKey rho t) =
      sampleUniformPreimage (keyOfPair S) (keyOfPair S (rho, t))
        (preimage_apply_nonempty (keyOfPair S) (rho, t)) := by
    intro rho t
    unfold resampleFibre
    split
    · rfl
    · exact absurd (preimage_apply_nonempty (keyOfPair S) (rho, t)) ‹_›
  simp only [hre]
  exact key

/-- **A resampler for every scheme**: the uniform draw from the fibre of the public key. -/
noncomputable def KeyResampler.fibre : KeyResampler S where
  resample := resampleFibre S
  law := resampleFibre_law S

variable {S}

/-- **From the uniform-key game to ML-DSA itself, for every scheme and every forger**, under
the law of key generation alone. -/
theorem uniformKeyAdvantage_le_fibre (hkg : KeygenLaw S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    uniformKeyAdvantage S F ≤
      keyOnlyAdvantage S (keyOnlyForger (KeyResampler.fibre S) F) +
        pieceMLWEAdvantage S (keyDistinguisher (KeyResampler.fibre S) F) :=
  uniformKeyAdvantage_le (KeyResampler.fibre S) hkg F

/-- **The final step under two hypotheses.** For every scheme, every simulator, every family
of forgers `F`, all budgets and every term: `lemmaFinalStep` holds for the programs built from
the simulator, `F` and the uniform draw from the fibre. The proposition carries two premises
and no third: the simulator is faithful to the game's oracle for `F` up to the term, for the
adversaries within the budgets, and key generation obeys its law against the oracle. -/
theorem lemmaFinalStep_fibre (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (R₀ : Reductions S) (qS qRO : ℕ) (delta : ℝ≥0∞) :
    lemmaFinalStep S sim (finalReductions sim F (KeyResampler.fibre S) R₀) qS qRO delta :=
  lemmaFinalStep_final sim F (KeyResampler.fibre S) R₀ qS qRO delta

/-- **`uniformKeyStep` under one hypothesis**, for the same programs: the law of key
generation, which the proposition carries as its premise. -/
theorem uniformKeyStep_fibre (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (R₀ : Reductions S) :
    uniformKeyStep S (finalReductions sim F (KeyResampler.fibre S) R₀) :=
  uniformKeyStep_final sim F (KeyResampler.fibre S) R₀

end Group101Proof
