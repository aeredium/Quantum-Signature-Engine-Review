import Group101Proof.Final.Runtime
import VCVio.EvalDist.Monad.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# From a uniform key back to a key of ML-DSA

The second half of the final step (`Final/Plan.md`, hops S5 to S8; the paper's Appendix G,
Game 13 and the conclusion). A forger of the uniform-key game is handed a uniform seed and a
uniform vector in full. A forger of ML-DSA is handed a public key, which holds the seed and the
high part of a vector only. The step needs two things, neither of which the statement's `Scheme`
carries:

* `KeyResampler`: a pair of a seed and a vector can be drawn among those that give a stated
  public key, so that a forger that holds the public key alone can hand on a full vector. It is
  an argument of the theorems here; `Final/Resample.lean` builds one for every scheme;
* `KeygenLaw`: the public key of single-signer key generation is that of a seed and one
  dealer-drawn piece, for every observer that uses the oracle. It is a hypothesis, defined in
  the statement (`Statement/Target.lean`) and carried by `uniformKeyStep` as its premise.
  `keygenLaw_of_lift` shows that it follows from `Laws.piece_key` when key generation makes no
  hash query.

With them, `uniformKeyAdvantage_le` is the step for every forger of the uniform-key game, and
`uniformKeyStep_of` is `uniformKeyStep` for the named programs.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **A resampler** (`Final/Plan.md`, H-RND). From a public key it draws a seed and a vector.
Its law: for a uniform seed and a uniform vector, the public key together with a resampled pair
has the distribution of the public key together with the pair it was formed from. So the
resampled pair gives the public key back, and is uniform among the pairs that do. -/
structure KeyResampler where
  /-- A seed and a vector, drawn from a public key. -/
  resample : S.PK → ProbComp (B32 × S.Rk)
  /-- The public key with a resampled pair is distributed as the public key with its own pair. -/
  law :
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← ($ᵗ S.Rk : ProbComp S.Rk)
      let r ← resample (S.publicKey rho t)
      pure (S.publicKey rho t, r) : ProbComp (S.PK × (B32 × S.Rk))) =ᵈ
    (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let t ← ($ᵗ S.Rk : ProbComp S.Rk)
      pure (S.publicKey rho t, (rho, t)) : ProbComp (S.PK × (B32 × S.Rk)))

variable {S}

/-- A resampler exists where the public key determines the seed and the vector: it returns
them. This shows that `KeyResampler` asks nothing contradictory. For ML-DSA the public key drops
the low part of the vector, and a resampler draws a low part uniformly; that one is built for
the model of the signing code in `Engine/Resampler.lean` (`engineResample`, with its law
`engineResample_law`), and not in this file. -/
def KeyResampler.ofInverse (inv : S.PK → B32 × S.Rk)
    (h : ∀ rho t, inv (S.publicKey rho t) = (rho, t)) : KeyResampler S where
  resample pk := pure (inv pk)
  law := by
    simp only [pure_bind, h]
    exact EvalDistEq.refl _

/-- **`Laws.piece_key` gives the law against the oracle when key generation makes no hash
query.** If single-signer key generation is a program that only samples, the distribution of its
public key is all an observer can depend on. -/
theorem keygenLaw_of_lift (L : Laws S) (kg : ProbComp (S.PK × S.LSK))
    (hkg : S.mldsa.keygen = (liftM kg : SchemeComp S (S.PK × S.LSK))) : KeygenLaw S := by
  intro f
  have hd : (Prod.fst <$> kg : ProbComp S.PK) =ᵈ (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let piece ← S.dealerPiece
      pure (S.publicKey rho (S.partialKey rho piece)) : ProbComp S.PK) := by
    let _ : MeasurableSpace S.PK := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    have h := L.piece_key
    rw [hkg] at h
    simp only [ProbCompRuntime.rom_evalDist, schemeRuntime] at h
    have e1 : (simulateQ S.roSpec.romImpl
        (Prod.fst <$> (liftM kg : SchemeComp S (S.PK × S.LSK)))).run' ∅ = Prod.fst <$> kg := by
      have := run'_lift_bind S kg (fun x => pure x.1) ∅
      simpa [map_eq_bind_pure_comp] using this
    have e2 : (simulateQ S.roSpec.romImpl (do
        let rho ← ($ᵗ B32 : ProbComp B32)
        let piece ← (liftM S.dealerPiece : SchemeComp S S.Piece)
        return S.publicKey rho (S.partialKey rho piece) : SchemeComp S S.PK)).run' ∅ = (do
          let rho ← ($ᵗ B32 : ProbComp B32)
          let piece ← S.dealerPiece
          pure (S.publicKey rho (S.partialKey rho piece)) : ProbComp S.PK) := by
      simp only [run'_lift_bind]
      simp
    rw [e1, e2] at h
    exact h
  rw [hkg, schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  simp only [run'_lift_bind]
  have h := (hd.bind_left fun pk => (simulateQ S.roSpec.romImpl (f pk)).run' ∅).prEvent_eq
    (· = true)
  simp only [bind_assoc, pure_bind, bind_map_left] at h
  exact h

/-! ## The programs -/

/-- Run a forger of the uniform-key game on a pair and verify its output under a public key, with
the game's oracle. -/
def forgeAndVerify (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) (pk : S.PK)
    (r : B32 × S.Rk) : SchemeComp S Bool := do
  let (msg, ctx, sig) ← F r.1 r.2
  S.mldsa.verify pk (msg, ctx) sig

/-- **The distinguisher of the second Module-LWE step** (the paper's Game 13). Given a seed and a
vector, it forms their public key, resamples a pair from the public key, runs the forger on the
pair and verifies the output under the public key. Its hash queries are those of the forger and
of one verification. -/
def keyDistinguisher (K : KeyResampler S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) : B32 → S.Rk → SchemeComp S Bool :=
  fun rho x => do
    let r ← (liftM (K.resample (S.publicKey rho x)) : SchemeComp S (B32 × S.Rk))
    forgeAndVerify F (S.publicKey rho x) r

/-- **The forger of ML-DSA** (the paper's conclusion). Given a public key only, it resamples a
seed and a vector from it and runs the forger of the uniform-key game on them. It asks for no
signature, and its hash queries are those of the forger it runs. -/
def keyOnlyForger (K : KeyResampler S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    S.PK → SchemeComp S (S.Msg × S.Ctx × S.Sig) :=
  fun pk => do
    let r ← (liftM (K.resample pk) : SchemeComp S (B32 × S.Rk))
    F r.1 r.2

/-! ## The hops -/

/-- **The pair handed to the forger may be resampled from the public key** (hop S6). The uniform-key
game is the uniform world of the Module-LWE game played by `keyDistinguisher`. -/
theorem uniformKeyAdvantage_eq_resampled (K : KeyResampler S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    uniformKeyAdvantage S F =
      (schemeRuntime S).evalDist (pieceMLWEGame S (keyDistinguisher K F) false) {true} := by
  unfold uniformKeyAdvantage
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  unfold uniformKeyGame pieceMLWEGame keyDistinguisher
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind]
  have h := (K.law.symm.bind_left fun x =>
    (simulateQ S.roSpec.romImpl (forgeAndVerify F x.1 x.2)).run' ∅).prEvent_eq (· = true)
  simp only [bind_assoc, pure_bind] at h
  exact h

/-- **With a dealer-drawn piece the distinguisher plays the key-only game** (hop S8). The world
of the dealer's piece of the Module-LWE game played by `keyDistinguisher` is `keyOnlyGame`
played by `keyOnlyForger`, by the law of key generation. -/
theorem pieceMLWEGame_key_true (K : KeyResampler S) (hkg : KeygenLaw S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    (schemeRuntime S).evalDist (pieceMLWEGame S (keyDistinguisher K F) true) {true} =
      keyOnlyAdvantage S (keyOnlyForger K F) := by
  have h := hkg fun pk => do
    let r ← (liftM (K.resample pk) : SchemeComp S (B32 × S.Rk))
    forgeAndVerify F pk r
  have e : keyOnlyAdvantage S (keyOnlyForger K F) =
      (schemeRuntime S).evalDist (do
        let (pk, _) ← S.mldsa.keygen
        let r ← (liftM (K.resample pk) : SchemeComp S (B32 × S.Rk))
        forgeAndVerify F pk r) {true} := by
    unfold keyOnlyAdvantage keyOnlyGame keyOnlyForger forgeAndVerify
    simp only [bind_assoc]
  rw [e, h, schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  unfold pieceMLWEGame keyDistinguisher
  simp only [↓reduceIte, run'_lift_bind]
  simp

/-- **From the uniform-key game to ML-DSA itself, for every forger** (hops S5 to S8). With
a resampler and the law of key generation: the advantage of a forger that is given a uniform seed
and a uniform vector in full is at most the advantage of `keyOnlyForger`, which is given a public
key of ML-DSA only, plus the Module-LWE advantage for a key piece of `keyDistinguisher`. -/
theorem uniformKeyAdvantage_le (K : KeyResampler S) (hkg : KeygenLaw S)
    (F : B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    uniformKeyAdvantage S F ≤
      keyOnlyAdvantage S (keyOnlyForger K F) + pieceMLWEAdvantage S (keyDistinguisher K F) := by
  rw [uniformKeyAdvantage_eq_resampled K, ← pieceMLWEGame_key_true K hkg]
  exact le_add_distinguishAdvantage' S _

/-- **`uniformKeyStep` for the named programs.** For any programs `R` whose forger of ML-DSA and
whose second Module-LWE distinguisher are built from its forger of the uniform-key game by a
resampler: `uniformKeyStep` holds. Its hypothesis, the law of key generation, is the premise
the proposition carries. -/
theorem uniformKeyStep_of (K : KeyResampler S) (R : Reductions S)
    (hK : R.toKeyOnly = fun A => keyOnlyForger K (R.toUniformKey A))
    (hD : R.toMLWEKey = fun A => keyDistinguisher K (R.toUniformKey A)) :
    uniformKeyStep S R := by
  intro hkg A
  rw [hK, hD]
  exact uniformKeyAdvantage_le K hkg (R.toUniformKey A)

end Group101Proof
