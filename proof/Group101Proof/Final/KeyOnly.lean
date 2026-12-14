import Group101Proof.Foundation
import Group101Proof.Statement.Target

/-!
# A forger that is given the public key only, in the library's terms

`keyOnlyGame` of the statement hands a forger the public key and no signing oracle. The library's
game of unforgeability under chosen messages hands its adversary a signing oracle as well. An
adversary that never uses that oracle is a forger of the first kind, with the same probability of
success. So every bound the library proves for its game bounds the last term of the target, at
zero signing queries (`Final/Plan.md`, FS3; the paper's Appendix G, the conclusion after Game 13).

* `unforgeableExperiment_keyOnlyAsCMA`: the library's experiment, played by the adversary that
  runs a key-only forger, is key generation, the forger, and the verification;
* `keyOnlyAsCMA_sign_bound`, `keyOnlyAsCMA_hash_bound`: that adversary makes no signing query and
  as many hash queries as the forger;
* `keyOnlyAdvantage_eq_unforgeableAdvantage`: the term of the statement is the library's
  advantage of that adversary, for every scheme;
* `keyOnly_mldsa65_le`: for the library's ML-DSA-65 itself, the success probability of a key-only
  forger (`keyOnlyExperiment`) is at most the bound of `mldsa65Unforgeable` at zero signing
  queries.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {M PK SK Sg : Type}

/-- A program that asks only the ambient oracles, run beside a logged oracle it never asks,
runs as it is and logs nothing. The library has this lemma in a module that is not among its
compiled modules here, so it is proven again. -/
theorem run_passthrough_add_lift {ιs : Type} {sig : OracleSpec.{0, 0} ιs}
    (so : QueryImpl sig (WriterT (QueryLog sig) (OracleComp spec)))
    {β : Type} (P : OracleComp spec β) :
    (simulateQ (spec.passthrough + so) (liftComp P (spec + sig))).run =
      (·, ([] : QueryLog sig)) <$> P := by
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_left]
  induction P using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, WriterT.run_bind', simulateQ_spec_query, QueryImpl.liftTarget_apply]
    change ((·, ([] : QueryLog sig)) <$> (QueryImpl.id' spec t)) >>= _ = _
    simp only [bind_map_left, map_bind, ih]
    simp [QueryImpl.id'_apply]

/-- **A key-only forger as an adversary of the library's game.** It runs the forger and never
asks for a signature. -/
def keyOnlyAsCMA (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg)
    (F : PK → OracleComp spec (M × Sg)) : sigAlg.UnforgeableAdversary where
  main pk := liftComp (F pk) (spec + (M →ₒ Sg))

/-- **The library's experiment played by a key-only forger.** It is key generation, the forger
on the public key, and the verification of its output: the freshness test always passes, since
nothing was signed. -/
theorem unforgeableExperiment_keyOnlyAsCMA
    (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg) (F : PK → OracleComp spec (M × Sg)) :
    SignatureAlg.unforgeableExperiment (keyOnlyAsCMA sigAlg F) = (do
      let (pk, _) ← sigAlg.keygen
      let (msg, σ) ← F pk
      sigAlg.verify pk msg σ) := by
  unfold SignatureAlg.unforgeableExperiment keyOnlyAsCMA
  simp only [SignatureAlg.runWithSigningOracle_def, run_passthrough_add_lift, bind_map_left,
    QueryLog.wasQueried_nil, Bool.not_false, Bool.true_and, bind_pure]

/-- The game of a forger that is given the public key only, for any signature scheme: key
generation, the forger on the public key, and the verification of its output. -/
def keyOnlyExperiment (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg)
    (F : PK → OracleComp spec (M × Sg)) : OracleComp spec Bool := do
  let (pk, _) ← sigAlg.keygen
  let (msg, σ) ← F pk
  sigAlg.verify pk msg σ

/-- The forgers that are given the public key only, for a given signature scheme. -/
abbrev KeyOnlyForger (_sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg) : Type :=
  PK → OracleComp spec (M × Sg)

/-- **A key-only forger has the advantage of its adversary in the library's game**, under any
runtime. -/
theorem unforgeableAdvantage_keyOnlyAsCMA (runtime : ProbCompRuntime (OracleComp spec))
    (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg) (F : PK → OracleComp spec (M × Sg)) :
    SignatureAlg.unforgeableAdvantage runtime (keyOnlyAsCMA sigAlg F) =
      runtime.evalDist (keyOnlyExperiment sigAlg F) {true} := by
  unfold SignatureAlg.unforgeableAdvantage keyOnlyExperiment
  rw [unforgeableExperiment_keyOnlyAsCMA]

/-- **The adversary built from a key-only forger makes no signing query.** -/
theorem keyOnlyAsCMA_sign_bound (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg)
    (F : PK → OracleComp spec (M × Sg)) (pk : PK) :
    IsQueryBoundP ((keyOnlyAsCMA sigAlg F).main pk)
      (fun x => (match x with | Sum.inr _ => true | _ => false) = true) 0 := by
  change IsQueryBoundP (liftComp (F pk) (spec + (M →ₒ Sg))) _ 0
  rw [liftComp_add_left_eq_mapLens, isQueryBoundP_mapLens_iff _ (fun _ => Function.surjective_id)]
  simp

/-- **The adversary built from a key-only forger asks the ambient oracles what the forger
asks.** A bound on the forger's queries that satisfy `p` is the same bound on the adversary's
queries to the ambient oracles that satisfy `p`. -/
theorem keyOnlyAsCMA_hash_bound (sigAlg : SignatureAlg (OracleComp spec) M PK SK Sg)
    (F : PK → OracleComp spec (M × Sg)) (pk : PK) (p : ι → Bool) (n : ℕ)
    (h : IsQueryBoundP (F pk) (fun t => p t = true) n) :
    IsQueryBoundP ((keyOnlyAsCMA sigAlg F).main pk)
      (fun x => (match x with | Sum.inl t => p t | _ => false) = true) n := by
  change IsQueryBoundP (liftComp (F pk) (spec + (M →ₒ Sg))) _ n
  rw [liftComp_add_left_eq_mapLens, isQueryBoundP_mapLens_iff _ (fun _ => Function.surjective_id)]
  exact h

end Generic

variable (S : Scheme)

/-- **The last term of the target is an advantage in the library's game.** For every scheme and
every forger that is given the public key only, `keyOnlyAdvantage` is the advantage, in the
library's game of unforgeability under chosen messages for `S.mldsa`, of the adversary that runs
the forger and asks for no signature. -/
theorem keyOnlyAdvantage_eq_unforgeableAdvantage
    (F : S.PK → SchemeComp S (S.Msg × S.Ctx × S.Sig)) :
    keyOnlyAdvantage S F =
      SignatureAlg.unforgeableAdvantage (schemeRuntime S)
        (keyOnlyAsCMA S.mldsa fun pk => (fun x => ((x.1, x.2.1), x.2.2)) <$> F pk) := by
  unfold keyOnlyAdvantage SignatureAlg.unforgeableAdvantage keyOnlyGame
  rw [unforgeableExperiment_keyOnlyAsCMA]
  simp only [bind_map_left]

end Group101Proof

namespace Group101Proof

/-- The budget of the adversary built from a key-only forger of a signature whose one hash is
a random oracle, in the form the library's theorems ask: no signing query, and the hash queries
of the forger. -/
theorem keyOnlyAsCMA_signHashQueryBound {Commit Chal M PK SK Sg : Type}
    (sigAlg : SignatureAlg (OracleComp (unifSpec + (OracleSpec.ofFn fun _ : M × Commit => Chal)))
      M PK SK Sg)
    (F : KeyOnlyForger sigAlg) (pk : PK) (qH : ℕ)
    (h : IsQueryBoundP (F pk) (fun t => t.isRight = true) qH) :
    FiatShamir.signHashQueryBound M (S' := Sg) (oa := (keyOnlyAsCMA sigAlg F).main pk) 0 qH :=
  ⟨(isQueryBoundP_congr_pred fun x => by rcases x with (_ | _) | _ <;> rfl).1
      (keyOnlyAsCMA_sign_bound sigAlg F pk),
    (isQueryBoundP_congr_pred fun x => by rcases x with (_ | _) | _ <;> rfl).1
      (keyOnlyAsCMA_hash_bound sigAlg F pk (fun t => t.isRight) qH h)⟩

open MLDSA Concrete in
/-- **A key-only forger of the library's ML-DSA-65.** For the library's ML-DSA-65 with an
explicit matrix, any primitives that satisfy its laws and any messages: a forger that is given
the public key only and makes at most `qH` hash queries (the queries on the right of its two
oracles; those on the left are its coins) succeeds with probability at most the
bound of `mldsa65Unforgeable` for the adversary that runs it, at zero signing queries. The
hypotheses on the abort probability are those of the library's theorem. -/
theorem keyOnly_mldsa65_le (prims : Primitives mldsa65) [DecidableEq prims.High] {M : Type}
    {maxAttempts : ℕ} [DecidableEq M]
    [Inhabited (Commitment mldsa65 prims)] [Inhabited (Response mldsa65 prims)]
    (laws : prims.Laws concreteNTTRingOps)
    (F : KeyOnlyForger (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts))
    (qH : ℕ) (p_abort δ_abort : ℝ) (hp₀ : 0 ≤ p_abort) (hp : p_abort < 1)
    (hδ_abort : 0 ≤ δ_abort)
    (hAbortKeys : Pr{let ks ← (matrixRelation mldsa65 prims concreteNTTRingOps).gen}[¬(Pr{let x ←
      ((identificationSchemeMatrix mldsa65 prims
        concreteNTTRingOps).honestExecution ks.1 ks.2)}[x = none] ≤ ENNReal.ofReal p_abort)] ≤
      ENNReal.ofReal δ_abort)
    (hQ : ∀ pk, IsQueryBoundP (F pk) (fun t => t.isRight = true) qH) :
    (FiatShamirWithAbort.runtime M).evalDist
        (keyOnlyExperiment (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts) F)
        {true} ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps)
              (keyOnlyAsCMA (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts)
                F)))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 prims concreteNTTRingOps
          (romMainOfMatrix mldsa65 prims concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 prims concreteNTTRingOps)
              (matrixRelation mldsa65 prims concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 prims concreteNTTRingOps)
              (keyOnlyAsCMA (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts)
                F)))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLoss 0 qH ((2 : ℝ) ^ 256)⁻¹ p_abort 0
        (((2 : ℝ) ^ 449)⁻¹ + δ_abort) hp) :=
  (unforgeableAdvantage_keyOnlyAsCMA _ _ F).symm.le.trans
    (mldsa65Unforgeable prims laws
      (keyOnlyAsCMA (matrixSignature mldsa65 prims concreteNTTRingOps M maxAttempts) F)
      0 qH p_abort δ_abort hp₀ hp hδ_abort hAbortKeys
      (fun pk => keyOnlyAsCMA_signHashQueryBound _ F pk qH (hQ pk)))

end Group101Proof
