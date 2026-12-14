import Group101Proof.StepA.Counter

/-!
# Every forger wins the uniform-key game of `ctrScheme` with probability one half

The verifier of `ctrScheme` reads one
bit of the oracle, at an input that the oracle itself fixes: the message hash of the message
`false`, then the challenge hash at that value and the zero vector. Whatever a program asks the
oracle before, that bit is a fair coin. So no forger, with any number of queries and any
computation between them, wins with probability other than one half
(`ctr_uniformKeyAdvantage`).

The proof is the usual one for a lazily sampled oracle. `vAt c` is the verification run from
the table `c`, written out. A query answered from a table `c` does not change the probability
that the verification run afterwards accepts (`vAt_step`): it is a martingale along the run.
By induction on the forger the probability at the end is the probability at the start
(`ctrVerify_after`), and at the empty table it is one half (`vAt_empty`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- A table of the oracle of `ctrScheme`. -/
abbrev CtrCache : Type := ctrScheme.roSpec.QueryCache

/-- The second query of the verification, from the table `c`, for the value `a` of the message
hash: the bit at the challenge input when the table holds it, and a fair coin otherwise. -/
def chalAt (c : CtrCache) (a : B64) : ProbComp Bool :=
  match (c (CtrIn.chal a 0) : Option Bool) with
  | some b => pure b
  | none => ($ᵗ Bool : ProbComp Bool)

/-- The verification, from the table `c`: the value of the message hash of the message `false`
is read from the table or drawn, and the second query follows. -/
def vAt (c : CtrCache) : ProbComp Bool :=
  match (c (CtrIn.mu default false) : Option B64) with
  | some a => chalAt c a
  | none => ($ᵗ B64 : ProbComp B64) >>= fun a => chalAt c a

theorem chalAt_of_some (c : CtrCache) (a : B64) (b : Bool)
    (h : c (CtrIn.chal a 0) = some b) : chalAt c a = pure b := by
  unfold chalAt
  rw [h]

theorem chalAt_of_none (c : CtrCache) (a : B64) (h : c (CtrIn.chal a 0) = none) :
    chalAt c a = ($ᵗ Bool : ProbComp Bool) := by
  unfold chalAt
  rw [h]

theorem vAt_of_some (c : CtrCache) (a : B64) (h : c (CtrIn.mu default false) = some a) :
    vAt c = chalAt c a := by
  unfold vAt
  rw [h]

theorem vAt_of_none (c : CtrCache) (h : c (CtrIn.mu default false) = none) :
    vAt c = ($ᵗ B64 : ProbComp B64) >>= fun a => chalAt c a := by
  unfold vAt
  rw [h]

/-- The second query depends on the table only through its entry at the challenge input. -/
theorem chalAt_congr (c c' : CtrCache) (a : B64)
    (h : c' (CtrIn.chal a 0) = c (CtrIn.chal a 0)) : chalAt c' a = chalAt c a := by
  unfold chalAt
  rw [h]

/-- The verifier as two queries to the oracle of the scheme. -/
theorem ctrVerify_eq : (ctrVerify : SchemeComp ctrScheme Bool) =
    (liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.mu default false))) :
      SchemeComp ctrScheme _) >>= fun a =>
    (liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.chal a 0))) :
      SchemeComp ctrScheme _) >>= fun b => pure b :=
  rfl

/-- The run of the verifier from a table is two steps of the lazily sampled oracle. -/
theorem ctrVerify_run (c : CtrCache) :
    (simulateQ ctrScheme.roSpec.romImpl (ctrVerify : SchemeComp ctrScheme Bool)).run c =
      (ctrScheme.roSpec.randomOracle (CtrIn.mu default false)).run c >>= fun p =>
        (ctrScheme.roSpec.randomOracle (CtrIn.chal p.1 0)).run p.2 := by
  rw [ctrVerify_eq]
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind,
    OracleQuery.cont_query, id_eq, monadLift_self, liftM]
  refine bind_congr fun p => ?_
  exact bind_pure _

/-- The answer of the second step of the oracle, from a table that agrees with `c` at the
challenge input, is the second query of the verification from `c`. -/
theorem fst_chal_run (c c' : CtrCache) (a : B64)
    (h : c' (CtrIn.chal a 0) = c (CtrIn.chal a 0)) :
    Prod.fst <$> (ctrScheme.roSpec.randomOracle (CtrIn.chal a 0)).run c' = chalAt c a := by
  rw [randomOracle.run_eq]
  rcases hc : c (CtrIn.chal a 0) with _ | b
  · rw [chalAt_of_none c a hc]
    rw [hc] at h
    simp only [h, map_bind, map_pure]
    exact bind_pure _
  · rw [chalAt_of_some c a b hc]
    rw [hc] at h
    simp only [h, map_pure]

/-- **The answer of the verifier run from a table is `vAt` of the table.** -/
theorem ctrVerify_run' (c : CtrCache) :
    (simulateQ ctrScheme.roSpec.romImpl (ctrVerify : SchemeComp ctrScheme Bool)).run' c =
      vAt c := by
  rw [StateT.run'_eq, ctrVerify_run]
  rcases hc : c (CtrIn.mu default false) with _ | a
  · have e1 : (ctrScheme.roSpec.randomOracle (CtrIn.mu default false)).run c =
        ($ᵗ B64 : ProbComp B64) >>= fun u =>
          pure (u, c.cacheQuery (CtrIn.mu default false) u) := by
      rw [randomOracle.run_eq]
      simp only [hc]
    rw [e1, vAt_of_none c hc]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun a => ?_
    exact fst_chal_run c _ a (QueryCache.cacheQuery_of_ne _ _ (by simp))
  · have e1 : (ctrScheme.roSpec.randomOracle (CtrIn.mu default false)).run c =
        pure (a, c) := by
      rw [randomOracle.run_eq]
      simp only [hc]
    rw [e1, vAt_of_some c a hc]
    simp only [pure_bind]
    exact fst_chal_run c c a rfl

/-- An answer drawn at an input the table did not hold does not change the chance of the second
query of the verification. When the input is the challenge input itself, the bit drawn is the
fair coin the second query would have drawn. -/
theorem chalAt_step (x : CtrIn) (c : CtrCache) (hx : c x = none) (a : B64) :
    Pr{let u ← ($ᵗ ctrScheme.roSpec.Range x : ProbComp (ctrScheme.roSpec.Range x))
       let b ← chalAt (c.cacheQuery x u) a}[b = true] =
      Pr{let b ← chalAt c a}[b = true] := by
  by_cases h : x = CtrIn.chal a 0
  · subst h
    have e : ∀ u : Bool, chalAt (c.cacheQuery (CtrIn.chal a 0) u) a = pure u := fun u =>
      chalAt_of_some _ a u (QueryCache.cacheQuery_self _ _ _)
    rw [chalAt_of_none c a hx]
    change prEvent (($ᵗ Bool : ProbComp Bool) >>= fun u : Bool =>
      (fun b => b = true) <$> chalAt (c.cacheQuery (CtrIn.chal a 0) u) a) = _
    simp only [e, map_pure]
    rw [bind_pure_comp]
  · have e : ∀ u : ctrScheme.roSpec.Range x, chalAt (c.cacheQuery x u) a = chalAt c a := fun u =>
      chalAt_congr c _ a (QueryCache.cacheQuery_of_ne _ _ (Ne.symm h))
    simp only [e]
    exact OracleComp.prEvent_bind_const _ _

/-- **An answer drawn at an input the table did not hold does not change the chance that the
verification accepts.** -/
theorem vAt_step (x : CtrIn) (c : CtrCache) (hx : c x = none) :
    Pr{let u ← ($ᵗ ctrScheme.roSpec.Range x : ProbComp (ctrScheme.roSpec.Range x))
       let b ← vAt (c.cacheQuery x u)}[b = true] =
      Pr{let b ← vAt c}[b = true] := by
  by_cases hm : x = CtrIn.mu default false
  · subst hm
    have e : ∀ u : B64, vAt (c.cacheQuery (CtrIn.mu default false) u) = chalAt c u := fun u =>
      (vAt_of_some _ u (QueryCache.cacheQuery_self _ _ _)).trans
        (chalAt_congr c _ u (QueryCache.cacheQuery_of_ne _ _ (by simp)))
    rw [vAt_of_none c hx]
    change prEvent (($ᵗ B64 : ProbComp B64) >>= fun u : B64 =>
      (fun b => b = true) <$> vAt (c.cacheQuery (CtrIn.mu default false) u)) = _
    simp only [e, map_bind]
  · have hmu : ∀ u : ctrScheme.roSpec.Range x,
        (c.cacheQuery x u) (CtrIn.mu default false) = c (CtrIn.mu default false) := fun u =>
      QueryCache.cacheQuery_of_ne _ _ (Ne.symm hm)
    rcases hc : c (CtrIn.mu default false) with _ | a
    · have e : ∀ u : ctrScheme.roSpec.Range x, vAt (c.cacheQuery x u) =
          ($ᵗ B64 : ProbComp B64) >>= fun a => chalAt (c.cacheQuery x u) a := fun u =>
        vAt_of_none _ ((hmu u).trans hc)
      rw [vAt_of_none c hc]
      change prEvent (($ᵗ ctrScheme.roSpec.Range x : ProbComp (ctrScheme.roSpec.Range x)) >>=
          fun u => (fun b => b = true) <$> vAt (c.cacheQuery x u)) =
        prEvent ((fun b => b = true) <$>
          (($ᵗ B64 : ProbComp B64) >>= fun a => chalAt c a))
      simp only [e, map_bind]
      rw [OracleComp.prEvent_bind_bind_swap]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun a _ => chalAt_step x c hx a
    · have e : ∀ u : ctrScheme.roSpec.Range x, vAt (c.cacheQuery x u) =
          chalAt (c.cacheQuery x u) a := fun u => vAt_of_some _ a ((hmu u).trans hc)
      rw [vAt_of_some c a hc]
      simp only [e]
      exact chalAt_step x c hx a

/-- **One step of the oracle does not change the chance that the verification accepts.** -/
theorem vAt_oracle_step (x : CtrIn) (c : CtrCache) :
    Pr{let p ← (ctrScheme.roSpec.randomOracle x).run c
       let b ← vAt p.2}[b = true] =
      Pr{let b ← vAt c}[b = true] := by
  rw [randomOracle.run_eq]
  rcases hx : c x with _ | u
  · simp only [bind_assoc, pure_bind]
    exact vAt_step x c hx
  · simp only [pure_bind]

/-- **Whatever runs before the verifier, the verification accepts as often as from the table
the run started from.** By induction on the program: a coin leaves the table as it is, and a
hash query is one step of the oracle. -/
theorem ctrVerify_after {α : Type} (oa : SchemeComp ctrScheme α) (c : CtrCache) :
    Pr{let b ← (simulateQ ctrScheme.roSpec.romImpl
        (oa >>= fun _ => (ctrVerify : SchemeComp ctrScheme Bool))).run' c}[b = true] =
      Pr{let b ← vAt c}[b = true] := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => rw [pure_bind, ctrVerify_run']
  | query_bind t k ih =>
    rcases t with n | x
    · have hred : (simulateQ ctrScheme.roSpec.romImpl
          ((liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inl n)) :
            SchemeComp ctrScheme _) >>= k >>= fun _ =>
              (ctrVerify : SchemeComp ctrScheme Bool))).run' c =
          (unifSpec.query n : ProbComp _) >>= fun u =>
            (simulateQ ctrScheme.roSpec.romImpl
              (k u >>= fun _ => (ctrVerify : SchemeComp ctrScheme Bool))).run' c := by
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          roSim.run_apply_inl]
        simp [StateT.run'_eq]
      rw [hred, map_bind]
      refine (OracleComp.prEvent_bind_congr_of_support _ _
        (fun _ => (fun b => b = true) <$> vAt c) fun u _ => ih u c).trans ?_
      exact OracleComp.prEvent_bind_const _ _
    · have hred : (simulateQ ctrScheme.roSpec.romImpl
          ((liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr x)) :
            SchemeComp ctrScheme _) >>= k >>= fun _ =>
              (ctrVerify : SchemeComp ctrScheme Bool))).run' c =
          (ctrScheme.roSpec.randomOracle x).run c >>= fun p =>
            (simulateQ ctrScheme.roSpec.romImpl
              (k p.1 >>= fun _ => (ctrVerify : SchemeComp ctrScheme Bool))).run' p.2 := by
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          map_bind]
        rfl
      rw [hred, map_bind]
      refine (OracleComp.prEvent_bind_congr_of_support _ _
        (fun p => (fun b => b = true) <$> vAt p.2) fun p _ => ih p.1 p.2).trans ?_
      exact vAt_oracle_step x c

/-- From the empty table the verification accepts with probability one half. -/
theorem vAt_empty : Pr{let b ← vAt (∅ : CtrCache)}[b = true] = (2 : ℝ≥0∞)⁻¹ := by
  have e : vAt (∅ : CtrCache) =
      ($ᵗ B64 : ProbComp B64) >>= fun _ => ($ᵗ Bool : ProbComp Bool) := by
    rw [vAt_of_none _ rfl]
    refine bind_congr fun a => ?_
    exact chalAt_of_none _ a rfl
  rw [e, map_bind, OracleComp.prEvent_bind_const]
  exact fairCoin_true

/-- **Every forger wins the uniform-key game of `ctrScheme` with probability one half.**
The forger is any program over the oracle: nothing bounds its queries or what it computes. -/
theorem ctr_uniformKeyAdvantage
    (F : B32 → ctrScheme.Rk →
      SchemeComp ctrScheme (ctrScheme.Msg × ctrScheme.Ctx × ctrScheme.Sig)) :
    uniformKeyAdvantage ctrScheme F = (2 : ℝ≥0∞)⁻¹ := by
  unfold uniformKeyAdvantage
  rw [schemeRuntime_evalDist_true]
  have e : uniformKeyGame ctrScheme F =
      ((do
        let rho ← ($ᵗ B32 : ProbComp B32)
        let t ← ($ᵗ ctrScheme.Rk : ProbComp ctrScheme.Rk)
        F rho t : SchemeComp ctrScheme _) >>= fun _ =>
          (ctrVerify : SchemeComp ctrScheme Bool)) := by
    unfold uniformKeyGame
    simp only [bind_assoc]
  rw [e, ctrVerify_after]
  exact vAt_empty

end Group101Proof
