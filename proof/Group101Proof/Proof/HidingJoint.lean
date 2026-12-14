import Group101Proof.Proof.Hiding

/-!
# Hiding on a running table, with one budget for the first two stages

`Proof/Plan.md`, section 6.3, "The budgets of the parts". `deferred_hiding` asks for a bound
`q₁` on the counted queries of the first stage and a bound `q₂` on those of the second, each on
every path, and costs `(q₁ + q₂) * β`. In the game the moment at which the first stage ends is
the adversary's choice: it may spend its whole budget `Q` before the commitment or after it,
so each of `q₁` and `q₂` can only be taken as `Q`, and the hop would cost `2 * Q * β`. With
that the constants of the plan would not add up to `ceremonyLoss`.

`deferred_hiding_joint` asks for one bound `q` on the two stages together, on every path, and
costs `q * β`. The argument is that of `deferred_hiding`: the only use of the two bounds there
is the bound of the two stages run one after the other. `commitR_hiding_joint` and
`commitT_hiding_joint` are the two cases of the ceremony.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

section Hiding

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {τ σ X C : Type}

/-- **Hiding for a running table, with the hidden value deferred and one budget for the first
two stages.** As `deferred_hiding`, with this change: the first stage, the draw of a commitment
and the second stage, run one after the other, make at most `q` counted queries on every path.
The probability of the outcome `true` in the real game and in the ideal game then differ by at
most `q * β`, in both directions. -/
theorem deferred_hiding_joint (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (back : (s : σ) → (x : X) → C → spec.Range (g s x)) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (hback : ∀ s x y, back s x (v s x y) = y)
    (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (E : σ → τ → X → OracleComp (unifSpec + spec) Bool)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none) :
    Pr{let b ← hideReal g v samp A D E c₀}[b = true] ≤
        Pr{let b ← hideIdeal g back unif samp A D E c₀}[b = true] + (q : ℝ≥0∞) * β ∧
      Pr{let b ← hideIdeal g back unif samp A D E c₀}[b = true] ≤
        Pr{let b ← hideReal g v samp A D E c₀}[b = true] + (q : ℝ≥0∞) * β := by
  -- the real game and the middle game agree up to the flag
  have hstep : Pr{let b ← hideReal g v samp A D E c₀}[b = true] ≤
        Pr{let a ← hideMid g v samp A D E c₀}[a.1 = true] +
          Pr{let a ← hideMid g v samp A D E c₀}[a.2 = true] ∧
      Pr{let a ← hideMid g v samp A D E c₀}[a.1 = true] ≤
        Pr{let b ← hideReal g v samp A D E c₀}[b = true] +
          Pr{let a ← hideMid g v samp A D E c₀}[a.2 = true] := by
    unfold hideReal hideMid
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
      exact (afterReal_afterMid (g z.1 x) z.2 _ _).1
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
      exact (afterReal_afterMid (g z.1 x) z.2 _ _).2
  -- the outcome of the middle game is the outcome of the ideal game
  have hmid : Pr{let a ← hideMid g v samp A D E c₀}[a.1 = true] =
      Pr{let b ← hideIdeal g back unif samp A D E c₀}[b = true] := by
    unfold hideMid hideIdeal afterMid
    simp only [map_bind, Functor.map_map]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    have h := prEvent_defer_hidden g v unif hv z.1 (samp z.1)
      (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
      (fun x c w => (fun b => b = true) <$>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (E z.1 w.1 x)).run'
          (w.2.cacheQuery (g z.1 x) (back z.1 x c)))
    simp only [hback] at h
    exact h
  -- the flag of the middle game: the second stage asked at the hidden input
  have hflag : Pr{let a ← hideMid g v samp A D E c₀}[a.2 = true] ≤
      (q : ℝ≥0∞) * β := by
    -- the first two stages as one program, which is not given the hidden value
    let A' : OracleComp (unifSpec + spec) σ :=
      A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c
    have hA' : IsQueryBoundP A' (fun t => Sum.elim (fun _ => false) counted t = true) q := hAD
    have key := hidden_input_fresh_of_input_guess counted g hcounted samp β hβ A' hA' c₀
    refine le_trans (le_of_eq ?_) key
    have hrun : (simulateQ (unifFwdImpl spec + spec.randomOracle) A').run c₀ =
        (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
          unif z.1 >>= fun c =>
            (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
              pure (z.1, w.2) := by
      simp only [A', simulateQ_bind, StateT.run_bind, roSim.run_liftM, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    rw [hrun]
    unfold hideMid afterMid
    simp only [map_bind, Functor.map_map, bind_assoc, pure_bind, hc₀, true_and]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    have h := prEvent_defer_hidden g v unif hv z.1 (samp z.1)
      (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
      (fun x _ w => pure ((w.2 (g z.1 x)).isSome = true))
    refine Eq.trans ?_ (h.trans ?_)
    · refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun x _ => ?_
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
      exact prEvent_map_const _ _
    · refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
      rw [map_eq_bind_pure_comp]
      rfl
  rw [hmid] at hstep
  exact ⟨hstep.1.trans (add_le_add le_rfl hflag), hstep.2.trans (add_le_add le_rfl hflag)⟩

end Hiding

section Ceremony

open Statement

variable (S : Scheme)

/-- **The commitment to the honest random string hides it, with one budget** (hop G3). As
`commitR_hiding`, for a first and a second stage that together make at most `q` queries to
`H`: the two games differ by at most `q / 2^256`. -/
theorem commitR_hiding_joint (h : Party) {σ τ : Type} (ctxOf : σ → B64)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (E : σ → τ → B32 → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s r, c₀ (commitRInput S h (ctxOf s) r) = none) :
    Pr{let b ← commitRReal S h ctxOf A D E c₀}[b = true] ≤
        Pr{let b ← commitRIdeal S h ctxOf A D E c₀}[b = true] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← commitRIdeal S h ctxOf A D E c₀}[b = true] ≤
        Pr{let b ← commitRReal S h ctxOf A D E c₀}[b = true] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  deferred_hiding_joint (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s r => commitRInput S h (ctxOf s) r) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _ (fun s t => commitRInput_guess S h (ctxOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A D hAD E c₀ hc₀

/-- **The commitment to the honest partial public key hides it, with one budget** (hop G7). As
`commitT_hiding`, for a first and a second stage that together make at most `q` queries to
`H`: the two games differ by at most `q * partialKeyGuess`. -/
theorem commitT_hiding_joint (h : Party) {σ τ : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (E : σ → τ → S.Piece → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s p, c₀ (commitTPieceInput S h (ctxOf s) (rhoOf s) p) = none) :
    Pr{let b ← commitTReal S h ctxOf rhoOf A D E c₀}[b = true] ≤
        Pr{let b ← commitTIdeal S h ctxOf rhoOf A D E c₀}[b = true] +
          (q : ℝ≥0∞) * partialKeyGuess S ∧
      Pr{let b ← commitTIdeal S h ctxOf rhoOf A D E c₀}[b = true] ≤
        Pr{let b ← commitTReal S h ctxOf rhoOf A D E c₀}[b = true] +
          (q : ℝ≥0∞) * partialKeyGuess S :=
  deferred_hiding_joint (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ => rfl)
    (fun _ => S.dealerPiece) _
    (fun s t => commitTPieceInput_guess S h (ctxOf s) (rhoOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A D hAD E c₀ hc₀

end Ceremony

end Group101Proof
