import Group101Proof.Proof.HidingTable

/-!
# Hiding, where the hop is taken only in some runs and what follows may write into the table

`Proof/Plan.md`, section 8. Two things keep `deferred_hiding_table` from being applied to the
game of the ceremony as it stands.

* The hop is taken only in some runs. The first stage is the run of the adversary until a
  stated query of the guessed ceremony. The run may end before that query, or reach it with
  the ceremony at a fault; then the honest party asks nothing at a hidden input, and the game
  goes on as it is. So the two games must agree with any common continuation in the runs in
  which a test `b` of the state says that the hop is not taken.
* What follows the second stage is not always a program over the oracles of the world. Once a
  later hop is made, the rest of the game writes an answer into the table at a moment of its
  own. The third stage is therefore any computation from the table the second stage left.

`deferred_hiding_cond` is the statement with both. The argument is that of
`deferred_hiding_table`: the third stage is run from the same table on both sides wherever the
second stage did not ask at the hidden input, whatever the third stage is; and in a run in
which the hop is not taken the two games are one.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

/-- An event of a continuation that is no more likely than another on every possible output
stays so after a common draw. -/
theorem prEvent_bind_mono_of_support {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have key := prEvent_bind_le_add_of_support mx f g (fun _ => pure False) fun a ha => by
    refine (h a ha).trans ?_
    exact le_add_right le_rfl
  refine key.trans (le_of_eq ?_)
  have h0 : prEvent (mx >>= fun _ => (pure False : ProbComp Prop)) = 0 := by
    rw [OracleComp.prEvent_bind_const]
    simp
  rw [h0, add_zero]

section Hiding

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {τ ω : Type}

/-- From the commitment on, in the real game: the oracle is asked at `t`, the second stage
runs on the answer, and what follows is any computation from what the second stage returned
and the table it left. -/
def afterRealC (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ec : τ → spec.QueryCache → ProbComp ω) : ProbComp ω :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle)
      ((liftM ((unifSpec + spec).query (Sum.inr t)) : OracleComp (unifSpec + spec) _) >>=
        Dy)).run c₁ >>= fun w => Ec w.1 w.2

/-- From the commitment on, in the middle game: the answer `y` is drawn apart from the oracle
and written at `t` only after the second stage. The second component is the flag: the second
stage left an answer at `t`. -/
def afterMidC (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ec : τ → spec.QueryCache → ProbComp ω) : ProbComp (ω × Bool) :=
  ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
      (fun b => (b, (w.2 t).isSome)) <$> Ec w.1 (w.2.cacheQuery t y)

/-- **From the commitment on, the real game and the middle game agree up to the flag, whatever
follows the second stage.** -/
theorem afterRealC_afterMidC (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ec : τ → spec.QueryCache → ProbComp ω) (P : ω → Prop) :
    Pr{let b ← afterRealC t c₁ Dy Ec}[P b] ≤
        Pr{let a ← afterMidC t c₁ Dy Ec}[P a.1] +
          Pr{let a ← afterMidC t c₁ Dy Ec}[a.2 = true] ∧
      Pr{let a ← afterMidC t c₁ Dy Ec}[P a.1] ≤
        Pr{let b ← afterRealC t c₁ Dy Ec}[P b] +
          Pr{let a ← afterMidC t c₁ Dy Ec}[a.2 = true] := by
  rcases hc : c₁ t with _ | u
  · have hreal : afterRealC t c₁ Dy Ec =
        ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => Ec w.1 w.2 := by
      unfold afterRealC
      rw [run_query_bind, QueryImpl.add_apply_inr, QueryImpl.withCaching_run_none _ hc,
        bind_map_left, bind_assoc]
      rfl
    have hy : ∀ y : spec.Range t,
        RelTriple
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
            (fun b => (b, (w.2 t).isSome)) <$> Ec w.1 (w.2.cacheQuery t y))
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => Ec w.1 w.2)
          (fun a b => a.2 = true ∨ a.1 = b) := by
      intro y
      refine relTriple_bind (relTriple_run_until_asked (Dy y) t y c₁) fun p₁ p₂ hR => ?_
      rcases hR with hbad | ⟨h1, h2⟩
      · refine relTriple_post_mono (relTriple_prod
          (P := fun a : ω × Bool => a.2 = true)
          (Q := fun _ => True) (fun a ha => ?_) fun _ _ => trivial) fun _ _ h => Or.inl h.1
        rw [support_map] at ha
        obtain ⟨b, -, rfl⟩ := ha
        exact hbad
      · rw [h2, ← h1]
        have key := relTriple_map
          (f := fun b : ω => (b, (p₁.2 t).isSome)) (g := id)
          (R := fun (a : ω × Bool) (b : ω) => a.2 = true ∨ a.1 = b)
          (relTriple_post_mono (relTriple_refl (Ec p₁.1 (p₁.2.cacheQuery t y)))
            fun a b hab => Or.inr hab)
        rwa [id_map] at key
    rw [hreal]
    unfold afterMidC
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple' _ _ P (hy y)).2
      simpa only [map_bind] using this
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple' _ _ P (hy y)).1
      simpa only [map_bind] using this
  · have hflag : Pr{let a ← afterMidC t c₁ Dy Ec}[a.2 = true] = 1 := by
      refine prEvent_eq_one_of_forall_mem_support _ _ fun a ha => ?_
      unfold afterMidC at ha
      simp only [mem_support_bind_iff, support_map, Set.mem_image] at ha
      obtain ⟨y, -, w, hw, b, -, rfl⟩ := ha
      have hle := le_snd_of_mem_support_run (Dy y) c₁ hw
      change (w.2 t).isSome = true
      rw [hle hc]
      rfl
    rw [hflag]
    exact ⟨(prEvent_le_one _).trans le_add_self, (prEvent_le_one _).trans le_add_self⟩

variable {σ X C : Type}

/-- **The real game, with a test and any continuation.** The first stage leaves a state `s`.
Where `b s` holds, the hidden value is drawn, the oracle is asked at `g s x`, the second stage
runs on the commitment, and `E` follows from the table as it stands. Where it does not, `Else`
follows. -/
def hideRealC (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ) (b : σ → Bool)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω) (c₀ : spec.QueryCache) : ProbComp ω :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    if b z.1 = true then
      samp z.1 >>= fun x =>
        afterRealC (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w c => E z.1 w x c)
    else Else z.1 z.2

/-- **The ideal game, with a test and any continuation.** Where `b s` holds, the commitment is
drawn apart from the oracle and is not written; the second stage runs on it; then the hidden
value is drawn, the table is written at `g s x`, and `E` follows. Where it does not, `Else`
follows, as in the real game. -/
def hideIdealC (g : σ → X → ι) (back : (s : σ) → (x : X) → C → spec.Range (g s x))
    (unif : σ → ProbComp C) (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (b : σ → Bool) (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω) (c₀ : spec.QueryCache) : ProbComp ω :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    if b z.1 = true then
      unif z.1 >>= fun c =>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
          samp z.1 >>= fun x =>
            E z.1 w.1 x (w.2.cacheQuery (g z.1 x) (back z.1 x c))
    else Else z.1 z.2

/-- The middle game, with the flag; the flag is down where the hop is not taken. -/
def hideMidC (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ) (b : σ → Bool)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω) (c₀ : spec.QueryCache) : ProbComp (ω × Bool) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    if b z.1 = true then
      samp z.1 >>= fun x =>
        afterMidC (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w c => E z.1 w x c)
    else (fun a => (a, false)) <$> Else z.1 z.2

/-- **Hiding for a running table, where the hop is taken only in some runs and anything may
follow.** Under the hypotheses of `deferred_hiding_joint` on the first two stages, for a test
`b` of the state the first stage left, a third stage `E` that is any computation from the
table, and a continuation `Else` for the runs in which `b` fails: the probability of any event
of what the two games return differ by at most `q * β`, in both directions. -/
theorem deferred_hiding_cond (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (back : (s : σ) → (x : X) → C → spec.Range (g s x)) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (hback : ∀ s x y, back s x (v s x y) = y)
    (A : OracleComp (unifSpec + spec) σ) (b : σ → Bool)
    (D : σ → C → OracleComp (unifSpec + spec) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (E : σ → τ → X → spec.QueryCache → ProbComp ω)
    (Else : σ → spec.QueryCache → ProbComp ω)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none) (P : ω → Prop) :
    Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideIdealC g back unif samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β ∧
      Pr{let a ← hideIdealC g back unif samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β := by
  -- the real game and the middle game agree up to the flag
  have hstep : Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] ≤
        Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] +
          Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] ∧
      Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] ≤
        Pr{let a ← hideRealC g v samp A b D E Else c₀}[P a] +
          Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] := by
    unfold hideRealC hideMidC
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      by_cases hb : b z.1 = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        simp only [map_bind]
        refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
        exact (afterRealC_afterMidC (g z.1 x) z.2 _ _ P).1
      · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
        exact le_add_right le_rfl
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      by_cases hb : b z.1 = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        simp only [map_bind]
        refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
        exact (afterRealC_afterMidC (g z.1 x) z.2 _ _ P).2
      · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
        exact le_add_right le_rfl
  -- what the middle game returns is what the ideal game returns
  have hmid : Pr{let a ← hideMidC g v samp A b D E Else c₀}[P a.1] =
      Pr{let a ← hideIdealC g back unif samp A b D E Else c₀}[P a] := by
    unfold hideMidC hideIdealC afterMidC
    simp only [map_bind]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    by_cases hb : b z.1 = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      simp only [map_bind, Functor.map_map]
      have h := prEvent_defer_hidden g v unif hv z.1 (samp z.1)
        (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
        (fun x c w => (fun a => P a) <$>
          E z.1 w.1 x (w.2.cacheQuery (g z.1 x) (back z.1 x c)))
      simp only [hback] at h
      exact h
    · rw [ite_eq_right hb, ite_eq_right hb, Functor.map_map]
  -- the flag of the middle game: the second stage asked at the hidden input
  have hflag : Pr{let a ← hideMidC g v samp A b D E Else c₀}[a.2 = true] ≤
      (q : ℝ≥0∞) * β := by
    let A' : OracleComp (unifSpec + spec) σ :=
      A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c
    have hA' : IsQueryBoundP A' (fun t => Sum.elim (fun _ => false) counted t = true) q := hAD
    have key := hidden_input_fresh_of_input_guess counted g hcounted samp β hβ A' hA' c₀
    refine le_trans ?_ key
    have hrun : (simulateQ (unifFwdImpl spec + spec.randomOracle) A').run c₀ =
        (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
          unif z.1 >>= fun c =>
            (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
              pure (z.1, w.2) := by
      simp only [A', simulateQ_bind, StateT.run_bind, roSim.run_liftM, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    rw [hrun]
    unfold hideMidC afterMidC
    simp only [map_bind, bind_assoc, pure_bind, hc₀, true_and]
    refine prEvent_bind_mono_of_support _ _ _ fun z _ => ?_
    by_cases hb : b z.1 = true
    · rw [ite_eq_left hb]
      simp only [map_bind, Functor.map_map]
      refine le_of_eq ?_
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
    · rw [ite_eq_right hb, Functor.map_map]
      refine le_trans (le_of_eq ?_) zero_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun a _ ha => ?_
      exact Bool.false_ne_true ha
  rw [hmid] at hstep
  exact ⟨hstep.1.trans (add_le_add le_rfl hflag), hstep.2.trans (add_le_add le_rfl hflag)⟩

end Hiding

end Group101Proof
