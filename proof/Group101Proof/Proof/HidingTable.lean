import Group101Proof.Proof.HidingJoint

/-!
# Hiding, for an event of the outcome and the final table together

`Proof/Plan.md`, section 7.4, part a. Two bad events are taken off in the real game: two
commitments with one answer, and an opening that was not asked before its commitment. Both are
read on the final table of the hash. The forgery in a run without them must be followed through
the hops, so each hop must keep the probability of an event of what the game returns and of
the table it ends with. `deferred_hiding_joint` speaks of the outcome `true` alone.

Here the third stage returns a value of any type, and the two games return it with the final
table. `deferred_hiding_table` is `deferred_hiding_joint` for every event of that pair. The
argument is the same: where the second stage did not ask at the hidden input, the coupled runs
return the same value and end with the same table, since the table of the game that writes the
answer late is then the table of the game that asked for it.

`commitR_hiding_table` and `commitT_hiding_table` are the two cases of the ceremony.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

/-- **Two games coupled up to a flag, for any event.** The first game returns a value and a
flag, the second a value. If they can be coupled so that the flag is raised or the values
agree, the probabilities of any event of the value differ by at most the probability of the
flag, in both directions. -/
theorem prEvent_le_add_flag_of_relTriple' {α : Type} (mx : ProbComp (α × Bool))
    (my : ProbComp α) (P : α → Prop)
    (h : RelTriple mx my (fun a b => a.2 = true ∨ a.1 = b)) :
    Pr{let a ← mx}[P a.1] ≤ Pr{let b ← my}[P b] + Pr{let a ← mx}[a.2 = true] ∧
      Pr{let b ← my}[P b] ≤ Pr{let a ← mx}[P a.1] + Pr{let a ← mx}[a.2 = true] := by
  constructor
  · refine (prEvent_le_prEvent_add_prEvent_and_not mx (fun a => P a.1)
      (fun a => a.2 = true)).trans ?_
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    refine prEvent_le_of_relTriple h fun a b hR ha => ?_
    rcases hR with hR | hR
    · exact absurd hR ha.2
    · rw [← hR]
      exact ha.1
  · refine le_trans ?_ (prEvent_or_le mx (fun a => P a.1) (fun a => a.2 = true))
    refine prEvent_le_of_relTriple (relTriple_symm h) fun b a hR hb => ?_
    rcases hR with hR | hR
    · exact Or.inr hR
    · exact Or.inl (by rw [hR]; exact hb)

section Hiding

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {τ ω : Type}

/-- From the commitment on, in the real game, with the final table: the oracle is asked at
`t`, the second stage runs on the answer, and the third stage runs from the table the second
stage left. -/
def afterRealT (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) ω) : ProbComp (ω × spec.QueryCache) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle)
      ((liftM ((unifSpec + spec).query (Sum.inr t)) : OracleComp (unifSpec + spec) _) >>=
        Dy)).run c₁ >>= fun w =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run w.2

/-- From the commitment on, in the middle game, with the final table: the answer `y` is drawn
apart from the oracle and written at `t` only before the third stage. The second component is
the flag: the second stage left an answer at `t`. -/
def afterMidT (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) ω) : ProbComp ((ω × spec.QueryCache) × Bool) :=
  ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
      (fun b => (b, (w.2 t).isSome)) <$>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run (w.2.cacheQuery t y)

/-- **From the commitment on, the real game and the middle game agree up to the flag, for every
event of the value and the final table.** -/
theorem afterRealT_afterMidT (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) ω) (P : ω × spec.QueryCache → Prop) :
    Pr{let b ← afterRealT t c₁ Dy Ey}[P b] ≤
        Pr{let a ← afterMidT t c₁ Dy Ey}[P a.1] +
          Pr{let a ← afterMidT t c₁ Dy Ey}[a.2 = true] ∧
      Pr{let a ← afterMidT t c₁ Dy Ey}[P a.1] ≤
        Pr{let b ← afterRealT t c₁ Dy Ey}[P b] +
          Pr{let a ← afterMidT t c₁ Dy Ey}[a.2 = true] := by
  rcases hc : c₁ t with _ | u
  · -- the input has no answer yet: the oracle's answer is a fresh draw
    have hreal : afterRealT t c₁ Dy Ey =
        ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run w.2 := by
      unfold afterRealT
      rw [run_query_bind, QueryImpl.add_apply_inr, QueryImpl.withCaching_run_none _ hc,
        bind_map_left, bind_assoc]
      rfl
    have hy : ∀ y : spec.Range t,
        RelTriple
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
            (fun b => (b, (w.2 t).isSome)) <$>
              (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run
                (w.2.cacheQuery t y))
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run w.2)
          (fun a b => a.2 = true ∨ a.1 = b) := by
      intro y
      refine relTriple_bind (relTriple_run_until_asked (Dy y) t y c₁) fun p₁ p₂ hR => ?_
      rcases hR with hbad | ⟨h1, h2⟩
      · refine relTriple_post_mono (relTriple_prod
          (P := fun a : (ω × spec.QueryCache) × Bool => a.2 = true)
          (Q := fun _ => True) (fun a ha => ?_) fun _ _ => trivial) fun _ _ h => Or.inl h.1
        rw [support_map] at ha
        obtain ⟨b, -, rfl⟩ := ha
        exact hbad
      · rw [h2, ← h1]
        have key := relTriple_map
          (f := fun b : ω × spec.QueryCache => (b, (p₁.2 t).isSome)) (g := id)
          (R := fun (a : (ω × spec.QueryCache) × Bool) (b : ω × spec.QueryCache) =>
            a.2 = true ∨ a.1 = b)
          (relTriple_post_mono (relTriple_refl
            ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey p₁.1)).run
              (p₁.2.cacheQuery t y))) fun a b hab => Or.inr hab)
        rwa [id_map] at key
    rw [hreal]
    unfold afterMidT
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple' _ _ P (hy y)).2
      simpa only [map_bind] using this
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple' _ _ P (hy y)).1
      simpa only [map_bind] using this
  · -- the input has an answer already: the flag is raised in every run
    have hflag : Pr{let a ← afterMidT t c₁ Dy Ey}[a.2 = true] = 1 := by
      refine prEvent_eq_one_of_forall_mem_support _ _ fun a ha => ?_
      unfold afterMidT at ha
      simp only [mem_support_bind_iff, support_map, Set.mem_image] at ha
      obtain ⟨y, -, w, hw, b, -, rfl⟩ := ha
      have hle := le_snd_of_mem_support_run (Dy y) c₁ hw
      change (w.2 t).isSome = true
      rw [hle hc]
      rfl
    rw [hflag]
    exact ⟨(prEvent_le_one _).trans le_add_self, (prEvent_le_one _).trans le_add_self⟩

variable {σ X C : Type}

/-- **The real game, with the final table.** As `hideReal`, with a third stage that returns a
value of any type; the game returns that value and the table it ends with. -/
def hideRealT (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) ω) (c₀ : spec.QueryCache) :
    ProbComp (ω × spec.QueryCache) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    samp z.1 >>= fun x =>
      afterRealT (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w => E z.1 w x)

/-- **The ideal game, with the final table.** As `hideIdeal`: the commitment is drawn apart
from the oracle, the hidden value after the second stage, and the table is then written at the
input built from it. The game returns the value of the third stage and the final table. -/
def hideIdealT (g : σ → X → ι) (back : (s : σ) → (x : X) → C → spec.Range (g s x))
    (unif : σ → ProbComp C) (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) ω) (c₀ : spec.QueryCache) :
    ProbComp (ω × spec.QueryCache) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    unif z.1 >>= fun c =>
      (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
        samp z.1 >>= fun x =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) (E z.1 w.1 x)).run
            (w.2.cacheQuery (g z.1 x) (back z.1 x c))

/-- The middle game with the final table. -/
def hideMidT (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) ω) (c₀ : spec.QueryCache) :
    ProbComp ((ω × spec.QueryCache) × Bool) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    samp z.1 >>= fun x =>
      afterMidT (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w => E z.1 w x)

/-- **Hiding for a running table, for an event of the value and the final table.** Under the
hypotheses of `deferred_hiding_joint`, with a third stage that returns a value of any type: the
probability of any event `P` of that value and of the final table, in the real game and in the
ideal game, differ by at most `q * β`, in both directions. -/
theorem deferred_hiding_table (counted : ι → Bool) (g : σ → X → ι)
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
    (E : σ → τ → X → OracleComp (unifSpec + spec) ω)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none)
    (P : ω × spec.QueryCache → Prop) :
    Pr{let b ← hideRealT g v samp A D E c₀}[P b] ≤
        Pr{let b ← hideIdealT g back unif samp A D E c₀}[P b] + (q : ℝ≥0∞) * β ∧
      Pr{let b ← hideIdealT g back unif samp A D E c₀}[P b] ≤
        Pr{let b ← hideRealT g v samp A D E c₀}[P b] + (q : ℝ≥0∞) * β := by
  -- the real game and the middle game agree up to the flag
  have hstep : Pr{let b ← hideRealT g v samp A D E c₀}[P b] ≤
        Pr{let a ← hideMidT g v samp A D E c₀}[P a.1] +
          Pr{let a ← hideMidT g v samp A D E c₀}[a.2 = true] ∧
      Pr{let a ← hideMidT g v samp A D E c₀}[P a.1] ≤
        Pr{let b ← hideRealT g v samp A D E c₀}[P b] +
          Pr{let a ← hideMidT g v samp A D E c₀}[a.2 = true] := by
    unfold hideRealT hideMidT
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
      exact (afterRealT_afterMidT (g z.1 x) z.2 _ _ P).1
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
      refine prEvent_bind_le_add_of_support _ _ _ _ fun x _ => ?_
      exact (afterRealT_afterMidT (g z.1 x) z.2 _ _ P).2
  -- the value and the table of the middle game are those of the ideal game
  have hmid : Pr{let a ← hideMidT g v samp A D E c₀}[P a.1] =
      Pr{let b ← hideIdealT g back unif samp A D E c₀}[P b] := by
    unfold hideMidT hideIdealT afterMidT
    simp only [map_bind, Functor.map_map]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    have h := prEvent_defer_hidden g v unif hv z.1 (samp z.1)
      (fun c => (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2)
      (fun x c w => (fun b => P b) <$>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (E z.1 w.1 x)).run
          (w.2.cacheQuery (g z.1 x) (back z.1 x c)))
    simp only [hback] at h
    exact h
  -- the flag of the middle game: the second stage asked at the hidden input
  have hflag : Pr{let a ← hideMidT g v samp A D E c₀}[a.2 = true] ≤
      (q : ℝ≥0∞) * β := by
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
    unfold hideMidT afterMidT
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

/-- The real game of the honest random string, with the final table. -/
def commitRRealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (A : OracleComp (World S) σ)
    (D : σ → B32 → OracleComp (World S) τ) (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideRealT (spec := S.roSpec + cerSpec S)
          (fun s r => commitRInput S h (ctxOf s) r) (fun _ _ (y : B32) => y)
          (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- The ideal game of the honest random string, with the final table: the commitment is 32
uniform bytes, and the string is drawn after the second stage. -/
def commitRIdealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (A : OracleComp (World S) σ)
    (D : σ → B32 → OracleComp (World S) τ) (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideIdealT (spec := S.roSpec + cerSpec S)
          (fun s r => commitRInput S h (ctxOf s) r) (fun _ _ (c : B32) => c)
          (fun _ => ($ᵗ B32 : ProbComp B32)) (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- The real game of the honest partial public key, with the final table. -/
def commitTRealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ)
    (E : σ → τ → S.Piece → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideRealT (spec := S.roSpec + cerSpec S)
          (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ (y : B32) => y)
          (fun _ => S.dealerPiece) A D E c₀

/-- The ideal game of the honest partial public key, with the final table: the commitment is
32 uniform bytes, and the piece is drawn after the second stage. -/
def commitTIdealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ)
    (E : σ → τ → S.Piece → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideIdealT (spec := S.roSpec + cerSpec S)
          (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ (c : B32) => c)
          (fun _ => ($ᵗ B32 : ProbComp B32)) (fun _ => S.dealerPiece) A D E c₀

/-- **The commitment to the honest random string hides it, for an event of the value and the
final table** (hop G3). As `commitR_hiding_joint`, with a third stage of any type. -/
theorem commitR_hiding_table (h : Party) {σ τ ω : Type} (ctxOf : σ → B64)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s r, c₀ (commitRInput S h (ctxOf s) r) = none)
    (P : ω × (S.roSpec + cerSpec S).QueryCache → Prop) :
    Pr{let b ← commitRRealT S h ctxOf A D E c₀}[P b] ≤
        Pr{let b ← commitRIdealT S h ctxOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← commitRIdealT S h ctxOf A D E c₀}[P b] ≤
        Pr{let b ← commitRRealT S h ctxOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  deferred_hiding_table (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s r => commitRInput S h (ctxOf s) r) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _ (fun s t => commitRInput_guess S h (ctxOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A D hAD E c₀ hc₀ P

/-- **The commitment to the honest partial public key hides it, for an event of the value and
the final table** (hop G7). As `commitT_hiding_joint`, with a third stage of any type. -/
theorem commitT_hiding_table (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (E : σ → τ → S.Piece → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s p, c₀ (commitTPieceInput S h (ctxOf s) (rhoOf s) p) = none)
    (P : ω × (S.roSpec + cerSpec S).QueryCache → Prop) :
    Pr{let b ← commitTRealT S h ctxOf rhoOf A D E c₀}[P b] ≤
        Pr{let b ← commitTIdealT S h ctxOf rhoOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * partialKeyGuess S ∧
      Pr{let b ← commitTIdealT S h ctxOf rhoOf A D E c₀}[P b] ≤
        Pr{let b ← commitTRealT S h ctxOf rhoOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * partialKeyGuess S :=
  deferred_hiding_table (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ => rfl)
    (fun _ => S.dealerPiece) _
    (fun s t => commitTPieceInput_guess S h (ctxOf s) (rhoOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A D hAD E c₀ hc₀ P

/-- The input of the seed of the honest piece, from the private value. -/
def keygenInput (h : Party) (ctx : B64) (r : Party → B32) (k : B32) :
    (S.roSpec + cerSpec S).Domain :=
  .inr (.keygen ctx h k r)

/-- A uniform private value gives a stated input of the seed with probability at most
`1 / 2^256`. -/
theorem keygenInput_guess (h : Party) (ctx : B64) (r : Party → B32)
    (t : (S.roSpec + cerSpec S).Domain) :
    Pr{let k ← ($ᵗ B32 : ProbComp B32)}[keygenInput S h ctx r k = t] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine prEvent_input_le_of_injective (σ := Unit) (fun _ k => keygenInput S h ctx r k)
    (fun _ x y hxy => ?_) (fun _ => ($ᵗ B32 : ProbComp B32)) _ (fun _ x => ?_) () t
  · have h1 : HashQuery.keygen (S := S) ctx h x r = HashQuery.keygen ctx h y r :=
      Sum.inr.inj hxy
    injection h1
  · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast]

/-- The real game of the private value, with the final table: the seed of the piece is the
answer of `H` at the input that holds the private value. -/
def keygenRealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (rOf : σ → Party → B32)
    (A : OracleComp (World S) σ) (D : σ → B64 → OracleComp (World S) τ)
    (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideRealT (spec := S.roSpec + cerSpec S)
          (fun s k => keygenInput S h (ctxOf s) (rOf s) k) (fun _ _ (y : B64) => y)
          (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- The ideal game of the private value, with the final table: the seed is 64 uniform bytes,
and the private value is drawn after the second stage. -/
def keygenIdealT (h : Party) {σ τ ω : Type} (ctxOf : σ → B64) (rOf : σ → Party → B32)
    (A : OracleComp (World S) σ) (D : σ → B64 → OracleComp (World S) τ)
    (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    ProbComp (ω × (S.roSpec + cerSpec S).QueryCache) :=
  hideIdealT (spec := S.roSpec + cerSpec S)
          (fun s k => keygenInput S h (ctxOf s) (rOf s) k) (fun _ _ (c : B64) => c)
          (fun _ => ($ᵗ B64 : ProbComp B64)) (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- **The seed of the honest piece hides the private value, for an event of the value and the
final table** (hop G6). The first stage fixes a context and the three random strings. In the
real game the private value is drawn and the seed is the answer of `H` at its input. In the
ideal game the seed is 64 uniform bytes that are not written into the table; the second stage
runs on them; only then is the private value drawn and the table given the seed as its answer.
With at most `q` queries to `H` in the first two stages, the two games differ by at most
`q / 2^256` in the probability of any event of the value and the final table. -/
theorem keygen_hiding_table (h : Party) {σ τ ω : Type} (ctxOf : σ → B64)
    (rOf : σ → Party → B32)
    (A : OracleComp (World S) σ) (D : σ → B64 → OracleComp (World S) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B64 : ProbComp B64) : OracleComp (World S) B64) >>= fun c =>
        (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (E : σ → τ → B32 → OracleComp (World S) ω)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s k, c₀ (keygenInput S h (ctxOf s) (rOf s) k) = none)
    (P : ω × (S.roSpec + cerSpec S).QueryCache → Prop) :
    Pr{let b ← keygenRealT S h ctxOf rOf A D E c₀}[P b] ≤
        Pr{let b ← keygenIdealT S h ctxOf rOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← keygenIdealT S h ctxOf rOf A D E c₀}[P b] ≤
        Pr{let b ← keygenRealT S h ctxOf rOf A D E c₀}[P b] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  deferred_hiding_table (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s k => keygenInput S h (ctxOf s) (rOf s) k) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _
    (fun s t => keygenInput_guess S h (ctxOf s) (rOf s) t)
    (fun _ _ (y : B64) => y) (fun _ _ (c : B64) => c) (fun _ => ($ᵗ B64 : ProbComp B64))
    (fun _ _ => by
      change ((fun y : B64 => y) <$> ($ᵗ B64 : ProbComp B64)) =ᵈ ($ᵗ B64 : ProbComp B64)
      rw [id_map']) (fun _ _ _ => rfl) A D hAD E c₀ hc₀ P

end Ceremony

end Group101Proof
