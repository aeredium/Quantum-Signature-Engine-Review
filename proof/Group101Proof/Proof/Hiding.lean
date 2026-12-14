import Group101Proof.Proof.CeremonyHash
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# Hiding for a running table, with private coins and a hidden value that need not be uniform

`Proof/Plan.md`, R2. A first stage runs with private coins and a lazily sampled random oracle
and leaves a state `s` and a table. A value `x` is drawn, by a draw that gives each single value
probability at most `β`; the oracle is asked at an input `g s x` built from it, and the answer,
the commitment, is handed to a second stage `D`, which is not given `x`. Later `x` is revealed
and a third stage `E` runs on.

`deferred_hiding` says that this game is, up to `(q₁ + q₂) * β` in the probability of any
outcome and in both directions, the game in which the commitment is a value drawn apart from
the oracle and not written into the table, `x` is drawn only after the second stage, and the
table is then given the commitment as its answer at `g s x`. `q₁` and `q₂` bound the counted
queries of the first and of the second stage. The third stage is not bounded.

`running_hiding` is the case without a third stage: the second stage cannot tell the oracle's
answer at `g s x` from an independent value that is not written into the table.

`commitR_hiding` and `commitT_hiding` are the two cases of the ceremony: the commitment to the
honest random string (hop G3, uniform 32 bytes, `β = 1 / 2^256`) and the commitment to the
honest partial public key (hop G7, the dealer's draw, `β = partialKeyGuess`).

The argument: the run of the second stage from a table that holds the answer at `g s x` and
its run from the table without it are the same until the second stage asks at `g s x`
(the library's coupling up to a bad event), and a stage that is not given `x` asks there with
probability at most its number of queries times `β` (`hidden_input_fresh_of_unpredictable`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open OracleComp.ProgramLogic.Relational

section Coupling

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- **One step, coupled until the hidden input is asked.** Two tables differ only in that the
second also holds the answer `y` at the input `x`, which the first does not hold. One step of
the oracle with private coins from each can be coupled so that either the first table now holds
an answer at `x`, or both steps return the same value and the two new tables still differ only
by the entry `y` at `x`. -/
theorem relTriple_step_until_asked (x : ι) (y : spec.Range x) (t : (unifSpec + spec).Domain)
    (s₁ s₂ : spec.QueryCache) (hR : s₂ = s₁.cacheQuery x y) (hbad : ¬ (s₁ x).isSome) :
    RelTriple (((unifFwdImpl spec + spec.randomOracle) t).run s₁)
      (((unifFwdImpl spec + spec.randomOracle) t).run s₂)
      (fun p₁ p₂ => (p₁.2 x).isSome ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.cacheQuery x y)) := by
  have hx : s₁ x = none := by simpa using hbad
  rcases t with i | t
  · -- a private coin: the same draw on both sides, and the tables stay as they are
    rw [QueryImpl.add_apply_inl, unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM,
      StateT.run_liftM, bind_pure_comp, bind_pure_comp]
    refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun a b hab => Or.inr ?_)
    cases hab
    exact ⟨rfl, hR⟩
  · rw [QueryImpl.add_apply_inr]
    by_cases htx : t = x
    · subst htx
      refine relTriple_post_mono (relTriple_prod (P := fun p => (p.2 t).isSome)
        (Q := fun _ => True) (fun a ha => ?_) fun _ _ => trivial) fun _ _ h => Or.inl h.1
      rw [QueryImpl.withCaching_run_none _ hx, support_map] at ha
      obtain ⟨u, _, rfl⟩ := ha
      simp
    · have hst : s₂ t = s₁ t := by rw [hR, QueryCache.cacheQuery_of_ne _ _ htx]
      cases ht : s₁ t with
      | some v =>
        rw [QueryImpl.withCaching_run_some _ ht, QueryImpl.withCaching_run_some _ (hst.trans ht)]
        exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
      | none =>
        rw [QueryImpl.withCaching_run_none _ ht, QueryImpl.withCaching_run_none _ (hst.trans ht)]
        refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun a b hab => Or.inr ?_)
        cases hab
        refine ⟨rfl, ?_⟩
        subst hR
        exact QueryCache.cacheQuery_comm s₁ (Ne.symm htx) y a

/-- An answered input stays answered through one step. -/
theorem isSome_step_of_isSome (x : ι) (t : (unifSpec + spec).Domain) (s : spec.QueryCache)
    (hs : (s x).isSome) (z : (unifSpec + spec).Range t × spec.QueryCache)
    (hz : z ∈ support (((unifFwdImpl spec + spec.randomOracle) t).run s)) : (z.2 x).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  rw [le_snd_of_mem_support_step t s hz hu]
  rfl

/-- **A run, coupled until the hidden input is asked.** The run of a program from a table
without an answer at `x` and its run from the same table with the answer `y` written at `x` can
be coupled so that either the first run ends with an answer at `x` in its table, or both return
the same value and the final tables still differ only by the entry `y` at `x`. -/
theorem relTriple_run_until_asked {α : Type} (oa : OracleComp (unifSpec + spec) α) (x : ι)
    (y : spec.Range x) (c : spec.QueryCache) :
    RelTriple ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c)
      ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run (c.cacheQuery x y))
      (fun p₁ p₂ => (p₁.2 x).isSome ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.cacheQuery x y)) :=
  relTriple_simulateQ_run_until_bad _ _ (fun s₁ s₂ => s₂ = s₁.cacheQuery x y)
    (fun s₁ => (s₁ x).isSome) oa
    (fun t s₁ s₂ hR hb => relTriple_step_until_asked x y t s₁ s₂ hR hb)
    (fun t s hb z hz => isSome_step_of_isSome x t s hb z hz) c (c.cacheQuery x y) (Or.inr rfl)

end Coupling

/-- **Two games coupled up to a flag.** The first game returns an outcome and a flag, the second
an outcome. If they can be coupled so that the flag is raised or the outcomes agree, the
probabilities of the outcome `true` differ by at most the probability of the flag, in both
directions. -/
theorem prEvent_le_add_flag_of_relTriple (mx : ProbComp (Bool × Bool)) (my : ProbComp Bool)
    (h : RelTriple mx my (fun a b => a.2 = true ∨ a.1 = b)) :
    Pr{let a ← mx}[a.1 = true] ≤ Pr{let b ← my}[b = true] + Pr{let a ← mx}[a.2 = true] ∧
      Pr{let b ← my}[b = true] ≤ Pr{let a ← mx}[a.1 = true] + Pr{let a ← mx}[a.2 = true] := by
  constructor
  · refine (prEvent_le_prEvent_add_prEvent_and_not mx (fun a => a.1 = true)
      (fun a => a.2 = true)).trans ?_
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    refine prEvent_le_of_relTriple h fun a b hR ha => ?_
    rcases hR with hR | hR
    · exact absurd hR ha.2
    · rw [← hR]
      exact ha.1
  · refine le_trans ?_ (prEvent_or_le mx (fun a => a.1 = true) (fun a => a.2 = true))
    refine prEvent_le_of_relTriple (relTriple_symm h) fun b a hR hb => ?_
    rcases hR with hR | hR
    · exact Or.inr hR
    · exact Or.inl (hR.trans hb)

/-! ## Small rules for events of programs that end in a proposition -/

/-- A split of a continuation event into two others on the possible outputs survives a common
draw. -/
theorem prEvent_bind_le_add_of_support {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + prEvent (k a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= k) := by
  have key := prEvent_bind_le_add_of_forall_le_of_support mx f g k id id id
    (fun a ha => by simpa using h a ha)
  simpa using key

/-- An event that does not read the outcome of a draw has the probability it has without the
draw. -/
theorem prEvent_map_const {α : Type} (mx : ProbComp α) (P : Prop) :
    prEvent ((fun _ => P) <$> mx) = prEvent (pure P : ProbComp Prop) := by
  rw [map_eq_bind_pure_comp]
  exact OracleComp.prEvent_bind_const mx (pure P)

section Hiding

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {τ : Type}

/-- From the commitment on, in the real game: the oracle is asked at `t`, the second stage runs
on the answer, and the third stage runs from the table the second stage left. -/
def afterReal (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) Bool) : ProbComp Bool :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle)
      ((liftM ((unifSpec + spec).query (Sum.inr t)) : OracleComp (unifSpec + spec) _) >>=
        Dy)).run c₁ >>= fun w =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run' w.2

/-- From the commitment on, in the middle game: the answer `y` is drawn apart from the oracle
and is not written into the table while the second stage runs; it is written at `t` before
the third stage. The second component is the flag: the second stage left an answer at `t`. -/
def afterMid (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) Bool) : ProbComp (Bool × Bool) :=
  ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
      (fun b => (b, (w.2 t).isSome)) <$>
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run' (w.2.cacheQuery t y)

/-- **From the commitment on, the real game and the middle game agree up to the flag.** -/
theorem afterReal_afterMid (t : ι) (c₁ : spec.QueryCache)
    (Dy : spec.Range t → OracleComp (unifSpec + spec) τ)
    (Ey : τ → OracleComp (unifSpec + spec) Bool) :
    Pr{let b ← afterReal t c₁ Dy Ey}[b = true] ≤
        Pr{let a ← afterMid t c₁ Dy Ey}[a.1 = true] +
          Pr{let a ← afterMid t c₁ Dy Ey}[a.2 = true] ∧
      Pr{let a ← afterMid t c₁ Dy Ey}[a.1 = true] ≤
        Pr{let b ← afterReal t c₁ Dy Ey}[b = true] +
          Pr{let a ← afterMid t c₁ Dy Ey}[a.2 = true] := by
  rcases hc : c₁ t with _ | u
  · -- the input has no answer yet: the oracle's answer is a fresh draw
    have hreal : afterReal t c₁ Dy Ey =
        ($ᵗ spec.Range t : ProbComp (spec.Range t)) >>= fun y =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run' w.2 := by
      unfold afterReal
      rw [run_query_bind, QueryImpl.add_apply_inr, QueryImpl.withCaching_run_none _ hc,
        bind_map_left, bind_assoc]
      rfl
    have hy : ∀ y : spec.Range t,
        RelTriple
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run c₁ >>= fun w =>
            (fun b => (b, (w.2 t).isSome)) <$>
              (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run'
                (w.2.cacheQuery t y))
          ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Dy y)).run (c₁.cacheQuery t y) >>=
            fun w => (simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey w.1)).run' w.2)
          (fun a b => a.2 = true ∨ a.1 = b) := by
      intro y
      refine relTriple_bind (relTriple_run_until_asked (Dy y) t y c₁) fun p₁ p₂ hR => ?_
      rcases hR with hbad | ⟨h1, h2⟩
      · refine relTriple_post_mono (relTriple_prod (P := fun a : Bool × Bool => a.2 = true)
          (Q := fun _ => True) (fun a ha => ?_) fun _ _ => trivial) fun _ _ h => Or.inl h.1
        rw [support_map] at ha
        obtain ⟨b, -, rfl⟩ := ha
        exact hbad
      · rw [h2, ← h1]
        have key := relTriple_map (f := fun b : Bool => (b, (p₁.2 t).isSome)) (g := id)
          (R := fun (a : Bool × Bool) (b : Bool) => a.2 = true ∨ a.1 = b)
          (relTriple_post_mono (relTriple_refl
            ((simulateQ (unifFwdImpl spec + spec.randomOracle) (Ey p₁.1)).run'
              (p₁.2.cacheQuery t y))) fun a b hab => Or.inr hab)
        rwa [id_map] at key
    rw [hreal]
    unfold afterMid
    simp only [map_bind]
    constructor
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple _ _ (hy y)).2
      simpa only [map_bind] using this
    · refine prEvent_bind_le_add_of_support _ _ _ _ fun y _ => ?_
      have := (prEvent_le_add_flag_of_relTriple _ _ (hy y)).1
      simpa only [map_bind] using this
  · -- the input has an answer already: the flag is raised in every run
    have hflag : Pr{let a ← afterMid t c₁ Dy Ey}[a.2 = true] = 1 := by
      refine prEvent_eq_one_of_forall_mem_support _ _ fun a ha => ?_
      unfold afterMid at ha
      simp only [mem_support_bind_iff, support_map, Set.mem_image] at ha
      obtain ⟨y, -, w, hw, b, -, rfl⟩ := ha
      have hle := le_snd_of_mem_support_run (Dy y) c₁ hw
      change (w.2 t).isSome = true
      rw [hle hc]
      rfl
    rw [hflag]
    exact ⟨(prEvent_le_one _).trans le_add_self, (prEvent_le_one _).trans le_add_self⟩

variable {σ X C : Type}

/-- **The real game.** The first stage `A` runs from the table `c₀` and leaves a state `s`. The
hidden value `x` is drawn. The oracle is asked at `g s x`; its answer, read as a commitment by
`v`, is handed with `s` to the second stage `D`. Then the third stage `E` is given `x` and what
the second stage returned, and runs from the table as it stands. -/
def hideReal (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) Bool) (c₀ : spec.QueryCache) :
    ProbComp Bool :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    samp z.1 >>= fun x =>
      afterReal (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w => E z.1 w x)

/-- **The ideal game.** The commitment is drawn by `unif s`, apart from the oracle, and is not
written into the table. The second stage runs on it. Only then is the hidden value `x` drawn;
the table is given the commitment, read back as an answer by `back`, at `g s x`; and the third
stage runs. -/
def hideIdeal (g : σ → X → ι) (back : (s : σ) → (x : X) → C → spec.Range (g s x))
    (unif : σ → ProbComp C) (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) Bool) (c₀ : spec.QueryCache) :
    ProbComp Bool :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    unif z.1 >>= fun c =>
      (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run z.2 >>= fun w =>
        samp z.1 >>= fun x =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) (E z.1 w.1 x)).run'
            (w.2.cacheQuery (g z.1 x) (back z.1 x c))

/-- The middle game: the real game with `afterMid` in the place of `afterReal`. -/
def hideMid (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) τ)
    (E : σ → τ → X → OracleComp (unifSpec + spec) Bool) (c₀ : spec.QueryCache) :
    ProbComp (Bool × Bool) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    samp z.1 >>= fun x =>
      afterMid (g z.1 x) z.2 (fun y => D z.1 (v z.1 x y)) (fun w => E z.1 w x)

/-- **An input built from a hidden value has no answer yet, when the input is hard to guess.**
As `hidden_input_fresh_of_unpredictable`, without asking that the input determines the hidden
value: `β` bounds the probability that the input `g s x` built from the drawn value is a given
input. After a first stage with at most `q` counted queries, the probability that the input
has an answer the stage caused is at most `q * β`. -/
theorem hidden_input_fresh_of_input_guess (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (A : OracleComp (unifSpec + spec) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀
       let x ← samp z.1}[c₀ (g z.1 x) = none ∧ (z.2 (g z.1 x)).isSome] ≤ (q : ℝ≥0∞) * β := by
  classical
  refine prEvent_bind_dep_le _ _ _ fun z hz => ?_
  have hcount := newKeys_encard_le counted hq c₀ hz
  have hfin : (newKeys counted c₀ z.2).Finite := Set.finite_of_encard_le_coe hcount
  have hF : hfin.toFinset.card ≤ q := by
    rw [hfin.encard_eq_coe_toFinset_card] at hcount
    exact_mod_cast hcount
  refine le_trans (prEvent_mono_of_support _ _ (fun x => ∃ t ∈ hfin.toFinset, g z.1 x = t)
    fun x _ hx => ⟨g z.1 x, hfin.mem_toFinset.mpr ⟨hcounted z.1 x, hx⟩, rfl⟩) ?_
  refine (prEvent_exists_finset_le_card_mul hfin.toFinset (samp z.1) (fun t x => g z.1 x = t)
    fun t _ => hβ z.1 t).trans ?_
  gcongr

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- Where the input determines the hidden value, an input is as hard to guess as the value. -/
theorem prEvent_input_le_of_injective (g : σ → X → ι) (hg : ∀ s, Function.Injective (g s))
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s x, Pr{let y ← samp s}[y = x] ≤ β)
    (s : σ) (t : ι) : Pr{let x ← samp s}[g s x = t] ≤ β := by
  by_cases ht : ∃ x₀, g s x₀ = t
  · obtain ⟨x₀, rfl⟩ := ht
    exact le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => hg s hx) (hβ s x₀)
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx => ?_) zero_le
    exact ht ⟨x, hx⟩

omit [DecidableEq ι] in
/-- **The hidden value may be drawn after the second stage, once the commitment is a draw of
its own.** For a fixed state: drawing `x`, then the answer `y`, running `W` on the commitment
`v s x y` and ending with `G`, is the same as drawing the commitment by `unif s`, running `W`,
and drawing `x` last, when the commitment of a uniform answer has the distribution of `unif s`
whatever `x` is. -/
theorem prEvent_defer_hidden {ω : Type} (g : σ → X → ι)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (s : σ) (sampx : ProbComp X) (W : C → ProbComp ω) (G : X → C → ω → ProbComp Prop) :
    prEvent (sampx >>= fun x =>
        ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
          W (v s x y) >>= fun w => G x (v s x y) w) =
      prEvent (unif s >>= fun c => W c >>= fun w => sampx >>= fun x => G x c w) := by
  have h1 : ∀ x : X,
      prEvent (($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x))) >>= fun y =>
          W (v s x y) >>= fun w => G x (v s x y) w) =
        prEvent (unif s >>= fun c => W c >>= fun w => G x c w) := by
    intro x
    have h := ((hv s x).bind_left fun c => W c >>= fun w => G x c w).prEvent_eq id
    simp only [id_map, bind_map_left] at h
    exact h
  rw [OracleComp.prEvent_bind_congr_of_support _ _ _ fun x _ => h1 x, prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
  exact prEvent_bind_bind_swap _ _ _

/-- **Hiding for a running table, with the hidden value deferred** (`Proof/Plan.md`, R2).
`counted` marks the inputs whose queries are counted. The first stage `A` makes at most `q₁`
counted queries and is run from a table `c₀` that holds no answer at any input `g s x`. The
hidden value is drawn by `samp s`, and `β` bounds the probability that the input `g s x` built
from it is a given input; the input need not determine `x`. The inputs `g s x` are counted. The
commitment of a uniform answer at `g s x`,
read by `v`, has the distribution of `unif s` whatever `x` is, and `back` reads a commitment
back as the answer. The second stage `D`, which is given the state and the commitment and not
`x`, makes at most `q₂` counted queries. The third stage `E` is any program.

Then the probability of the outcome `true` in the real game, where the commitment is the
oracle's answer at `g s x`, and in the ideal game, where the commitment is drawn apart from the
oracle, `x` is drawn after the second stage and the table is written at `g s x` only then,
differ by at most `(q₁ + q₂) * β`, in both directions. -/
theorem deferred_hiding (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (back : (s : σ) → (x : X) → C → spec.Range (g s x)) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (hback : ∀ s x y, back s x (v s x y) = y)
    (A : OracleComp (unifSpec + spec) σ) {q₁ : ℕ}
    (hA : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q₁)
    (D : σ → C → OracleComp (unifSpec + spec) τ) {q₂ : ℕ}
    (hD : ∀ s c, IsQueryBoundP (D s c)
      (fun t => Sum.elim (fun _ => false) counted t = true) q₂)
    (E : σ → τ → X → OracleComp (unifSpec + spec) Bool)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none) :
    Pr{let b ← hideReal g v samp A D E c₀}[b = true] ≤
        Pr{let b ← hideIdeal g back unif samp A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * β ∧
      Pr{let b ← hideIdeal g back unif samp A D E c₀}[b = true] ≤
        Pr{let b ← hideReal g v samp A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * β := by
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
      ((q₁ + q₂ : ℕ) : ℝ≥0∞) * β := by
    -- the first two stages as one program, which is not given the hidden value
    let A' : OracleComp (unifSpec + spec) σ :=
      A >>= fun s => (liftM (unif s) : OracleComp (unifSpec + spec) C) >>= fun c =>
        (fun _ => s) <$> D s c
    have hA' : IsQueryBoundP A' (fun t => Sum.elim (fun _ => false) counted t = true)
        (q₁ + q₂) := by
      refine isQueryBoundP_bind hA fun s _ => ?_
      refine isQueryBoundP_bind_le (n := 0) (m := q₂)
        ((isQueryBoundP_liftM_isRight (hs := spec) (unif s)).of_imp ?_)
        (fun c _ => (isQueryBoundP_map_iff _ _ _).2 (hD s c)) (by omega)
      rintro (i | t) h
      · exact absurd h Bool.false_ne_true
      · rfl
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

/-! ## Without a third stage -/

/-- The real game without a third stage: what the second stage returns when the commitment is
the oracle's answer at the input built from the hidden value. -/
def runningReal (g : σ → X → ι) (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (samp : σ → ProbComp X) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) Bool) (c₀ : spec.QueryCache) : ProbComp Bool :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    samp z.1 >>= fun x =>
      (simulateQ (unifFwdImpl spec + spec.randomOracle)
        ((liftM ((unifSpec + spec).query (Sum.inr (g z.1 x))) :
          OracleComp (unifSpec + spec) _) >>= fun y => D z.1 (v z.1 x y))).run' z.2

/-- The ideal game without a third stage: what the second stage returns when the commitment is
drawn apart from the oracle and is not written into the table. No hidden value occurs. -/
def runningIdeal (unif : σ → ProbComp C) (A : OracleComp (unifSpec + spec) σ)
    (D : σ → C → OracleComp (unifSpec + spec) Bool) (c₀ : spec.QueryCache) : ProbComp Bool :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    unif z.1 >>= fun c =>
      (simulateQ (unifFwdImpl spec + spec.randomOracle) (D z.1 c)).run' z.2

/-- **Hiding for a running table** (`Proof/Plan.md`, R2, as first written). Under the
hypotheses of `deferred_hiding`: a second stage that is given the state and a commitment, and
not the hidden value, ends with `true` with probabilities that differ by at most
`(q₁ + q₂) * β`, in both directions, between the game in which the commitment is the oracle's
answer at the input built from the hidden value and the game in which it is a value drawn
apart from the oracle and not written into the table. -/
theorem running_hiding (counted : ι → Bool) (g : σ → X → ι)
    (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s t, Pr{let x ← samp s}[g s x = t] ≤ β)
    (v : (s : σ) → (x : X) → spec.Range (g s x) → C)
    (back : (s : σ) → (x : X) → C → spec.Range (g s x)) (unif : σ → ProbComp C)
    (hv : ∀ s x, (v s x <$> ($ᵗ spec.Range (g s x) : ProbComp (spec.Range (g s x)))) =ᵈ unif s)
    (hback : ∀ s x y, back s x (v s x y) = y)
    (A : OracleComp (unifSpec + spec) σ) {q₁ : ℕ}
    (hA : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q₁)
    (D : σ → C → OracleComp (unifSpec + spec) Bool) {q₂ : ℕ}
    (hD : ∀ s c, IsQueryBoundP (D s c)
      (fun t => Sum.elim (fun _ => false) counted t = true) q₂)
    (c₀ : spec.QueryCache) (hc₀ : ∀ s x, c₀ (g s x) = none) :
    Pr{let b ← runningReal g v samp A D c₀}[b = true] ≤
        Pr{let b ← runningIdeal unif A D c₀}[b = true] + ((q₁ + q₂ : ℕ) : ℝ≥0∞) * β ∧
      Pr{let b ← runningIdeal unif A D c₀}[b = true] ≤
        Pr{let b ← runningReal g v samp A D c₀}[b = true] + ((q₁ + q₂ : ℕ) : ℝ≥0∞) * β := by
  have key := deferred_hiding counted g hcounted samp β hβ v back unif hv hback A hA D hD
    (fun _ b _ => pure b) c₀ hc₀
  have hreal : hideReal g v samp A D (fun _ b _ => pure b) c₀ = runningReal g v samp A D c₀ := by
    unfold hideReal runningReal afterReal
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, bind_pure_comp]
    rfl
  have hideal : Pr{let b ← hideIdeal g back unif samp A D (fun _ b _ => pure b) c₀}[b = true] =
      Pr{let b ← runningIdeal unif A D c₀}[b = true] := by
    unfold hideIdeal runningIdeal
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
    simp only [Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
    exact OracleComp.prEvent_bind_const _ _
  rw [hreal, hideal] at key
  exact key

end Hiding

/-! ## The two commitments of the honest party in the ceremony -/

section Ceremony

open Statement

variable (S : Scheme)

/-- The input of the commitment to the honest random string. -/
def commitRInput (h : Party) (ctx : B64) (r : B32) : (S.roSpec + cerSpec S).Domain :=
  .inr (.commitR ctx h r)

/-- A uniform random string gives a stated input of its commitment with probability at most
`1 / 2^256`. -/
theorem commitRInput_guess (h : Party) (ctx : B64) (t : (S.roSpec + cerSpec S).Domain) :
    Pr{let r ← ($ᵗ B32 : ProbComp B32)}[commitRInput S h ctx r = t] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine prEvent_input_le_of_injective (σ := B64) (fun ctx r => commitRInput S h ctx r)
    (fun ctx x y hxy => ?_) (fun _ => ($ᵗ B32 : ProbComp B32)) _ (fun _ x => ?_) ctx t
  · have h1 : HashQuery.commitR (S := S) ctx h x = HashQuery.commitR ctx h y := Sum.inr.inj hxy
    injection h1
  · rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast]

/-- The real game of the honest random string: `hideReal` at the hash of the ceremony, with the
honest party's 32 uniform bytes hidden and the answer of `H` at their commitment input as the
commitment. -/
def commitRReal (h : Party) {σ τ : Type} (ctxOf : σ → B64) (A : OracleComp (World S) σ)
    (D : σ → B32 → OracleComp (World S) τ) (E : σ → τ → B32 → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) : ProbComp Bool :=
  hideReal (spec := S.roSpec + cerSpec S) (fun s r => commitRInput S h (ctxOf s) r)
    (fun _ _ (y : B32) => y) (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- The ideal game of the honest random string: `hideIdeal` at the hash of the ceremony. The
commitment is 32 uniform bytes; the honest party's bytes are drawn after the second stage. -/
def commitRIdeal (h : Party) {σ τ : Type} (ctxOf : σ → B64) (A : OracleComp (World S) σ)
    (D : σ → B32 → OracleComp (World S) τ) (E : σ → τ → B32 → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) : ProbComp Bool :=
  hideIdeal (spec := S.roSpec + cerSpec S) (fun s r => commitRInput S h (ctxOf s) r)
    (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ => ($ᵗ B32 : ProbComp B32)) A D E c₀

/-- **The commitment to the honest random string hides it, on a running table** (hop G3). The
first stage makes at most `q₁` queries to `H` and fixes a context; no input of the honest
party's commitment under that context has an answer in the starting table. In the real game
the honest party's 32 bytes are drawn and their commitment is the answer of `H`. In the ideal
game the commitment is 32 uniform bytes that are not written into the table; the second stage,
with at most `q₂` queries to `H`, runs on them; only then are the honest party's 32 bytes
drawn and the table given the commitment as its answer for them. The probability that a third
stage, which is given the bytes, ends with `true` differs by at most `(q₁ + q₂) / 2^256`, in
both directions. -/
theorem commitR_hiding (h : Party) {σ τ : Type} (ctxOf : σ → B64)
    (A : OracleComp (World S) σ) {q₁ : ℕ}
    (hA : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q₁)
    (D : σ → B32 → OracleComp (World S) τ) {q₂ : ℕ}
    (hD : ∀ s c, IsQueryBoundP (D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q₂)
    (E : σ → τ → B32 → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s r, c₀ (commitRInput S h (ctxOf s) r) = none) :
    Pr{let b ← commitRReal S h ctxOf A D E c₀}[b = true] ≤
        Pr{let b ← commitRIdeal S h ctxOf A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← commitRIdeal S h ctxOf A D E c₀}[b = true] ≤
        Pr{let b ← commitRReal S h ctxOf A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  deferred_hiding (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s r => commitRInput S h (ctxOf s) r) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _ (fun s t => commitRInput_guess S h (ctxOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A hA D hD E c₀ hc₀

/-- The input of the commitment to the honest partial public key, from the honest piece. -/
def commitTPieceInput (h : Party) (ctx : B64) (rho : B32) (p : S.Piece) :
    (S.roSpec + cerSpec S).Domain :=
  .inr (.commitT ctx h (S.partialKey rho p))

/-- A piece drawn as the dealer draws it gives a stated input of the commitment to its partial
public key with probability at most `partialKeyGuess`. -/
theorem commitTPieceInput_guess (h : Party) (ctx : B64) (rho : B32)
    (t : (S.roSpec + cerSpec S).Domain) :
    Pr{let p ← S.dealerPiece}[commitTPieceInput S h ctx rho p = t] ≤ partialKeyGuess S := by
  by_cases ht : ∃ t₀ : S.Rk, t = .inr (.commitT ctx h t₀)
  · obtain ⟨t₀, rfl⟩ := ht
    have hle : Pr{let x ← S.partialKey rho <$> S.dealerPiece}[x = t₀] ≤ partialKeyGuess S :=
      le_iSup₂ (f := fun (rho : B32) (t : S.Rk) =>
        Pr{let x ← S.partialKey rho <$> S.dealerPiece}[x = t]) rho t₀
    refine le_trans ?_ hle
    rw [Functor.map_map]
    refine prEvent_mono_of_support _ _ _ fun p _ hp => ?_
    have h1 : HashQuery.commitT (S := S) ctx h (S.partialKey rho p) = HashQuery.commitT ctx h t₀ :=
      Sum.inr.inj hp
    injection h1
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun p _ hp => ?_) zero_le
    exact ht ⟨S.partialKey rho p, hp.symm⟩

/-- The real game of the honest partial public key: `hideReal` at the hash of the ceremony, with
the honest piece hidden and the answer of `H` at the commitment input of its partial public key
as the commitment. -/
def commitTReal (h : Party) {σ τ : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ)
    (E : σ → τ → S.Piece → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) : ProbComp Bool :=
  hideReal (spec := S.roSpec + cerSpec S)
    (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ (y : B32) => y)
    (fun _ => S.dealerPiece) A D E c₀

/-- The ideal game of the honest partial public key: `hideIdeal` at the hash of the ceremony.
The commitment is 32 uniform bytes; the piece is drawn after the second stage. -/
def commitTIdeal (h : Party) {σ τ : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) (D : σ → B32 → OracleComp (World S) τ)
    (E : σ → τ → S.Piece → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) : ProbComp Bool :=
  hideIdeal (spec := S.roSpec + cerSpec S)
    (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ (c : B32) => c)
    (fun _ => ($ᵗ B32 : ProbComp B32)) (fun _ => S.dealerPiece) A D E c₀

/-- **The commitment to the honest partial public key hides it, on a running table** (hop G7).
The first stage makes at most `q₁` queries to `H` and fixes a context and a matrix seed; no
input of the honest party's commitment under that context has an answer in the starting table.
In the real game the honest piece is drawn as the dealer draws it and the commitment to its
partial public key is the answer of `H`. In the ideal game the commitment is 32 uniform bytes
that are not written into the table; the second stage, with at most `q₂` queries to `H`, runs
on them; only then is the piece drawn and the table given the commitment as its answer for the
partial public key. The probability that a third stage, which is given the piece, ends with
`true` differs by at most `(q₁ + q₂) * partialKeyGuess`, in both directions. -/
theorem commitT_hiding (h : Party) {σ τ : Type} (ctxOf : σ → B64) (rhoOf : σ → B32)
    (A : OracleComp (World S) σ) {q₁ : ℕ}
    (hA : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q₁)
    (D : σ → B32 → OracleComp (World S) τ) {q₂ : ℕ}
    (hD : ∀ s c, IsQueryBoundP (D s c)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q₂)
    (E : σ → τ → S.Piece → OracleComp (World S) Bool)
    (c₀ : (S.roSpec + cerSpec S).QueryCache)
    (hc₀ : ∀ s p, c₀ (commitTPieceInput S h (ctxOf s) (rhoOf s) p) = none) :
    Pr{let b ← commitTReal S h ctxOf rhoOf A D E c₀}[b = true] ≤
        Pr{let b ← commitTIdeal S h ctxOf rhoOf A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * partialKeyGuess S ∧
      Pr{let b ← commitTIdeal S h ctxOf rhoOf A D E c₀}[b = true] ≤
        Pr{let b ← commitTReal S h ctxOf rhoOf A D E c₀}[b = true] +
          ((q₁ + q₂ : ℕ) : ℝ≥0∞) * partialKeyGuess S :=
  deferred_hiding (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s p => commitTPieceInput S h (ctxOf s) (rhoOf s) p) (fun _ _ => rfl)
    (fun _ => S.dealerPiece) _
    (fun s t => commitTPieceInput_guess S h (ctxOf s) (rhoOf s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) A hA D hD E c₀ hc₀

end Ceremony

end Group101Proof
