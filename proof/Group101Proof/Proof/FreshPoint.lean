import Group101Proof.Proof.Binding
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# An oracle input built from a hidden uniform value

A first stage runs with private coins and a lazily sampled random oracle and leaves a state. A
value `x` is then drawn uniformly from a finite type `X`, and an oracle input `g s x` is built
from the state `s` and `x`, injectively in `x`.

* `hidden_input_fresh`: the input `g s x` already has an answer the first stage caused with
  probability at most `q / |X|`, where `q` bounds the oracle queries of the first stage.
* `fresh_answer_uniform`: so the oracle's answer at `g s x` is a uniform value independent of
  the first stage: replacing it by an independent uniform draw written into the table changes
  the probability of any later event by at most `q / |X|`, in both directions.

These are hops G3, G5 and G6 of `Proof/Plan.md`: the matrix seed is the oracle's answer on an
input that holds 32 uniform bytes of the honest party, drawn after the adversary is committed.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- The counted inputs answered in the table `c` that had no answer in the table `c₀`. -/
def newKeys (counted : ι → Bool) (c₀ c : spec.QueryCache) : Set ι :=
  {t | counted t = true ∧ c₀ t = none ∧ (c t).isSome}

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
theorem newKeys_self (counted : ι → Bool) (c₀ : spec.QueryCache) :
    newKeys counted c₀ c₀ = ∅ := by
  ext t
  simp only [newKeys, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  simp [h]

omit [∀ t : spec.Domain, SampleableType (spec.Range t)] in
theorem newKeys_cacheQuery_subset (counted : ι → Bool) (c₀ c : spec.QueryCache) (t : ι)
    (u : spec.Range t) :
    newKeys counted c₀ (c.cacheQuery t u) ⊆ insert t (newKeys counted c₀ c) := by
  rintro t' ⟨hc, h0, h1⟩
  by_cases ht : t' = t
  · exact Or.inl ht
  · rw [QueryCache.cacheQuery_of_ne _ _ ht] at h1
    exact Or.inr ⟨hc, h0, h1⟩

omit [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- An answer at an input that is not counted adds no counted input. -/
theorem newKeys_cacheQuery_of_not_counted (counted : ι → Bool) (c₀ c : spec.QueryCache) (t : ι)
    (u : spec.Range t) (ht : counted t = false) :
    newKeys counted c₀ (c.cacheQuery t u) ⊆ newKeys counted c₀ c := by
  rintro t' ⟨hc, h0, h1⟩
  have hne : t' ≠ t := fun e => by rw [e, ht] at hc; cases hc
  rw [QueryCache.cacheQuery_of_ne _ _ hne] at h1
  exact ⟨hc, h0, h1⟩

/-- One step of the oracle adds at most one new counted input, and none when the query is a
private coin or is not counted. -/
theorem newKeys_encard_step (counted : ι → Bool) (c₀ : spec.QueryCache)
    (t : (unifSpec + spec).Domain)
    (c : spec.QueryCache) (w : (unifSpec + spec).Range t × spec.QueryCache)
    (hw : w ∈ support (((unifFwdImpl spec + spec.randomOracle) t).run c)) :
    (newKeys counted c₀ w.2).encard ≤ (newKeys counted c₀ c).encard +
      if Sum.elim (fun _ => false) counted t = true then 1 else 0 := by
  rcases t with i | t
  · rw [QueryImpl.add_apply_inl] at hw
    rw [unifFwdImpl.snd_eq_of_mem_support_run i c hw]
    simp
  · rw [QueryImpl.add_apply_inr] at hw
    rcases hc : c t with _ | u
    · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      split_ifs with hcnt
      · exact (Set.encard_le_encard (newKeys_cacheQuery_subset counted c₀ c t u)).trans
          (Set.encard_insert_le _ _)
      · rw [add_zero]
        have hcnt' : counted t = false := by simpa using hcnt
        exact Set.encard_le_encard (newKeys_cacheQuery_of_not_counted counted c₀ c t u hcnt')
    · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      simp

/-- A run with at most `q` counted oracle queries adds at most `q` counted inputs to the
table. -/
theorem newKeys_encard_le (counted : ι → Bool) {α : Type} {oa : OracleComp (unifSpec + spec) α}
    {q : ℕ} (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run c₀)) :
    (newKeys counted c₀ z.2).encard ≤ q := by
  have hres := h.resource_le_add_of_mem_support_run_simulateQ
    (fun c => (newKeys counted c₀ c).encard) (newKeys_encard_step counted c₀) hz
  rwa [newKeys_self, Set.encard_empty, zero_add] at hres

variable {X σ : Type} [Fintype X] [SampleableType X]

/-- The first stage followed by the uniform draw of the hidden value: the state and the table the
stage left, and the value. -/
def hiddenDraw (A : OracleComp (unifSpec + spec) σ) (c₀ : spec.QueryCache) :
    ProbComp ((σ × spec.QueryCache) × X) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀ >>= fun z =>
    (fun x => (z, x)) <$> ($ᵗ X : ProbComp X)

/-- **An input built from a hidden uniform value has no answer yet.** `counted` marks the
inputs whose queries are counted. A first stage `A` that makes at most `q` counted oracle queries
is run from the table `c₀`. Then `x` is drawn uniformly from `X`. For a family of counted oracle
inputs `g s x` that is injective in `x` for every state `s`, the probability that the input
`g s x` has an answer in the final table of the stage and had none in `c₀` is at most
`q / |X|`. -/
theorem hidden_input_fresh (counted : ι → Bool) (g : σ → X → ι)
    (hg : ∀ s, Function.Injective (g s)) (hcounted : ∀ s x, counted (g s x) = true)
    (A : OracleComp (unifSpec + spec) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let a ← hiddenDraw (X := X) A c₀}[
      c₀ (g a.1.1 a.2) = none ∧ (a.1.2 (g a.1.1 a.2)).isSome] ≤
      (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  classical
  unfold hiddenDraw
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  rw [Functor.map_map]
  have hcount := newKeys_encard_le counted hq c₀ hz
  set p : X → Prop := fun x => c₀ (g z.1 x) = none ∧ (z.2 (g z.1 x)).isSome with hp
  have hcard : (Finset.univ.filter p).card ≤ q := by
    have hsub : ((Finset.univ.filter p).image (g z.1) : Set ι) ⊆ newKeys counted c₀ z.2 := by
      intro t ht
      simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      exact ⟨hcounted z.1 x, hx⟩
    have h1 := (Set.encard_le_encard hsub).trans hcount
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ (hg z.1)] at h1
    exact_mod_cast h1
  have hpr := SampleableType.prEvent_uniformSample (α := X) p
  change Pr{let x ← ($ᵗ X : ProbComp X)}[p x] ≤ _
  rw [hpr, div_eq_mul_inv]
  gcongr

omit [Fintype X] [SampleableType X] in
/-- **An input built from a hidden value that is hard to guess has no answer yet.** As
`hidden_input_fresh`, for a hidden value that need not be uniform: after the first stage, which
leaves the state `s`, the value is drawn by `samp s`, and `β` bounds the probability of each
single value. The probability that the counted input `g s x` has an answer in the final table of
the stage and had none in `c₀` is at most `q * β`. -/
theorem hidden_input_fresh_of_unpredictable (counted : ι → Bool) (g : σ → X → ι)
    (hg : ∀ s, Function.Injective (g s)) (hcounted : ∀ s x, counted (g s x) = true)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s x, Pr{let y ← samp s}[y = x] ≤ β)
    (A : OracleComp (unifSpec + spec) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀
       let x ← samp z.1}[c₀ (g z.1 x) = none ∧ (z.2 (g z.1 x)).isSome] ≤ (q : ℝ≥0∞) * β := by
  classical
  refine prEvent_bind_dep_le _ _ _ fun z hz => ?_
  have hcount := newKeys_encard_le counted hq c₀ hz
  set B : Set X := {x | c₀ (g z.1 x) = none ∧ (z.2 (g z.1 x)).isSome} with hB
  have hsub : g z.1 '' B ⊆ newKeys counted c₀ z.2 := by
    rintro t ⟨x, hx, rfl⟩
    exact ⟨hcounted z.1 x, hx⟩
  have hBcard : B.encard ≤ q := by
    rw [← (hg z.1).injOn.encard_image]
    exact (Set.encard_le_encard hsub).trans hcount
  have hfin : B.Finite := Set.finite_of_encard_le_coe hBcard
  have hF : hfin.toFinset.card ≤ q := by
    rw [hfin.encard_eq_coe_toFinset_card] at hBcard
    exact_mod_cast hBcard
  refine le_trans (prEvent_mono_of_support _ _ (fun x => ∃ i ∈ hfin.toFinset, x = i)
    fun x _ hx => ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩) ?_
  refine (prEvent_exists_finset_le_card_mul hfin.toFinset (samp z.1) (fun i x => x = i)
    fun i _ => hβ z.1 i).trans ?_
  gcongr

/-- The real continuation: the oracle is queried at the input built from the hidden value, and
`D` runs on with the state, the value and the answer. -/
def answerReal (g : σ → X → ι)
    (D : (s : σ) → (x : X) → spec.Range (g s x) → OracleComp (unifSpec + spec) Bool)
    (a : (σ × spec.QueryCache) × X) : ProbComp (Bool × spec.QueryCache) :=
  (simulateQ (unifFwdImpl spec + spec.randomOracle)
    ((liftM ((unifSpec + spec).query (Sum.inr (g a.1.1 a.2))) :
      OracleComp (unifSpec + spec) _) >>= D a.1.1 a.2)).run a.1.2

/-- The ideal continuation: the answer is a uniform value drawn apart from the oracle and written
into the table at the input built from the hidden value, and `D` runs on as before. -/
def answerIdeal (g : σ → X → ι)
    (D : (s : σ) → (x : X) → spec.Range (g s x) → OracleComp (unifSpec + spec) Bool)
    (a : (σ × spec.QueryCache) × X) : ProbComp (Bool × spec.QueryCache) :=
  ($ᵗ spec.Range (g a.1.1 a.2) : ProbComp (spec.Range (g a.1.1 a.2))) >>= fun y =>
    (simulateQ (unifFwdImpl spec + spec.randomOracle) (D a.1.1 a.2 y)).run
      (a.1.2.cacheQuery (g a.1.1 a.2) y)

omit [Fintype X] [SampleableType X] in
/-- Where the input has no answer yet, the two continuations are the same program. -/
theorem answerReal_eq_answerIdeal (g : σ → X → ι)
    (D : (s : σ) → (x : X) → spec.Range (g s x) → OracleComp (unifSpec + spec) Bool)
    (a : (σ × spec.QueryCache) × X) (h : a.1.2 (g a.1.1 a.2) = none) :
    answerReal g D a = answerIdeal g D a := by
  unfold answerReal answerIdeal
  rw [run_query_bind, QueryImpl.add_apply_inr, QueryImpl.withCaching_run_none _ h, bind_map_left]
  rfl

/-- **The answer at an input built from a hidden uniform value is a fresh uniform value.** A
first stage `A` that makes at most `q` counted oracle queries is run from the empty table, and
`x` is drawn uniformly from `X`. In the real game the oracle is then queried at the counted input
`g s x`, which is injective in `x`, and a second stage `D` runs on with the answer. In the ideal game the answer
is drawn uniformly apart from the oracle and written into the table at `g s x`. The probability
that `D` ends with `true` differs between the two games by at most `q / |X|`, in both
directions. -/
theorem fresh_answer_uniform (counted : ι → Bool) (g : σ → X → ι)
    (hg : ∀ s, Function.Injective (g s)) (hcounted : ∀ s x, counted (g s x) = true)
    (D : (s : σ) → (x : X) → spec.Range (g s x) → OracleComp (unifSpec + spec) Bool)
    (A : OracleComp (unifSpec + spec) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q) :
    Pr{let w ← hiddenDraw (X := X) A ∅ >>= answerReal g D}[w.1 = true] ≤
        Pr{let w ← hiddenDraw (X := X) A ∅ >>= answerIdeal g D}[w.1 = true] +
          (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ ∧
      Pr{let w ← hiddenDraw (X := X) A ∅ >>= answerIdeal g D}[w.1 = true] ≤
        Pr{let w ← hiddenDraw (X := X) A ∅ >>= answerReal g D}[w.1 = true] +
          (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  classical
  -- the event that the input already has an answer, as an event after the draw
  have hbad : Pr{let a ← hiddenDraw (X := X) A ∅ >>= pure}[
      (a.1.2 (g a.1.1 a.2)).isSome] ≤ (q : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rw [bind_pure]
    refine le_trans (prEvent_mono_of_support _ _ _ fun a _ ha => ⟨rfl, ha⟩)
      (hidden_input_fresh counted g hg hcounted A hq ∅)
  have hpure : ∀ a : (σ × spec.QueryCache) × X, (a.1.2 (g a.1.1 a.2)).isSome →
      Pr{let b ← (pure a : ProbComp _)}[(b.1.2 (g b.1.1 b.2)).isSome] = 1 := by
    intro a ha
    rw [prEvent_pure, ite_eq_left ha]
  constructor
  · refine le_trans (prEvent_bind_le_add_of_forall_le_of_support _ _ (answerIdeal g D) pure _ _
      (fun a => (a.1.2 (g a.1.1 a.2)).isSome) fun a _ => ?_) (add_le_add le_rfl hbad)
    rcases h : a.1.2 (g a.1.1 a.2) with _ | u
    · rw [answerReal_eq_answerIdeal g D a h]
      exact le_self_add
    · rw [hpure a (by simp [h])]
      exact (prEvent_le_one _).trans le_add_self
  · refine le_trans (prEvent_bind_le_add_of_forall_le_of_support _ _ (answerReal g D) pure _ _
      (fun a => (a.1.2 (g a.1.1 a.2)).isSome) fun a _ => ?_) (add_le_add le_rfl hbad)
    rcases h : a.1.2 (g a.1.1 a.2) with _ | u
    · rw [answerReal_eq_answerIdeal g D a h]
      exact le_self_add
    · rw [hpure a (by simp [h])]
      exact (prEvent_le_one _).trans le_add_self

end Group101Proof
