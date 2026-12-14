import Group101Proof.Proof.Hiding

/-!
# No answered input holds a hidden value that is drawn later

`Proof/Plan.md`, hops G3, G5 and G6. `hidden_input_fresh` speaks of one input built from the
hidden value and from the state the first stage left. In the ceremony the input of the matrix
seed holds the honest random string and the two other strings, and the adversary gives those
two only after the honest string is revealed: the input is not fixed when the string is drawn.
What is fixed is which inputs hold a given string.

`hidden_family_fresh`: `π s t` reads the hidden value that the input `t` holds, if it holds
one. After a first stage with at most `q` counted queries, a value drawn so that each single
value has probability at most `β` is held by some input that the stage caused to be answered
with probability at most `q * β`: each answered input holds at most one value.

`honest_string_fresh` is the case of the honest party's 32 bytes, for the inputs of its
commitment and of the matrix seed together, under every context and with any two other
strings. `private_value_fresh` is the case of the private value in the input of the seed of
the piece.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

section Family

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

variable {σ X : Type}

/-- **No answered input holds the hidden value.** `counted` marks the inputs whose queries are
counted, and only counted inputs hold a value. A first stage with at most `q` counted queries
is run from the table `c₀` and leaves a state `s`; then the hidden value is drawn by `samp s`,
each single value with probability at most `β`. The probability that some input which holds
the drawn value has an answer in the final table of the stage and had none in `c₀` is at most
`q * β`. -/
theorem hidden_family_fresh (counted : ι → Bool) (π : σ → ι → Option X)
    (hπ : ∀ s t, counted t = false → π s t = none)
    (samp : σ → ProbComp X) (β : ℝ≥0∞) (hβ : ∀ s x, Pr{let y ← samp s}[y = x] ≤ β)
    (A : OracleComp (unifSpec + spec) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c₀ : spec.QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) A).run c₀
       let x ← samp z.1}[∃ t, c₀ t = none ∧ (z.2 t).isSome ∧ π z.1 t = some x] ≤
      (q : ℝ≥0∞) * β := by
  classical
  refine prEvent_bind_dep_le _ _ _ fun z hz => ?_
  have hcount := newKeys_encard_le counted hq c₀ hz
  have hfin : (newKeys counted c₀ z.2).Finite := Set.finite_of_encard_le_coe hcount
  have hF : hfin.toFinset.card ≤ q := by
    rw [hfin.encard_eq_coe_toFinset_card] at hcount
    exact_mod_cast hcount
  refine le_trans (prEvent_mono_of_support _ _
    (fun x => ∃ t ∈ hfin.toFinset, π z.1 t = some x) fun x _ hx => ?_) ?_
  · obtain ⟨t, h0, h1, hx⟩ := hx
    have hc : counted t = true := by
      by_contra hcn
      rw [hπ z.1 t (by simpa using hcn)] at hx
      cases hx
    exact ⟨t, hfin.mem_toFinset.mpr ⟨hc, h0, h1⟩, hx⟩
  · refine (prEvent_exists_finset_le_card_mul (ε := β) hfin.toFinset (samp z.1)
      (fun t x => π z.1 t = some x) fun t _ => ?_).trans ?_
    · rcases hy : π z.1 t with _ | y
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx => by
          cases hx) zero_le
      · exact le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => (Option.some.inj hx).symm)
          (hβ z.1 y)
    · gcongr

end Family

section Ceremony

open Statement

variable (S : Scheme)

/-- The honest random string that an input of `H` holds: the string under the honest party's
commitment, or the honest party's string in the input of the matrix seed. Under every context
and with any strings of the two other parties. -/
def holdsString (h : Party) : (S.roSpec + cerSpec S).Domain → Option B32
  | .inr (.commitR _ i r) => if i = h then some r else none
  | .inr (.rho _ r) => some (r h)
  | _ => none

/-- The private value that an input of `H` holds: the value in the input of the seed of the
honest party's piece. -/
def holdsPrivate (h : Party) : (S.roSpec + cerSpec S).Domain → Option B32
  | .inr (.keygen _ i k _) => if i = h then some k else none
  | _ => none

/-- **The honest random string is in no answered input when it is drawn** (hops G3 and G5,
counted together). After a first stage with at most `q` queries to `H`, 32 uniform bytes are
drawn. The probability that the stage caused an answer at an input that holds them, under the
honest party's commitment or in the input of the matrix seed, is at most `q / 2^256`. -/
theorem honest_string_fresh (h : Party) {σ : Type} (A : OracleComp (World S) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
          (S.roSpec + cerSpec S).randomOracle) A).run c₀
       let x ← ($ᵗ B32 : ProbComp B32)}[
      ∃ t, c₀ t = none ∧ (z.2 t).isSome ∧ holdsString S h t = some x] ≤
      (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  hidden_family_fresh (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun _ t => holdsString S h t)
    (fun _ t ht => by
      rcases t with t | t
      · rfl
      · cases ht)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _
    (fun _ x => by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast])
    A hq c₀

/-- **The private value is in no answered input when it is drawn** (hop G6). After a first
stage with at most `q` queries to `H`, 32 uniform bytes are drawn. The probability that the
stage caused an answer at an input of the seed of the honest party's piece that holds them is
at most `q / 2^256`. -/
theorem private_value_fresh (h : Party) {σ : Type} (A : OracleComp (World S) σ) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
          (S.roSpec + cerSpec S).randomOracle) A).run c₀
       let x ← ($ᵗ B32 : ProbComp B32)}[
      ∃ t, c₀ t = none ∧ (z.2 t).isSome ∧ holdsPrivate S h t = some x] ≤
      (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  hidden_family_fresh (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun _ t => holdsPrivate S h t)
    (fun _ t ht => by
      rcases t with t | t
      · rfl
      · cases ht)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _
    (fun _ x => by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast])
    A hq c₀

end Ceremony

end Group101Proof
