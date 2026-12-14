import Group101Proof.Proof.CeremonyHash

/-!
# The birthday bound for uniform draws

`Proof/Plan.md`, R3. Among `n` uniform draws from a finite type, two are equal with probability
at most `n * (n / |α|)` (`birthday_bound`); for draws of 32 bytes that is `n * (n / 2^256)`
(`birthday_bound_B32`). This is the term `nC^2 / 2^256` of the loss: two ceremonies in which
the honest party draws the same random string (hop G4).

In a game the draws are not made side by side: a program asks for them one at a time and does
other things between. `step_bad_bound` is the bound for that setting, for any game run by a
handler with a state: if a marked step turns the state bad with probability at most `m * δ`,
where `m` is a measure of the state that a marked step raises by at most one, and the other
steps never turn the state bad, a run with at most `n` marked steps ends in a bad state with
probability at most `n * ((m + n) * δ)`. With `m` the number of strings drawn so far and
`δ = 1 / 2^256` it is the birthday bound for the strings a game draws.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Draws

variable (α : Type) [SampleableType α]

/-- `n` uniform draws, one after the other, as a list. -/
def uniformDraws : ℕ → ProbComp (List α)
  | 0 => pure []
  | n + 1 => uniformDraws n >>= fun xs => ($ᵗ α : ProbComp α) >>= fun x => pure (x :: xs)

variable {α}

/-- `n` draws are `n` values. -/
theorem length_of_mem_support_uniformDraws (n : ℕ) {xs : List α}
    (h : xs ∈ support (uniformDraws α n)) : xs.length = n := by
  induction n generalizing xs with
  | zero =>
    rw [uniformDraws, support_pure, Set.mem_singleton_iff] at h
    rw [h]
    rfl
  | succ n ih =>
    simp only [uniformDraws, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨ys, hys, x, -, rfl⟩ := h
    rw [List.length_cons, ih hys]

/-- **The birthday bound.** Among `n` uniform draws from a finite type, two are equal with
probability at most `n * (n / |α|)`. -/
theorem birthday_bound [Fintype α] [DecidableEq α] (n : ℕ) :
    Pr{let xs ← uniformDraws α n}[¬ xs.Nodup] ≤
      (n : ℝ≥0∞) * ((n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
  induction n with
  | zero =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun xs hxs h => ?_) zero_le
    rw [uniformDraws, support_pure, Set.mem_singleton_iff] at hxs
    rw [hxs] at h
    exact h List.nodup_nil
  | succ n ih =>
    rw [uniformDraws]
    -- a new draw repeats one of `n` different earlier values with probability at most `n / |α|`
    have hnew : ∀ xs ∈ support (uniformDraws α n), ¬ ¬ xs.Nodup →
        Pr{let l ← ($ᵗ α : ProbComp α) >>= fun x => (pure (x :: xs) : ProbComp (List α))}[
          ¬ l.Nodup] ≤ (n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
      intro xs hxs hnd
      have hnd' : xs.Nodup := not_not.mp hnd
      rw [bind_pure_comp, Functor.map_map]
      refine le_trans (prEvent_mono_of_support _ _ (fun x => ∃ y ∈ xs.toFinset, x = y)
        fun x _ hx => ?_) ?_
      · by_contra hcon
        refine hx (List.nodup_cons.mpr ⟨fun hmem => hcon ⟨x, List.mem_toFinset.mpr hmem, rfl⟩,
          hnd'⟩)
      · refine (prEvent_exists_finset_le_card_mul xs.toFinset ($ᵗ α : ProbComp α)
          (fun y x => x = y) fun y _ =>
            (SampleableType.prEvent_uniformSample_eq_singleton y).le).trans ?_
        have hcard : xs.toFinset.card ≤ n := by
          rw [← length_of_mem_support_uniformDraws n hxs]
          exact List.toFinset_card_le xs
        gcongr
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun xs => ¬ xs.Nodup) _ hnew).trans ?_
    calc _ ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) +
          (n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := add_le_add ih le_rfl
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
          push_cast
          have h1 : (n : ℝ≥0∞) * ((n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) +
              (n : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ =
              (n : ℝ≥0∞) * (((n : ℝ≥0∞) + 1) * (Fintype.card α : ℝ≥0∞)⁻¹) := by ring
          rw [h1]
          gcongr
          exact le_self_add

end Draws

/-- **The birthday bound for 32-byte strings** (`Proof/Plan.md`, R3). Among `n` uniform draws of
32 bytes, two are equal with probability at most `n * (n / 2^256)`. -/
theorem birthday_bound_B32 (n : ℕ) :
    Pr{let xs ← uniformDraws B32 n}[¬ xs.Nodup] ≤
      (n : ℝ≥0∞) * ((n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  have h := birthday_bound (α := B32) n
  rwa [card_B32_cast] at h

section Steps

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **A bad state reached step by step.** A game is run by a handler with a state. `bad` marks
the bad states, `p` the marked queries, and `m` is a measure of the state. Suppose that from a
state that is not bad, a marked step ends in a bad state with probability at most `m s * δ`
and any other step never does; and that a marked step raises `m` by at most one and any other
step does not raise it. Then a run with at most `n` marked steps from a state `s` that is not
bad ends in a bad state with probability at most `n * ((m s + n) * δ)`. -/
theorem step_bad_bound (impl : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (m : σ → ℕ) (p : ι → Prop) [DecidablePred p] (δ : ℝ≥0∞)
    (hbad : ∀ t s, ¬ bad s →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ if p t then (m s : ℝ≥0∞) * δ else 0)
    (hm : ∀ t s, ∀ z ∈ support ((impl t).run s), m z.2 ≤ m s + if p t then 1 else 0)
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ)
    (hs : ¬ bad s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤
      (n : ℝ≥0∞) * (((m s + n : ℕ) : ℝ≥0∞) * δ) := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hpos, hrest⟩ := h
    have hrun : (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
        (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [hrun]
    by_cases hp : p t
    · have hn : 0 < n := hpos.resolve_left (not_not.mpr hp)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      have hcont : ∀ w ∈ support ((impl t).run s), ¬ bad w.2 →
          Pr{let z ← (simulateQ impl (k w.1)).run w.2}[bad z.2] ≤
            (j : ℝ≥0∞) * (((m s + (j + 1) : ℕ) : ℝ≥0∞) * δ) := by
        intro w hw hwb
        have hrest' : IsQueryBoundP (k w.1) p j := by
          have := hrest w.1
          simpa [hp] using this
        refine (ih w.1 hrest' w.2 hwb).trans ?_
        have hmw : m w.2 ≤ m s + 1 := by
          have := hm t s w hw
          simpa [hp] using this
        have hle : m w.2 + j ≤ m s + (j + 1) := by omega
        gcongr
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => bad w.2) _ hcont).trans ?_
      have hfirst : Pr{let z ← (impl t).run s}[bad z.2] ≤ (m s : ℝ≥0∞) * δ := by
        have := hbad t s hs
        simpa [hp] using this
      calc _ ≤ (m s : ℝ≥0∞) * δ + (j : ℝ≥0∞) * (((m s + (j + 1) : ℕ) : ℝ≥0∞) * δ) :=
            add_le_add hfirst le_rfl
        _ ≤ ((m s + (j + 1) : ℕ) : ℝ≥0∞) * δ +
              (j : ℝ≥0∞) * (((m s + (j + 1) : ℕ) : ℝ≥0∞) * δ) := by
            gcongr
            exact Nat.le_add_right _ _
        _ = ((j + 1 : ℕ) : ℝ≥0∞) * (((m s + (j + 1) : ℕ) : ℝ≥0∞) * δ) := by
            push_cast
            ring
    · have hfirst : Pr{let z ← (impl t).run s}[bad z.2] = 0 := by
        have := hbad t s hs
        simpa [hp] using this
      have hcont : ∀ w ∈ support ((impl t).run s), ¬ bad w.2 →
          Pr{let z ← (simulateQ impl (k w.1)).run w.2}[bad z.2] ≤
            (n : ℝ≥0∞) * (((m s + n : ℕ) : ℝ≥0∞) * δ) := by
        intro w hw hwb
        have hrest' : IsQueryBoundP (k w.1) p n := by
          have := hrest w.1
          simpa [hp] using this
        refine (ih w.1 hrest' w.2 hwb).trans ?_
        have hmw : m w.2 ≤ m s := by
          have := hm t s w hw
          simpa [hp] using this
        have hle : m w.2 + n ≤ m s + n := by omega
        gcongr
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun w => bad w.2) _ hcont).trans ?_
      rw [hfirst, zero_add]

end Steps

end Group101Proof
