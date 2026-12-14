import Group101Proof.Sim.Honest
import Group101Proof.Sim.HashLaw

/-!
# The count of the table, and the flag of a write at a hidden input

`Sim/Plan.md`, section 5, hops G2 and G4, and section 2, D7. An answer that a game writes into
the table raises the flag when the input was in the table. The input is made from a value that
is drawn when it is written, so the flag is raised with probability at most the number of
inputs the table holds times the chance that the drawn value gives a stated input. This file
proves that count on the state of the simulator, where the inputs the table holds are kept as
a list:

* `Listed`, `listed_init`, `simHash_listed`, `writeAt_listed`, `simBase_listed`: every input
  the table holds is in the list of the inputs asked, from the first state on and through
  every hash query and every write;
* `simHash_asked_le`, `simBase_asked_le`: a hash query adds at most one input to the list, and
  a program that asks the hash functions of the scheme at most `q` times adds at most `q`;
* `prEvent_mem_list_le`: a drawn value is in a list with probability at most the length of
  the list times the chance of one stated value;
* `prEvent_tab_hit`, `writeAt_flag_le`: the input of a drawn value is in the table, and the
  flag of a write at it is raised, with probability at most the length of the list times that
  chance;
* `update_uniform_guess`, `cmtIn_uniform_slot_guess`: a family of vectors one of whose slots
  is uniform is a stated family, and its input of the commitment hash is a stated input, with
  probability at most `1 / q^(n·k)` under `EntropyLaw`;
* `cmt_write_flag_le`: the flag of the write of a commitment answer, for a family with a
  uniform slot, is raised with probability at most the length of the list over `q^(n·k)`. It
  is the count of the hop G2 for one attempt, in the world in which one commitment of a mask
  has been replaced by a uniform vector.

Nothing here compares two games.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **Every input the table holds is in the list of the inputs asked.** -/
def Listed (st : SimState H) : Prop := ∀ t, (st.tab t).isSome = true → t ∈ st.asked

/-- The first state holds no input. -/
theorem listed_init : Listed H (SimState.init H) := fun _ h => absurd h Bool.false_ne_true

/-- An answer cached at an input that is put on the list keeps the table listed. -/
theorem listed_of_cache (st st' : SimState H) (t : S.ιRO) (u : S.roSpec.Range t)
    (htab : st'.tab = st.tab.cacheQuery t u) (hask : st'.asked = t :: st.asked)
    (h : Listed H st) : Listed H st' := by
  intro t' ht'
  rw [hask]
  rcases eq_or_ne t' t with e | e
  · rw [e]
    exact List.mem_cons_self
  · rw [htab, QueryCache.cacheQuery_of_ne _ _ e] at ht'
    exact List.mem_cons_of_mem _ (h t' ht')

/-- **A hash query keeps the table listed and adds at most one input to the list.** -/
theorem simHash_listed (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) (h : Listed H st) :
    Listed H z.2 ∧ z.2.asked.length ≤ st.asked.length + 1 := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨h, Nat.le_succ _⟩
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨listed_of_cache H st _ t u rfl rfl h, le_of_eq rfl⟩

/-- **A write keeps the table listed and adds one input to the list.** -/
theorem writeAt_listed (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) (h : Listed H st) :
    Listed H (writeAt H t u st) ∧ (writeAt H t u st).asked.length = st.asked.length + 1 :=
  ⟨listed_of_cache H st _ t u rfl rfl h, rfl⟩

/-- A public operation of the scheme, run on the simulator's oracles, keeps the table
listed. -/
theorem simBase_listed {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st))
    (h : Listed H st) : Listed H z.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact h
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    refine ih w.1 w.2 hz ?_
    rcases t with n | t
    · change w ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact h
    · exact (simHash_listed H t st w hw h).1

/-- **A public operation of the scheme that asks the hash functions at most `q` times adds at
most `q` inputs to the list.** -/
theorem simBase_asked_le {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st))
    (h : Listed H st) : z.2.asked.length ≤ st.asked.length + q := by
  induction oa using OracleComp.inductionOn generalizing q st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rcases t with n | t
    · change w ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact ih a (hcont a) st hz h
    · obtain ⟨hl, hlen⟩ := simHash_listed H t st w hw h
      have hpos : 0 < q := hcan.resolve_left (fun hn => hn rfl)
      have hk := ih w.1 (hcont w.1) w.2 hz hl
      have hC : isChooseSchemeHash S (Sum.inr t) = true := rfl
      simp only [hC, ↓reduceIte] at hk
      omega

/-! ## The count -/

/-- **A drawn value is in a list with probability at most the length of the list times the
chance of one stated value.** -/
theorem prEvent_mem_list_le {X ι : Type} (samp : ProbComp X) (g : X → ι) (β : ℝ≥0∞)
    (hβ : ∀ t, Pr{let x ← samp}[g x = t] ≤ β) (l : List ι) :
    Pr{let x ← samp}[g x ∈ l] ≤ (l.length : ℝ≥0∞) * β := by
  induction l with
  | nil =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx => ?_) zero_le
    exact List.not_mem_nil hx
  | cons t l ih =>
    have h1 : Pr{let x ← samp}[g x ∈ t :: l] ≤
        Pr{let x ← samp}[g x = t] + Pr{let x ← samp}[g x ∈ l] :=
      le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => List.mem_cons.1 hx)
        (prEvent_or_le samp _ _)
    refine h1.trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (add_comm _ _).le.trans (add_le_add ih (hβ t))

/-- **The input of a drawn value is in a listed table with probability at most the length of
the list times the chance of one stated input.** -/
theorem prEvent_tab_hit {X : Type} (samp : ProbComp X) (g : X → S.ιRO) (β : ℝ≥0∞)
    (hβ : ∀ t, Pr{let x ← samp}[g x = t] ≤ β) (st : SimState H) (hst : Listed H st) :
    Pr{let x ← samp}[(st.tab (g x)).isSome = true] ≤ (st.asked.length : ℝ≥0∞) * β :=
  le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => hst (g x) hx)
    (prEvent_mem_list_le samp g β hβ st.asked)

/-- **The flag of a write at the input of a drawn value** (`Sim/Plan.md`, G2 and G4), from a
state with a listed table and the flag down: it is raised with probability at most the length
of the list times the chance of one stated input. -/
theorem writeAt_flag_le {X : Type} (samp : ProbComp X) (g : X → S.ιRO)
    (u : (x : X) → S.roSpec.Range (g x)) (β : ℝ≥0∞)
    (hβ : ∀ t, Pr{let x ← samp}[g x = t] ≤ β) (st : SimState H) (hst : Listed H st)
    (hf : st.failed = false) :
    Pr{let x ← samp}[(writeAt H (g x) (u x) st).failed = true] ≤
      (st.asked.length : ℝ≥0∞) * β := by
  refine le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => ?_)
    (prEvent_tab_hit H samp g β hβ st hst)
  change (st.failed || (st.tab (g x)).isSome) = true at hx
  rw [hf, Bool.false_or] at hx
  exact hx

/-! ## A family of vectors with a uniform slot -/

/-- A family of vectors drawn with one slot uniform: a uniform vector, a family drawn by `W`,
and the family with the uniform vector in the slot `s0`. -/
def uniformSlot (s0 : Slot S) (W : ProbComp (Slot S → S.Rk)) : ProbComp (Slot S → S.Rk) :=
  ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => W >>= fun w => pure (Function.update w s0 u)

/-- **A family of vectors with a uniform slot is a stated family with probability at most the
chance that a uniform vector is a stated vector.** -/
theorem update_uniform_guess (s0 : Slot S) (W : ProbComp (Slot S → S.Rk)) (β : ℝ≥0∞)
    (hβ : ∀ v : S.Rk, Pr{let u ← ($ᵗ S.Rk : ProbComp S.Rk)}[u = v] ≤ β) (w' : Slot S → S.Rk) :
    Pr{let x ← uniformSlot s0 W}[x = w'] ≤ β := by
  refine le_trans ?_ (hβ (w' s0))
  unfold uniformSlot
  change prEvent ((fun x => x = w') <$> (($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => W >>= fun w =>
    pure (Function.update w s0 u))) ≤ prEvent ((fun u => u = w' s0) <$> ($ᵗ S.Rk : ProbComp S.Rk))
  rw [map_bind]
  conv_rhs => rw [map_eq_bind_pure_comp]
  refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
  rw [map_bind]
  refine le_trans (prEvent_bind_mono_of_support W _ (fun _ => pure (u = w' s0)) fun w _ => ?_)
    (le_of_eq (OracleComp.prEvent_bind_const W _))
  rw [map_pure]
  have h := prEvent_mono_of_support (pure () : ProbComp Unit)
    (fun _ => Function.update w s0 u = w') (fun _ => u = w' s0) fun _ _ hx => by
      rw [← hx, Function.update_self]
  simpa only [prEvent_map, map_pure] using h

/-- **The input of the commitment hash of a family with a uniform slot is a stated input with
probability at most `1 / q^(n·k)`**, under `EntropyLaw`. -/
theorem cmtIn_uniform_slot_guess (hE : EntropyLaw H) (tr : B64) (i : Party) (s0 : Slot S)
    (W : ProbComp (Slot S → S.Rk)) (t : S.ιRO) :
    Pr{let x ← uniformSlot s0 W}[H.cmtIn tr i x = t] ≤ ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ :=
  cmtIn_guess H (fun _ : Unit => tr) (fun _ => i) (fun _ => uniformSlot s0 W) _
    (fun _ w => update_uniform_guess s0 W _ hE.rk_guess w) () t

/-- **The flag of the write of a commitment answer, for a family with a uniform slot**
(`Sim/Plan.md`, G2, the count for one attempt in the world of the uniform vector). From a
state with a listed table and the flag down, whatever the answer written: the flag is raised
with probability at most the number of inputs on the list over `q^(n·k)`. -/
theorem cmt_write_flag_le (hE : EntropyLaw H) (tr : B64) (i : Party) (s0 : Slot S)
    (W : ProbComp (Slot S → S.Rk))
    (u : (x : Slot S → S.Rk) → S.roSpec.Range (H.cmtIn tr i x)) (st : SimState H)
    (hst : Listed H st) (hf : st.failed = false) :
    Pr{let x ← uniformSlot s0 W}[(writeAt H (H.cmtIn tr i x) (u x) st).failed = true] ≤
      (st.asked.length : ℝ≥0∞) * ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ :=
  writeAt_flag_le H (uniformSlot s0 W) (fun x => H.cmtIn tr i x) u _
    (fun t => cmtIn_uniform_slot_guess H hE tr i s0 W t) st hst hf

end Group101Proof
