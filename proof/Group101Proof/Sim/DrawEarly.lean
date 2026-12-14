import Group101Proof.Sim.Hybrid
import Group101Proof.Proof.LogGame
import Group101Proof.Proof.EagerTable

/-!
# Tools for a draw made early and used late

`Sim/Plan.md`, section 5, game G2, step 2 of the route by a bad state: the draws of an
attempt are moved from its `start` to its `round2`. Two tools, for programs that only sample
and for runs against handlers with values in `StateT σ ProbComp`. Nothing here speaks of a
scheme.

* `drawAll`: one value for every index of a finite type, drawn one after the other by the same
  draw. `drawAll_resample`: to draw the value at one index again changes nothing, whatever
  follows. It is the one fact about the family that the hop uses;
* `ker_run`: a run on a state that carries a second part, drawn before the run, against a run
  on the first part alone. If each step, from a second part drawn afresh, is the step on the
  first part followed by a fresh second part, then so is the run. The statement is one of
  distributions: it is asked, and given, for every event of what follows;
* `RelLe`: a one-sided comparison of two programs on two states that are related, away from a
  bad state of the first. `RelLe.pure`, `of_bad`, `bind`, `bind_same`, `draw_right`,
  `swap_left`, `map`, `map_right`, `simulateQ_run`: how it is built and carried over a run.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- An event that never holds on the possible outcomes of a first part has probability 0. -/
theorem prEvent_bind_eq_zero {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = 0) : prEvent (mx >>= f) = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_le_of_eq (prEvent_bind_mono_of_support mx f (fun _ => pure False)
    fun a ha => le_of_eq_of_le (h a ha) zero_le) ?_
  rw [bind_pure_comp]
  exact prEvent_eq_zero_of_forall_mem_support _ _ fun w _ hf => hf

/-! ## One value for every index -/

section Family

variable {T : Type}

/-- **To draw one of the values of `finMapM` again changes nothing**, whatever follows. -/
theorem finMapM_resample : ∀ (n : ℕ) (f : Fin n → ProbComp T) (i : Fin n)
    (K : (Fin n → T) → ProbComp Prop),
    prEvent (finMapM n f >>= K) =
      prEvent (finMapM n f >>= fun v => f i >>= fun h => K (Function.update v i h))
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, K => by
    have hrun : ∀ K' : (Fin (n + 1) → T) → ProbComp Prop, finMapM (n + 1) f >>= K' =
        f 0 >>= fun a => finMapM n (fun j => f j.succ) >>= fun rest =>
          K' (Fin.cons (α := fun _ => T) a rest) := fun K' => by
      change (f 0 >>= fun a => finMapM n (fun j => f j.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => T) a rest)) >>= K' = _
      simp only [bind_assoc, pure_bind]
    rw [hrun, hrun]
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : ∀ (a : T) (rest : Fin n → T) (h : T),
          Function.update (Fin.cons (α := fun _ => T) a rest) 0 h =
            Fin.cons (α := fun _ => T) h rest := fun a rest h => Fin.update_cons_zero (α := fun _ => T) a rest h
      simp only [e]
      rw [OracleComp.prEvent_bind_const]
      rw [prEvent_bind_bind_swap]
    · have e : ∀ (a : T) (rest : Fin n → T) (h : T),
          Function.update (Fin.cons (α := fun _ => T) a rest) j.succ h =
            Fin.cons (α := fun _ => T) a (Function.update rest j h) := fun a rest h =>
        (Fin.cons_update (α := fun _ => T) a rest j h).symm
      simp only [e]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun a _ => ?_
      exact finMapM_resample n (fun j => f j.succ) j
        (fun rest => K (Fin.cons (α := fun _ => T) a rest))

variable {ι : Type} [Fintype ι]

/-- **One value for every index of a finite type**, each drawn by `d`, one after the other. -/
noncomputable def drawAll (d : ProbComp T) : ProbComp (ι → T) :=
  (fun v i => v (Fintype.equivFin ι i)) <$> finMapM (Fintype.card ι) (fun _ => d)

/-- **To draw the value at one index again changes nothing**, whatever follows. -/
theorem drawAll_resample [DecidableEq ι] (d : ProbComp T) (i : ι) (K : (ι → T) → ProbComp Prop) :
    prEvent ((drawAll d : ProbComp (ι → T)) >>= K) =
      prEvent ((drawAll d : ProbComp (ι → T)) >>= fun v => d >>= fun h =>
        K (Function.update v i h)) := by
  unfold drawAll
  rw [bind_map_left, bind_map_left,
    finMapM_resample (Fintype.card ι) (fun _ => d) (Fintype.equivFin ι i)]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun v _ => ?_
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun h _ => ?_
  refine congrArg (fun g => prEvent (K g)) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hn
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hn,
      Function.update_of_ne fun he => hn ((Fintype.equivFin ι).injective he)]

end Family

/-! ## A run on a state with a second part that is drawn afresh -/

section Kernel

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ θ α : Type}

/-- **A run on a state that carries a second part, against the run on the first part.** `D`
draws the second part. If every step of `impl'`, from a second part drawn by `D`, has the
distribution of the step of `impl` on the first part followed by a second part drawn by `D`,
then every run has. -/
theorem ker_run (D : ProbComp θ) (impl' : QueryImpl spec (StateT (σ × θ) ProbComp))
    (impl : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s (K : spec.Range t × (σ × θ) → ProbComp Prop),
      prEvent (D >>= fun h => (impl' t).run (s, h) >>= K) =
        prEvent ((impl t).run s >>= fun w => D >>= fun h => K (w.1, (w.2, h))))
    (oa : OracleComp spec α) (s : σ) (K : α × (σ × θ) → ProbComp Prop) :
    prEvent (D >>= fun h => (simulateQ impl' oa).run (s, h) >>= K) =
      prEvent ((simulateQ impl oa).run s >>= fun w => D >>= fun h => K (w.1, (w.2, h))) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_run_query_bind, bind_assoc]
    rw [hstep t s fun z => (simulateQ impl' (k z.1)).run z.2 >>= K]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ih w.1 w.2

end Kernel

/-! ## A one-sided comparison on related states -/

section Rel

variable {σ τ α β : Type}

/-- **A one-sided comparison of two programs on related states.** Whatever is made of the
outcome of the first program, if it has probability 0 from a bad state and, on the possible
outcomes of the first program, is at most as likely as what is made of the outcome of the
second program whenever the two states are related, then it is at most as likely after the
first program as after the second. -/
def RelLe (R : σ → τ → Prop) (bad : σ → Prop) (mx : ProbComp (α × σ)) (my : ProbComp (α × τ)) :
    Prop :=
  ∀ (F : α × σ → ProbComp Prop) (G : α × τ → ProbComp Prop),
    (∀ z, bad z.2 → prEvent (F z) = 0) →
    (∀ a s t, (a, s) ∈ support mx → ¬bad s → R s t → prEvent (F (a, s)) ≤ prEvent (G (a, t))) →
    prEvent (mx >>= F) ≤ prEvent (my >>= G)

namespace RelLe

variable {R : σ → τ → Prop} {bad : σ → Prop}

/-- Two results on related states. -/
theorem pure (a : α) (s : σ) (t : τ) (h : ¬bad s → R s t) :
    RelLe R bad (Pure.pure (a, s)) (Pure.pure (a, t)) := fun F G hF hFG => by
  rw [pure_bind, pure_bind]
  by_cases hb : bad s
  · exact le_of_eq_of_le (hF (a, s) hb) zero_le
  · exact hFG a s t (by rw [support_pure]; rfl) hb (h hb)

/-- A program all of whose outcomes are bad compares with every program. -/
theorem of_bad {mx : ProbComp (α × σ)} (my : ProbComp (α × τ))
    (h : ∀ z ∈ support mx, bad z.2) : RelLe R bad mx my := fun F _ hF _ =>
  le_of_eq_of_le (prEvent_bind_eq_zero mx F fun z hz => hF z (h z hz)) zero_le

/-- **The comparison passes along a bind**, to other states and another relation. The second
parts compare from related states that the first program can reach, and the second part of
the first program gives only bad states from a bad state. -/
theorem bind {σ₂ τ₂ : Type} {R₂ : σ₂ → τ₂ → Prop} {bad₂ : σ₂ → Prop} {mx : ProbComp (α × σ)}
    {my : ProbComp (α × τ)} {f : α × σ → ProbComp (β × σ₂)} {g : α × τ → ProbComp (β × τ₂)}
    (h : RelLe R bad mx my)
    (hfg : ∀ a s t, (a, s) ∈ support mx → ¬bad s → R s t → RelLe R₂ bad₂ (f (a, s)) (g (a, t)))
    (hf : ∀ z, bad z.2 → ∀ w ∈ support (f z), bad₂ w.2) :
    RelLe R₂ bad₂ (mx >>= f) (my >>= g) := fun F G hF hFG => by
  rw [bind_assoc, bind_assoc]
  exact h (fun z => f z >>= F) (fun w => g w >>= G)
    (fun z hz => prEvent_bind_eq_zero _ _ fun w hw => hF w (hf z hz w hw))
    (fun a s t hm hs hR => hfg a s t hm hs hR F G hF fun b s2 t2 hm2 =>
      hFG b s2 t2 ((mem_support_bind_iff _ _ _).mpr ⟨(a, s), hm, hm2⟩))

/-- The comparison passes under a first part that is the same draw. -/
theorem bind_same {γ : Type} (d : ProbComp γ) {f : γ → ProbComp (α × σ)}
    {g : γ → ProbComp (α × τ)} (h : ∀ u ∈ support d, RelLe R bad (f u) (g u)) :
    RelLe R bad (d >>= f) (d >>= g) := fun F G hF hFG => by
  rw [bind_assoc, bind_assoc]
  exact prEvent_bind_mono_of_support d _ _ fun u hu => h u hu F G hF fun a s t hm =>
    hFG a s t ((mem_support_bind_iff _ _ _).mpr ⟨u, hu, hm⟩)

/-- A draw that only the second program makes. -/
theorem draw_right {γ : Type} (d : ProbComp γ) {mx : ProbComp (α × σ)}
    {g : γ → ProbComp (α × τ)} (h : ∀ u ∈ support d, RelLe R bad mx (g u)) :
    RelLe R bad mx (d >>= g) := fun F G hF hFG => by
  rw [bind_assoc, ← OracleComp.prEvent_bind_const d (mx >>= F)]
  exact prEvent_bind_mono_of_support d _ _ fun u hu => h u hu F G hF hFG

/-- Two draws of the first program made in the other order. -/
theorem swap_left {γ δ : Type} {d₁ : ProbComp γ} {d₂ : ProbComp δ}
    {f : γ → δ → ProbComp (α × σ)} {my : ProbComp (α × τ)}
    (h : RelLe R bad (d₂ >>= fun b => d₁ >>= fun a => f a b) my) :
    RelLe R bad (d₁ >>= fun a => d₂ >>= fun b => f a b) my := fun F G hF hFG => by
  have e : prEvent ((d₁ >>= fun a => d₂ >>= fun b => f a b) >>= F) =
      prEvent ((d₂ >>= fun b => d₁ >>= fun a => f a b) >>= F) := by
    simp only [bind_assoc]
    exact prEvent_bind_bind_swap _ _ _
  rw [e]
  refine h F G hF fun a s t hm => hFG a s t ?_
  obtain ⟨b, hb, hm⟩ := (mem_support_bind_iff _ _ _).mp hm
  obtain ⟨a', ha', hm⟩ := (mem_support_bind_iff _ _ _).mp hm
  exact (mem_support_bind_iff _ _ _).mpr ⟨a', ha', (mem_support_bind_iff _ _ _).mpr ⟨b, hb, hm⟩⟩

/-- A function of the result and of the state, on both sides, to other states and another
relation. -/
theorem map {mx : ProbComp (α × σ)} {my : ProbComp (α × τ)} {σ' τ' : Type}
    {R' : σ' → τ' → Prop} {bad' : σ' → Prop} (h : RelLe R bad mx my)
    (u : α × σ → β × σ') (v : α × τ → β × τ')
    (hbad : ∀ z, bad z.2 → bad' (u z).2)
    (huv : ∀ a s t, (a, s) ∈ support mx → ¬bad s → R s t →
      (u (a, s)).1 = (v (a, t)).1 ∧ (¬bad' (u (a, s)).2 → R' (u (a, s)).2 (v (a, t)).2)) :
    RelLe R' bad' (u <$> mx) (v <$> my) := fun F G hF hFG => by
  rw [bind_map_left, bind_map_left]
  refine h (fun z => F (u z)) (fun w => G (v w)) (fun z hz => hF _ (hbad z hz))
    fun a s t hm hs hR => ?_
  obtain ⟨e, hR'⟩ := huv a s t hm hs hR
  by_cases hb : bad' (u (a, s)).2
  · exact le_of_eq_of_le (hF _ hb) zero_le
  · have h1 := hFG (u (a, s)).1 (u (a, s)).2 (v (a, t)).2
      (by rw [support_map]; exact ⟨(a, s), hm, rfl⟩) hb (hR' hb)
    have e2 : ((u (a, s)).1, (v (a, t)).2) = v (a, t) := Prod.ext e rfl
    rw [e2] at h1
    exact h1

/-- A function of the state of the second program, to another relation. -/
theorem map_right {τ' : Type} {R' : σ → τ' → Prop} {mx : ProbComp (α × σ)}
    {my : ProbComp (α × τ)} (h : RelLe R bad mx my) (v : τ → τ')
    (hv : ∀ s t, R s t → R' s (v t)) :
    RelLe R' bad mx ((fun a : α × τ => (a.1, v a.2)) <$> my) := fun F G hF hFG => by
  rw [bind_map_left]
  exact h F (fun w => G (w.1, v w.2)) hF fun a s t hm hs hR => hFG a s (v t) hm hs (hv s t hR)

/-- **The comparison over a run.** Two handlers whose steps compare from related states, the
first of which keeps a bad state bad: their runs compare from related states. -/
theorem simulateQ_run {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT σ ProbComp)) (impl₂ : QueryImpl spec (StateT τ ProbComp))
    (hstep : ∀ t s s', ¬bad s → R s s' → RelLe R bad ((impl₁ t).run s) ((impl₂ t).run s'))
    (hbad : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (s' : τ) (h : ¬bad s → R s s') :
    RelLe R bad ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s') := by
  by_cases hb : bad s
  · exact of_bad _ fun z hz =>
      OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl₁ bad hbad
        oa hb z hz
  induction oa using OracleComp.inductionOn generalizing s s' with
  | pure a => exact pure a s s' h
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind]
    refine bind (hstep t s s' hb (h hb))
      (fun a s1 t1 _ hs1 hR1 => ih a s1 t1 (fun _ => hR1) hs1) fun z hz w hw => ?_
    exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl₁ bad
      hbad (k z.1) hz w hw

end RelLe

end Rel

end Group101Proof
