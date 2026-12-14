import Group101Proof.Sim.G4Mono

/-!
# An answer kept beside the state before it is asked

`Sim/Plan.md`, section 5, game G4, the route for the comparison, step (i). The game G4a keeps
answers of the oracle beside the table before anybody asks for them. That it is the game G3
in distribution rests on one fact about a handler with values in `StateT σ ProbComp`: an
answer drawn and kept at an input that nothing holds yet may as well be drawn when the input
is first asked. This file states that fact for programs and carries it over a run. Nothing
here speaks of a scheme.

* `Eager D held put mx`: from a state in which the input is not held, to draw a value by `D`,
  keep it with `put` and then run `mx` is to run `mx` and, where the input is still not held
  afterwards, to draw the value and keep it then;
* `Eager.of_comm`: a program that does not look at the input has the property;
* `Eager.bind`, `Eager.bind_pre`, `Eager.comp_pre`, `Eager.pair`: how it passes through a
  program;
* `Eager.simulateQ_run`: if every step of a handler has the property, so has every run;
* `Eager.drop`: so a value kept at an input that is not held changes nothing of what follows,
  when what is made of the last state does not change either;
* `Eager.of_law`: the property passes to a program with the same law;
* `seqFold`, `seqFold_map`, `finMapM_fold_law`: a state changed once for every index with a
  value drawn for it; to draw the values of all indices first is to draw each in its turn.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

section Eager

variable {σ U α β : Type}

/-- **A value kept before it is asked may be drawn when it is asked.** `held s` says that the
state `s` holds the input; `put u s` is the state with the value `u` kept at it; `D` draws a
value. From a state that does not hold the input, whatever follows: to draw a value, keep it
and run `mx` is to run `mx` and then, where the state still does not hold the input, to draw
a value and keep it. -/
def Eager (D : ProbComp U) (held : σ → Bool) (put : U → σ → σ) (mx : σ → ProbComp (α × σ)) :
    Prop :=
  ∀ s, held s = false → ∀ K : α × σ → ProbComp Prop,
    prEvent (D >>= fun u => mx (put u s) >>= K) =
      prEvent (mx s >>= fun w =>
        if held w.2 = true then K w else D >>= fun u => K (w.1, put u w.2))

namespace Eager

variable {D : ProbComp U} {held : σ → Bool} {put : U → σ → σ}

/-- A program that does not look at the input: it does the same from a state with a value
kept, and leaves the input not held. -/
theorem of_comm {mx : σ → ProbComp (α × σ)}
    (hc : ∀ u s, held s = false →
      mx (put u s) = (fun w : α × σ => (w.1, put u w.2)) <$> mx s)
    (hk : ∀ s, held s = false → ∀ w ∈ support (mx s), held w.2 = false) :
    Eager D held put mx := by
  intro s hs K
  have e : ∀ u, mx (put u s) >>= K = mx s >>= fun w => K (w.1, put u w.2) := fun u => by
    rw [hc u s hs, bind_map_left]
  simp only [e]
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
  rw [ite_eq_right (by rw [hk s hs w hw]; exact Bool.false_ne_true)]

/-- **The property passes along a bind**, when the second part keeps a held input held. -/
theorem bind {mx : σ → ProbComp (α × σ)} {f : α → σ → ProbComp (β × σ)}
    (h : Eager D held put mx) (hf : ∀ a, Eager D held put (f a))
    (hm : ∀ a s, held s = true → ∀ w ∈ support (f a s), held w.2 = true) :
    Eager D held put (fun s => mx s >>= fun w => f w.1 w.2) := by
  intro s hs K
  have e : ∀ u, (mx (put u s) >>= fun w => f w.1 w.2) >>= K =
      mx (put u s) >>= fun w => f w.1 w.2 >>= K := fun u => bind_assoc _ _ _
  simp only [e]
  refine (h s hs (fun w => f w.1 w.2 >>= K)).trans ?_
  rw [bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  by_cases hw : held w.2 = true
  · rw [ite_eq_left hw]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w' hw' => ?_
    rw [ite_eq_left (hm w.1 w.2 hw w' hw')]
  · rw [ite_eq_right hw]
    exact hf w.1 w.2 (Bool.eq_false_iff.mpr hw) K

/-- The property passes under a first part that draws without the state. -/
theorem bind_pre {γ : Type} (d : ProbComp γ) {f : γ → σ → ProbComp (α × σ)}
    (h : ∀ c, Eager D held put (f c)) : Eager D held put (fun s => d >>= fun c => f c s) := by
  intro s hs K
  have e : ∀ u, (d >>= fun c => f c (put u s)) >>= K = d >>= fun c => f c (put u s) >>= K :=
    fun u => bind_assoc _ _ _
  simp only [e]
  rw [OracleComp.prEvent_bind_bind_swap, bind_assoc]
  exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => h c s hs K

/-- The property passes to a program run from a changed state, when the change does not
look at the input. -/
theorem comp_pre {mx : σ → ProbComp (α × σ)} (h : Eager D held put mx) (g : σ → σ)
    (hg : ∀ u s, g (put u s) = put u (g s)) (hh : ∀ s, held (g s) = held s) :
    Eager D held put (fun s => mx (g s)) := by
  intro s hs K
  have e := h (g s) ((hh s).trans hs) K
  simp only [hg]
  exact e

/-- The property passes to a state with a second part beside it, which the program does not
read. -/
theorem pair {γ : Type} (φ : γ → γ) {mx : σ → ProbComp (α × σ)} (h : Eager D held put mx) :
    Eager D (fun s : γ × σ => held s.2) (fun u s => (s.1, put u s.2))
      (fun s : γ × σ => (fun a : α × σ => (a.1, (φ s.1, a.2))) <$> mx s.2) := by
  intro s hs K
  simp only [bind_map_left]
  exact h s.2 hs (fun a => K (a.1, (φ s.1, a.2)))

/-- **The property over a run.** If every step of a handler has it and keeps a held input
held, every run has it. -/
theorem simulateQ_run {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t, Eager D held put (fun s => (impl t).run s))
    (hm : ∀ t s, held s = true → ∀ w ∈ support ((impl t).run s), held w.2 = true)
    (oa : OracleComp spec α) : Eager D held put (fun s => (simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    refine of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
    · rw [simulateQ_pure]
      change (pure (a, put u s) : ProbComp (α × σ)) =
        (fun w : α × σ => (w.1, put u w.2)) <$> (pure (a, s) : ProbComp (α × σ))
      rw [map_pure]
    · rw [simulateQ_pure] at hw
      change w ∈ support (pure (a, s) : ProbComp _) at hw
      rw [support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hs
  | query_bind t k ih =>
    have e : (fun s => (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s) =
        fun s => (impl t).run s >>= fun w => (simulateQ impl (k w.1)).run w.2 :=
      funext fun s => simulateQ_run_query_bind impl t k s
    rw [e]
    exact bind (hstep t) (fun a => ih a) fun a s hs w hw =>
      OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad impl
        (fun s => held s = true) hm (k a) hs w hw

/-- **A value kept at an input that is not held changes nothing of what follows**, when what
is made of the outcome does not change by a value kept at an input that is still not held. -/
theorem drop {mx : σ → ProbComp (α × σ)} (h : Eager D held put mx) (s : σ)
    (hs : held s = false) (K : α × σ → ProbComp Prop)
    (hK : ∀ a s, held s = false →
      prEvent (D >>= fun u => K (a, put u s)) = prEvent (K (a, s))) :
    prEvent (D >>= fun u => mx (put u s) >>= K) = prEvent (mx s >>= K) := by
  rw [h s hs K]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  by_cases hw : held w.2 = true
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw]
    exact hK w.1 w.2 (Bool.eq_false_iff.mpr hw)

/-- The property passes to a program with the same law: one that gives every event of what
follows the probability that the first gives it. -/
theorem of_law {mx mx' : σ → ProbComp (α × σ)} (h : Eager D held put mx')
    (hl : ∀ s (K : α × σ → ProbComp Prop), prEvent (mx s >>= K) = prEvent (mx' s >>= K)) :
    Eager D held put mx := by
  intro s hs K
  refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => hl (put u s) K) ?_
  exact (h s hs K).trans (hl s _).symm

end Eager

end Eager

/-! ## Values drawn first, or drawn when they are used -/

section SeqFold

open Statement

variable {T σ : Type}

/-- **A state changed once for every index of a list, each time with a value drawn then.** -/
def seqFold {ι : Type} (D : ProbComp T) (step : ι → T → σ → σ) : List ι → σ → ProbComp σ
  | [], y => pure y
  | i :: l, y => D >>= fun t => seqFold D step l (step i t y)

theorem seqFold_map {ι κ : Type} (D : ProbComp T) (step : κ → T → σ → σ) (g : ι → κ) :
    ∀ (l : List ι) (y : σ), seqFold D step (l.map g) y = seqFold D (fun i => step (g i)) l y
  | [], _ => rfl
  | i :: l, y => by
    change (D >>= fun t => seqFold D step (l.map g) (step (g i) t y)) =
      D >>= fun t => seqFold D (fun i => step (g i)) l (step (g i) t y)
    exact bind_congr fun t => seqFold_map D step g l _

/-- **Values drawn first for every index, or each drawn when its index is handled**: the state
changed with the values of a family drawn first has the law of the state changed with each
value drawn in its turn, for whatever follows. -/
theorem finMapM_fold_law (D : ProbComp T) : ∀ (n : ℕ) (step : Fin n → T → σ → σ) (y : σ)
    (K : σ → ProbComp Prop),
    prEvent (finMapM n (fun _ => D) >>= fun v =>
        K ((List.finRange n).foldl (fun acc i => step i (v i) acc) y)) =
      prEvent (seqFold D step (List.finRange n) y >>= K)
  | 0, step, y, K => by
    change prEvent ((pure Fin.elim0 : ProbComp (Fin 0 → T)) >>= fun v =>
      K ((List.finRange 0).foldl (fun acc i => step i (v i) acc) y)) = _
    rw [pure_bind, List.finRange_zero]
    change prEvent (K y) = prEvent ((pure y : ProbComp σ) >>= K)
    rw [pure_bind]
  | n + 1, step, y, K => by
    have hrun : ∀ K' : (Fin (n + 1) → T) → ProbComp Prop,
        finMapM (n + 1) (fun _ => D) >>= K' =
          D >>= fun a => finMapM n (fun _ => D) >>= fun rest =>
            K' (Fin.cons (α := fun _ => T) a rest) := fun K' => by
      change (D >>= fun a => finMapM n (fun _ => D) >>= fun rest =>
        pure (Fin.cons (α := fun _ => T) a rest)) >>= K' = _
      simp only [bind_assoc, pure_bind]
    rw [hrun, List.finRange_succ]
    change _ = prEvent ((D >>= fun t =>
      seqFold D step ((List.finRange n).map Fin.succ) (step 0 t y)) >>= K)
    rw [bind_assoc]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun a _ => ?_
    rw [seqFold_map, ← finMapM_fold_law D n (fun i => step i.succ) (step 0 a y) K]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rest _ => ?_
    rw [List.foldl_cons, List.foldl_map]
    rfl

end SeqFold

end Group101Proof
