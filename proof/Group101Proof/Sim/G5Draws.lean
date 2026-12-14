import Group101Proof.Sim.G5Mu

/-!
# Two orders of the draws of an attempt

`Sim/PlanG5.md`, section 1 (b). The game G4 draws, at a `round2`, a seed for every slot and
then a mask for every slot; the game `g5Run` draws a seed and a mask slot by slot. This file
gives the fact for programs that only sample, and two rules for the one-sided comparison
`RelLe` that the comparison of the two games uses. Nothing here speaks of a scheme.

* `finMapM_pair_law`: a pair drawn for every index in turn, against all first parts drawn
  and then all second parts: whatever follows, the two have one law;
* `RelLe.draw_left`: a draw that only the first program makes;
* `RelLe.right_law`: the second program may be replaced by one with the same law.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A pair drawn for every index in turn has the law of all first parts drawn and then all
second parts**, whatever follows. -/
theorem finMapM_pair_law {A B : Type} (da : ProbComp A) (db : ProbComp B) :
    ∀ (n : ℕ) (K : (Fin n → A × B) → ProbComp Prop),
      prEvent (finMapM n (fun _ => da >>= fun a => db >>= fun b => pure (a, b)) >>= K) =
        prEvent (finMapM n (fun _ => da) >>= fun a => finMapM n (fun _ => db) >>= fun b =>
          K (fun i => (a i, b i)))
  | 0, K => by
    change prEvent ((pure Fin.elim0 : ProbComp _) >>= K) =
      prEvent ((pure Fin.elim0 : ProbComp _) >>= fun a =>
        (pure Fin.elim0 : ProbComp _) >>= fun b => K (fun i => (a i, b i)))
    rw [pure_bind, pure_bind, pure_bind]
    exact congrArg (fun g => prEvent (K g)) (funext fun i => i.elim0)
  | n + 1, K => by
    have hrun : ∀ {T : Type} (f : Fin (n + 1) → ProbComp T)
        (K' : (Fin (n + 1) → T) → ProbComp Prop), finMapM (n + 1) f >>= K' =
        f 0 >>= fun a => finMapM n (fun j => f j.succ) >>= fun rest =>
          K' (Fin.cons (α := fun _ => T) a rest) := fun {T} f K' => by
      change (f 0 >>= fun a => finMapM n (fun j => f j.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => T) a rest)) >>= K' = _
      simp only [bind_assoc, pure_bind]
    rw [hrun, hrun]
    simp only [bind_assoc, pure_bind]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun a0 _ => ?_
    -- the second part of the first index is moved behind the first parts of the others
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun b0 _ =>
      finMapM_pair_law da db n fun rest => K (Fin.cons (α := fun _ => A × B) (a0, b0) rest)) ?_
    refine Eq.trans (prEvent_bind_bind_swap _ _ _) ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun ra _ => ?_
    rw [hrun]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun b0 _ => ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rb _ => ?_
    refine congrArg (fun g => prEvent (K g)) (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

namespace RelLe

variable {σ τ α : Type} {R : σ → τ → Prop} {bad : σ → Prop}

/-- A draw that only the first program makes. -/
theorem draw_left {γ : Type} (d : ProbComp γ) {f : γ → ProbComp (α × σ)}
    {my : ProbComp (α × τ)} (h : ∀ u ∈ support d, RelLe R bad (f u) my) :
    RelLe R bad (d >>= f) my := fun F G hF hFG => by
  rw [bind_assoc]
  exact prEvent_bind_le_const d _ _ fun u hu => h u hu F G hF fun a s t hm =>
    hFG a s t ((mem_support_bind_iff _ _ _).mpr ⟨u, hu, hm⟩)

/-- The second program may be replaced by one with the same law. -/
theorem right_law {mx : ProbComp (α × σ)} {my my' : ProbComp (α × τ)} (h : RelLe R bad mx my')
    (e : ∀ G : α × τ → ProbComp Prop, prEvent (my' >>= G) = prEvent (my >>= G)) :
    RelLe R bad mx my := fun F G hF hFG => le_of_le_of_eq (h F G hF hFG) (e G)

end RelLe

end Group101Proof
