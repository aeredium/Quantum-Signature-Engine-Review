import Group101Proof.Sim.Additive
import Group101Proof.Statement.Basic

/-!
# A game with one draw left open

`Sim/Plan.md`, section 5, hop G8 (the paper's Appendix G, Game 9). The hybrid of the hop
changes the draw of one slot. A game in which one draw is left open, to be filled by a program
`X`, and in which that draw is made at most once, has a probability that depends on `X` in
one way only: something is run first, then `X`, then something that reads the outcome of `X`.
This file names that property and proves what the hop needs of it.

* `Aff N G`: the number `G X` is the probability of an event of "a first part, then `X`, then
  a last part that reads the outcome of `X` through `N`";
* `Aff.const`, `Aff.hole`, `Aff.bind`, `Aff.congr`: how the property is built;
* `Aff.six`: an inequality between six fillings that holds for every last part holds for the
  game. It is the form in which the hop of a refused slot (`rejected_branch_bound`) is carried
  from one slot to a game;
* `Aff.lazy`: a filling that first draws a value and then uses it gives the same number as
  drawing the value before the game. This is what lets a distinguisher be handed the value;
* `famDraw`, `aff_finMapM`: the draws of the slots of one attempt, of which at most one is
  the open one, have the property.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

variable {Δ Δ' : Type}

/-- **A number that depends on an open draw in the one way.** There are a first part `pre`
and a last part `K` such that, for every filling `X` of the open draw, `G X` is the
probability of the event of: `pre`, then `X`, then `K` on the outcome of `pre` and on the
outcome of `X` seen through `N`. -/
def Aff (N : Δ → Δ') (G : ProbComp Δ → ℝ≥0∞) : Prop :=
  ∃ (P : Type) (pre : ProbComp P) (K : P → Δ' → ProbComp Prop),
    ∀ X : ProbComp Δ, G X = prEvent (pre >>= fun p => X >>= fun a => K p (N a))

namespace Aff

variable {N : Δ → Δ'}

/-- A number that does not depend on the open draw. -/
theorem const (c : ProbComp Prop) : Aff N (fun _ : ProbComp Δ => prEvent c) :=
  ⟨Unit, pure (), fun _ _ => c, fun X => by
    rw [pure_bind]
    exact (OracleComp.prEvent_bind_const X c).symm⟩

/-- The open draw followed by a last part. -/
theorem hole (K : Δ' → ProbComp Prop) :
    Aff N (fun X : ProbComp Δ => prEvent (X >>= fun a => K (N a))) :=
  ⟨Unit, pure (), fun _ => K, fun X => by rw [pure_bind]⟩

/-- Equal numbers have the property together. -/
theorem congr {G G' : ProbComp Δ → ℝ≥0∞} (h : Aff N G) (hG : ∀ X, G' X = G X) : Aff N G' := by
  obtain ⟨P, pre, K, hK⟩ := h
  exact ⟨P, pre, K, fun X => (hG X).trans (hK X)⟩

/-- **A common first draw keeps the property.** -/
theorem bind {W : Type} (m : ProbComp W) (g : ProbComp Δ → W → ProbComp Prop)
    (h : ∀ w, Aff N (fun X => prEvent (g X w))) :
    Aff N (fun X => prEvent (m >>= g X)) := by
  choose P pre K hK using h
  refine ⟨Σ w, P w, m >>= fun w => (Sigma.mk w) <$> pre w, fun x => K x.1 x.2, fun X => ?_⟩
  rw [bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  rw [bind_map_left]
  exact hK w X

/-- Sums of three terms on each side, under a common draw. -/
theorem lintegral_six {P : Type} (pre : ProbComp P) (c e : ℝ≥0∞)
    (a u x b r v : P → ℝ≥0∞)
    (h : ∀ p, a p + u p + c * x p ≤ b p + r p + c * v p + e) :
    letI : MeasurableSpace P := ⊤
    ∫⁻ p, a p ∂𝒟[pre] + ∫⁻ p, u p ∂𝒟[pre] + c * ∫⁻ p, x p ∂𝒟[pre] ≤
      ∫⁻ p, b p ∂𝒟[pre] + ∫⁻ p, r p ∂𝒟[pre] + c * ∫⁻ p, v p ∂𝒟[pre] + e := by
  let : MeasurableSpace P := ⊤
  have he : e = ∫⁻ _, e ∂𝒟[pre] := by
    rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  rw [he, ← lintegral_const_mul c Measurable.of_discrete,
    ← lintegral_const_mul c Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono h

/-- The same for events after a common draw. -/
theorem prEvent_bind_six {P : Type} (pre : ProbComp P) (c e : ℝ≥0∞)
    (a u x b r v : P → ProbComp Prop)
    (h : ∀ p, prEvent (a p) + prEvent (u p) + c * prEvent (x p) ≤
      prEvent (b p) + prEvent (r p) + c * prEvent (v p) + e) :
    prEvent (pre >>= a) + prEvent (pre >>= u) + c * prEvent (pre >>= x) ≤
      prEvent (pre >>= b) + prEvent (pre >>= r) + c * prEvent (pre >>= v) + e := by
  let : MeasurableSpace P := ⊤
  simp only [prEvent_bind_eq_lintegral']
  exact lintegral_six pre c e _ _ _ _ _ _ h

/-- **An inequality between six fillings passes from every last part to the game.** If, for
every last part `K`, the fillings `XA`, `XU`, `XC` on one side and `XB`, `XR`, `XV` on the
other satisfy the inequality with the weight `c` on the third of each side and the error
`e`, then so do the numbers of the game. -/
theorem six {G : ProbComp Δ → ℝ≥0∞} (h : Aff N G) (c e : ℝ≥0∞)
    (XA XU XC XB XR XV : ProbComp Δ)
    (hloc : ∀ K : Δ' → ProbComp Prop,
      prEvent (XA >>= fun a => K (N a)) + prEvent (XU >>= fun a => K (N a)) +
          c * prEvent (XC >>= fun a => K (N a)) ≤
        prEvent (XB >>= fun a => K (N a)) + prEvent (XR >>= fun a => K (N a)) +
          c * prEvent (XV >>= fun a => K (N a)) + e) :
    G XA + G XU + c * G XC ≤ G XB + G XR + c * G XV + e := by
  obtain ⟨P, pre, K, hK⟩ := h
  simp only [hK]
  exact prEvent_bind_six pre c e _ _ _ _ _ _ fun p => hloc (K p)

/-- **A value drawn in the open draw may be drawn before the game.** If the filling `Xg v`
gives the number of the program `g v`, for every value `v`, then the filling that draws `v`
by `src` and goes on as `Xg v` gives the number of: draw `v` by `src`, then `g v`. -/
theorem lazy {G : ProbComp Δ → ℝ≥0∞} (h : Aff N G) {V : Type} (src : ProbComp V)
    (Xg : V → ProbComp Δ) (g : V → ProbComp Prop) (hg : ∀ v, G (Xg v) = prEvent (g v)) :
    G (src >>= Xg) = prEvent (src >>= g) := by
  obtain ⟨P, pre, K, hK⟩ := h
  rw [hK]
  simp only [bind_assoc]
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun v _ => ?_
  rw [← hg v, hK]

end Aff

/-- **The draw at a place of a hybrid**: the draw `new` before the place `i`, the open draw
`X` at the place `i`, and the draw `old` after it. -/
def famDraw (new old X : ProbComp Δ) (i pos : ℕ) : ProbComp Δ :=
  if pos < i then new else if pos = i then X else old

/-- After the open place every draw is the draw `old`. -/
theorem famDraw_of_lt (new old X : ProbComp Δ) {i pos : ℕ} (h : i < pos) :
    famDraw new old X i pos = old := by
  unfold famDraw
  rw [if_neg (by omega), if_neg (by omega)]

/-- Before the open place every draw is the draw `new`. -/
theorem famDraw_of_gt (new old X : ProbComp Δ) {i pos : ℕ} (h : pos < i) :
    famDraw new old X i pos = new := by
  unfold famDraw
  rw [if_pos h]

/-- Away from the open place the draw does not depend on the filling. -/
theorem famDraw_of_ne (new old X X' : ProbComp Δ) {i pos : ℕ} (h : pos ≠ i) :
    famDraw new old X i pos = famDraw new old X' i pos := by
  unfold famDraw
  rw [if_neg h, if_neg h]

/-- At the open place the draw is the filling. -/
theorem famDraw_self (new old X : ProbComp Δ) (i : ℕ) : famDraw new old X i i = X := by
  unfold famDraw
  rw [if_neg (lt_irrefl i), if_pos rfl]

/-- A hybrid with the draw `new` at its open place is the hybrid one place on with the draw
`old` at its open place. -/
theorem famDraw_new (new old : ProbComp Δ) (i pos : ℕ) :
    famDraw new old new i pos = famDraw new old old (i + 1) pos := by
  unfold famDraw
  by_cases h1 : pos < i
  · rw [if_pos h1, if_pos (show pos < i + 1 by omega)]
  · by_cases h2 : pos = i
    · subst h2
      rw [if_neg h1, if_pos rfl, if_pos (Nat.lt_succ_self pos)]
    · have h3 : ¬ pos < i + 1 := fun h => h2 (Nat.eq_of_lt_succ_of_not_lt h h1)
      rw [if_neg h1, if_neg h2, if_neg h3, ite_self]

/-- **The slots of one attempt in a hybrid have the property.** The slots are drawn in order
at the places `off`, `off + 1`, …; at most one of them is the open place. What follows reads
the draws through `N`, slot by slot. -/
theorem aff_finMapM (N : Δ → Δ') (new old : ProbComp Δ) (i : ℕ) :
    ∀ (n off : ℕ) (R : (Fin n → Δ') → ProbComp Prop),
      Aff N (fun X => prEvent (Statement.finMapM n
        (fun s : Fin n => famDraw new old X i (off + s)) >>= fun d => R (fun s => N (d s))))
  | 0, off, R => by
    refine (Aff.const (R (fun s => s.elim0))).congr fun X => ?_
    change prEvent ((pure Fin.elim0 : ProbComp (Fin 0 → Δ)) >>= fun d => R (fun s => N (d s))) = _
    rw [pure_bind]
    exact congrArg (fun f => prEvent (R f)) (funext fun s => s.elim0)
  | n + 1, off, R => by
    have hcons : ∀ (a : Δ) (rest : Fin n → Δ),
        (fun s : Fin (n + 1) => N (Fin.cons (α := fun _ => Δ) a rest s)) =
          Fin.cons (α := fun _ => Δ') (N a) (fun s => N (rest s)) := fun a rest =>
      funext fun s => by refine Fin.cases ?_ (fun j => ?_) s <;> rfl
    have hpos : ∀ s : Fin n, off + ((s.succ : Fin (n + 1)) : ℕ) = off + 1 + (s : ℕ) := fun s => by
      rw [Fin.val_succ]
      omega
    have hrun : ∀ X : ProbComp Δ,
        prEvent (Statement.finMapM (n + 1)
          (fun s : Fin (n + 1) => famDraw new old X i (off + s)) >>= fun d =>
            R (fun s => N (d s))) =
        prEvent (famDraw new old X i off >>= fun a =>
          Statement.finMapM n (fun s : Fin n => famDraw new old X i (off + 1 + s)) >>=
            fun rest => R (Fin.cons (α := fun _ => Δ') (N a) (fun s => N (rest s)))) := fun X => by
      change prEvent ((famDraw new old X i (off + ((0 : Fin (n + 1)) : ℕ)) >>= fun a =>
        Statement.finMapM n (fun s : Fin n => famDraw new old X i (off + (s.succ : Fin (n + 1)))) >>=
          fun rest => pure (Fin.cons (α := fun _ => Δ) a rest)) >>= fun d =>
            R (fun s => N (d s))) = _
      simp only [bind_assoc, pure_bind, hcons, hpos]
      rfl
    by_cases hi : off = i
    · subst hi
      have htail : ∀ X : ProbComp Δ, (fun s : Fin n => famDraw new old X off (off + 1 + s)) =
          fun _ => old := fun X => funext fun s => famDraw_of_lt new old X (by omega)
      refine (Aff.hole (N := N) (fun b => Statement.finMapM n (fun _ : Fin n => old) >>=
        fun rest => R (Fin.cons (α := fun _ => Δ') b (fun s => N (rest s))))).congr fun X => ?_
      rw [hrun X, famDraw_self, htail X]
    · have hhead : ∀ X : ProbComp Δ, famDraw new old X i off = famDraw new old old i off :=
        fun X => famDraw_of_ne new old X old hi
      refine (Aff.bind (N := N) (famDraw new old old i off) (fun X a =>
        Statement.finMapM n (fun s : Fin n => famDraw new old X i (off + 1 + s)) >>=
          fun rest => R (Fin.cons (α := fun _ => Δ') (N a) (fun s => N (rest s))))
        (fun a => aff_finMapM N new old i n (off + 1)
          (fun d' => R (Fin.cons (α := fun _ => Δ') (N a) d')))).congr fun X => ?_
      rw [hrun X, hhead X]

end Group101Proof
