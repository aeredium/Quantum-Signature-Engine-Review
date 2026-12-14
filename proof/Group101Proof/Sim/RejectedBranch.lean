import Group101Proof.Sim.Rejection

/-!
# The vector of a refused slot becomes uniform

`Sim/Plan.md`, section 5, hop G8 (the paper's Appendix G, Game 9, and its Lemma G.2). In one
slot a mask `r` is drawn; its full response `zOf r` is tested; an accepted slot goes on with
the mask, a refused slot goes on with the vector `w (zOf r)` alone. The hop replaces the vector
of a refused slot by a uniform one.

The paper bounds the hop by a Module-LWE problem for the law of a refused response and reduces
that problem to two others by a lemma of another work. Here the hop is split by an identity of
probabilities, with no conditional law:

* `rejected_branch_identity`: the two games differ by the difference between the real and the
  uniform vector for the program "go on as for a refused slot", less the same difference on
  the accepted masks only;
* `accepted_le`, `accepted_ge`: on the accepted masks, a program of the response is run as
  often as on the target scaled by `M⁻¹`, up to `ε * M⁻¹`, under the two hypotheses of the
  rejection lemma;
* `rejected_branch_bound`: together. The hop costs the difference for the masks, `M⁻¹` times
  the difference for the target, and `ε * M⁻¹`.

The three differences are those of the Module-LWE games of the statement for the masks and for
the target, played by programs that a later file names. Everything is a finite sum.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

variable {R Z V : Type}

/-- An event of a program returned after a draw, as a sum over the draw. -/
theorem prEvent_bind_eq_lintegral' (mx : ProbComp Z) (f : Z → ProbComp Prop) :
    letI : MeasurableSpace Z := ⊤
    prEvent (mx >>= f) = ∫⁻ a, prEvent (f a) ∂𝒟[mx] := by
  let : MeasurableSpace Z := ⊤
  exact prEvent_bind_of_discrete mx f

/-- A program and its negation have the whole probability between them. -/
theorem prEvent_add_not (my : ProbComp Prop) :
    prEvent my + prEvent ((fun x : Prop => ¬ x) <$> my) = 1 := by
  have h := prEvent_add_prEvent_not_eq_prEvent_true my (fun x => x)
  rw [prEvent_true_eq_one] at h
  simpa only [id_map'] using h

/-- **On the accepted values, a program runs at most as often as on the target, scaled.** If
an accepted value is, for every event, at most `c` times as likely as under `chi`, then a
program `K` of the value that is run only when the value is accepted says yes at most `c` times
as often as `K` on `chi`. -/
theorem accepted_le (X chi : ProbComp Z) (acc : Z → Bool) (c : ℝ≥0∞)
    (hratio : ∀ p : Z → Prop,
      Pr{let z ← X}[acc z = true ∧ p z] ≤ c * Pr{let z ← chi}[p z])
    (K : Z → ProbComp Prop) :
    prEvent (X >>= fun z => if acc z then K z else pure False) ≤ c * prEvent (chi >>= K) := by
  let : MeasurableSpace Z := ⊤
  rw [prEvent_bind_eq_lintegral', prEvent_bind_eq_lintegral']
  have hm : (𝒟[X]).restrict {z | acc z = true} ≤ c • 𝒟[chi] := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs]
    have h := hratio fun z => z ∈ s
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete] at h
    have hset : s ∩ {z | acc z = true} = {z | acc z = true ∧ z ∈ s} := by
      ext z
      exact and_comm
    rw [hset]
    simpa using h
  have he : ∫⁻ z, prEvent (if acc z then K z else pure False) ∂𝒟[X] =
      ∫⁻ z in {z | acc z = true}, prEvent (K z) ∂𝒟[X] := by
    rw [← lintegral_indicator MeasurableSet.of_discrete]
    refine lintegral_congr fun z => ?_
    by_cases h : acc z = true
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [he]
  refine (lintegral_mono' hm le_rfl).trans ?_
  rw [lintegral_smul_measure]
  rfl

/-- On the accepted values, a program and its negation have the chance of acceptance between
them. -/
theorem accepted_add_not (X : ProbComp Z) (acc : Z → Bool) (K : Z → ProbComp Prop) :
    prEvent (X >>= fun z => if acc z then K z else pure False) +
        prEvent (X >>= fun z => if acc z then (fun x : Prop => ¬ x) <$> K z else pure False) =
      Pr{let z ← X}[acc z = true] := by
  let : MeasurableSpace Z := ⊤
  have h3 : Pr{let z ← X}[acc z = true] = prEvent (X >>= fun z => pure (acc z = true)) := by
    rw [bind_pure_comp]
  rw [h3, prEvent_bind_eq_lintegral', prEvent_bind_eq_lintegral', prEvent_bind_eq_lintegral',
    ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_congr fun z => ?_
  by_cases h : acc z = true
  · simp only [h, ↓reduceIte, prEvent_pure_prop]
    exact prEvent_add_not (K z)
  · simp [h]

/-- **On the accepted values, a program runs at least as often as on the target, scaled, up to
`ε * M⁻¹`.** Under the two hypotheses of the rejection lemma, with `M` not zero and `ε ≤ 1`. -/
theorem accepted_ge (X chi : ProbComp Z) (acc : Z → Bool) (M ε : ℝ≥0∞) (hM0 : M ≠ 0)
    (hratio : ∀ p : Z → Prop,
      Pr{let z ← X}[acc z = true ∧ p z] ≤ M⁻¹ * Pr{let z ← chi}[p z])
    (hacc : (1 - ε) * M⁻¹ ≤ Pr{let z ← X}[acc z = true]) (hε : ε ≤ 1)
    (K : Z → ProbComp Prop) :
    M⁻¹ * prEvent (chi >>= K) ≤
      prEvent (X >>= fun z => if acc z then K z else pure False) + ε * M⁻¹ := by
  let : MeasurableSpace Z := ⊤
  have hinvtop : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hM0
  set A := prEvent (X >>= fun z => if acc z then K z else pure False) with hA
  have h1 := accepted_le X chi acc M⁻¹ hratio fun z => (fun x : Prop => ¬ x) <$> K z
  have h2 : prEvent (chi >>= K) + prEvent (chi >>= fun z => (fun x : Prop => ¬ x) <$> K z) =
      1 := by
    rw [prEvent_bind_eq_lintegral', prEvent_bind_eq_lintegral',
      ← lintegral_add_left Measurable.of_discrete]
    have hc : ∀ z, prEvent (K z) + prEvent ((fun x : Prop => ¬ x) <$> K z) = 1 :=
      fun z => prEvent_add_not (K z)
    simp only [hc, lintegral_const, one_mul]
    exact evalDist_apply_univ_eq_one chi
  have h3 := accepted_add_not X acc K
  rw [← hA] at h3
  -- Both sides are compared after the least chance of acceptance is added.
  have hfin : (1 - ε) * M⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top one_ne_top tsub_le_self) hinvtop
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  have hsum : ε * M⁻¹ + (1 - ε) * M⁻¹ = M⁻¹ := by
    rw [← add_mul, add_tsub_cancel_of_le hε, one_mul]
  rw [add_assoc, hsum]
  calc M⁻¹ * prEvent (chi >>= K) + (1 - ε) * M⁻¹
      ≤ M⁻¹ * prEvent (chi >>= K) + Pr{let z ← X}[acc z = true] := add_le_add le_rfl hacc
    _ = M⁻¹ * prEvent (chi >>= K) + (A +
          prEvent (X >>= fun z =>
            if acc z then (fun x : Prop => ¬ x) <$> K z else pure False)) := by rw [h3]
    _ ≤ M⁻¹ * prEvent (chi >>= K) + (A +
          M⁻¹ * prEvent (chi >>= fun z => (fun x : Prop => ¬ x) <$> K z)) :=
        add_le_add le_rfl (add_le_add le_rfl h1)
    _ = A + M⁻¹ * (prEvent (chi >>= K) +
          prEvent (chi >>= fun z => (fun x : Prop => ¬ x) <$> K z)) := by ring
    _ = A + M⁻¹ := by rw [h2, mul_one]

/-- **The hop of a refused slot, as an identity.** `mu` draws a mask, `acc` says whether its
slot is accepted, `w` is its vector, `U` draws a uniform vector, `Ka` goes on after an accepted
slot and `Kr` after a refused one. The game with the real vector in a refused slot, the uniform
world of `Kr`, and the real world of `Kr` on the accepted masks weigh as much as the game with
a uniform vector in a refused slot, the real world of `Kr`, and the uniform world of `Kr` on
the accepted masks. -/
theorem rejected_branch_identity (mu : ProbComp R) (acc : R → Bool) (w : R → V)
    (U : ProbComp V) (Ka : R → ProbComp Prop) (Kr : V → ProbComp Prop) :
    prEvent (mu >>= fun r => if acc r then Ka r else Kr (w r)) + prEvent (U >>= Kr) +
        prEvent (mu >>= fun r => if acc r then Kr (w r) else pure False) =
      prEvent (mu >>= fun r => if acc r then Ka r else U >>= Kr) +
        prEvent (mu >>= fun r => Kr (w r)) +
        prEvent (mu >>= fun r => if acc r then U >>= Kr else pure False) := by
  let : MeasurableSpace R := ⊤
  have hb : prEvent (U >>= Kr) = ∫⁻ _, prEvent (U >>= Kr) ∂𝒟[mu] := by
    rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  rw [hb]
  simp only [prEvent_bind_eq_lintegral' mu]
  rw [← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_congr fun r => ?_
  by_cases h : acc r = true
  · simp only [h, ↓reduceIte]
    ring
  · simp only [h, Bool.false_eq_true, ↓reduceIte, prEvent_pure_prop, add_zero]
    rw [add_comm]

/-- **The hop of a refused slot, as a bound.** `zOf r` is the full response of the mask `r`,
`acc` the test on it, `w` the vector computed from it, `chi` the target. Under the two
hypotheses of the rejection lemma, with `M` not zero and `ε ≤ 1`: the game with the real vector
in a refused slot is won at most as often as the game with a uniform vector there, plus the
difference between the real and the uniform world of `Kr` for the masks, plus `M⁻¹` times the
difference between its uniform world and its world for the target, plus `ε * M⁻¹`. The
differences are written by their two sides, so that nothing is subtracted. -/
theorem rejected_branch_bound (mu : ProbComp R) (zOf : R → Z) (acc : Z → Bool) (w : Z → V)
    (chi : ProbComp Z) (U : ProbComp V) (M ε : ℝ≥0∞) (hM0 : M ≠ 0) (hε : ε ≤ 1)
    (hratio : ∀ p : Z → Prop,
      Pr{let z ← zOf <$> mu}[acc z = true ∧ p z] ≤ M⁻¹ * Pr{let z ← chi}[p z])
    (hacc : (1 - ε) * M⁻¹ ≤ Pr{let z ← zOf <$> mu}[acc z = true])
    (Ka : R → ProbComp Prop) (Kr : V → ProbComp Prop) :
    prEvent (mu >>= fun r => if acc (zOf r) then Ka r else Kr (w (zOf r))) +
        prEvent (U >>= Kr) + M⁻¹ * prEvent (chi >>= fun z => Kr (w z)) ≤
      prEvent (mu >>= fun r => if acc (zOf r) then Ka r else U >>= Kr) +
        prEvent (mu >>= fun r => Kr (w (zOf r))) + M⁻¹ * prEvent (U >>= Kr) + ε * M⁻¹ := by
  have hid := rejected_branch_identity mu (fun r => acc (zOf r)) (fun r => w (zOf r)) U Ka Kr
  have hge := accepted_ge (zOf <$> mu) chi acc M ε hM0 hratio hacc hε fun z => Kr (w z)
  have hle := accepted_le (zOf <$> mu) chi acc M⁻¹ hratio fun _ => U >>= Kr
  rw [bind_map_left] at hge hle
  rw [OracleComp.prEvent_bind_const] at hle
  calc prEvent (mu >>= fun r => if acc (zOf r) then Ka r else Kr (w (zOf r))) +
        prEvent (U >>= Kr) + M⁻¹ * prEvent (chi >>= fun z => Kr (w z))
      ≤ prEvent (mu >>= fun r => if acc (zOf r) then Ka r else Kr (w (zOf r))) +
          prEvent (U >>= Kr) +
          (prEvent (mu >>= fun r => if acc (zOf r) then Kr (w (zOf r)) else pure False) +
            ε * M⁻¹) := add_le_add le_rfl hge
    _ = prEvent (mu >>= fun r => if acc (zOf r) then Ka r else U >>= Kr) +
          prEvent (mu >>= fun r => Kr (w (zOf r))) +
          prEvent (mu >>= fun r => if acc (zOf r) then U >>= Kr else pure False) +
          ε * M⁻¹ := by rw [← add_assoc, hid]
    _ ≤ prEvent (mu >>= fun r => if acc (zOf r) then Ka r else U >>= Kr) +
          prEvent (mu >>= fun r => Kr (w (zOf r))) + M⁻¹ * prEvent (U >>= Kr) + ε * M⁻¹ :=
        add_le_add (add_le_add le_rfl hle) le_rfl

end Group101Proof
