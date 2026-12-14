import Group101Proof.Proof.StartsFrame

/-!
# An event after a bind, compared through two projections

`Proof/Plan.md`, sections 11.5 (goal 1) and 12. The last game and the ideal game of the
reduction are compared stage by stage. A stage of each side is a computation whose results are
mapped onto a common smaller type; what follows the stage on each side compares whenever the
two results have the same image. `prEvent_bind_le_of_proj` carries the comparison through the
stage: if the two stages have the same image, as programs, and the continuations compare on
every pair of results with the same image (and with the invariants that hold on the results of
each side), then the event after the first is at most the event after the second.

The proof compares both sides with the expectation, under the common image, of the best bound
the right side allows at each image (`projBound`). The probability of an event after a bind is
the library's integral formula (`prEvent_bind_eq_lintegral_of_discrete`).
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

/-- The best bound the right side allows at an image `k`: the least probability of the
continuation over the results with that image on which the invariant holds. -/
noncomputable def projBound {α₂ κ : Type} (p₂ : α₂ → κ) (I₂ : α₂ → Prop)
    (f₂ : α₂ → ProbComp Prop) (k : κ) : ℝ≥0∞ :=
  ⨅ b : {b : α₂ // I₂ b ∧ p₂ b = k}, prEvent (f₂ b.1)

/-- The probability of an event after a bind, as an integral over the results of the first
part. -/
theorem prEvent_bind_eq_lintegral {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) :
    letI : MeasurableSpace α := ⊤
    prEvent (mx >>= f) = ∫⁻ a, prEvent (f a) ∂𝒟[mx] := by
  letI : MeasurableSpace α := ⊤
  have key := prEvent_bind_eq_lintegral_of_discrete mx f (fun x => x)
  simpa only [id_map'] using key

/-- **An event after a bind, compared through two projections.** `mx₁` and `mx₂` have the same
image under `p₁` and `p₂`. `I₁` holds on every result of `mx₁` and `I₂` on every result of
`mx₂`. If the continuations compare on every pair of results with the same image on which the
invariants hold, the event after `mx₁` is at most the event after `mx₂`. -/
theorem prEvent_bind_le_of_proj {α₁ α₂ κ : Type} (mx₁ : ProbComp α₁) (mx₂ : ProbComp α₂)
    (p₁ : α₁ → κ) (p₂ : α₂ → κ) (hp : p₁ <$> mx₁ = p₂ <$> mx₂)
    (I₁ : α₁ → Prop) (I₂ : α₂ → Prop) (h₁ : ∀ a ∈ support mx₁, I₁ a)
    (h₂ : ∀ b ∈ support mx₂, I₂ b) (f₁ : α₁ → ProbComp Prop) (f₂ : α₂ → ProbComp Prop)
    (hf : ∀ a b, I₁ a → I₂ b → p₁ a = p₂ b → prEvent (f₁ a) ≤ prEvent (f₂ b)) :
    prEvent (mx₁ >>= f₁) ≤ prEvent (mx₂ >>= f₂) := by
  letI : MeasurableSpace α₁ := ⊤
  letI : MeasurableSpace α₂ := ⊤
  rw [prEvent_bind_eq_lintegral mx₁ f₁, prEvent_bind_eq_lintegral mx₂ f₂]
  have hleft : ∫⁻ a, prEvent (f₁ a) ∂𝒟[mx₁] ≤
      ∫⁻ a, projBound p₂ I₂ f₂ (p₁ a) ∂𝒟[mx₁] := by
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx₁ _ MeasurableSet.of_discrete
      fun a ha => ?_)
    exact le_iInf fun b => hf a b.1 (h₁ a ha) b.2.1 b.2.2.symm
  have hright : ∫⁻ b, projBound p₂ I₂ f₂ (p₂ b) ∂𝒟[mx₂] ≤ ∫⁻ b, prEvent (f₂ b) ∂𝒟[mx₂] := by
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx₂ _ MeasurableSet.of_discrete
      fun b hb => ?_)
    exact iInf_le (fun b' : {b' : α₂ // I₂ b' ∧ p₂ b' = p₂ b} => prEvent (f₂ b'.1))
      ⟨b, h₂ b hb, rfl⟩
  have hmid : ∫⁻ a, projBound p₂ I₂ f₂ (p₁ a) ∂𝒟[mx₁] =
      ∫⁻ b, projBound p₂ I₂ f₂ (p₂ b) ∂𝒟[mx₂] := by
    rw [← lintegral_id_evalDist_map mx₁ (fun a => projBound p₂ I₂ f₂ (p₁ a)),
      ← lintegral_id_evalDist_map mx₂ (fun b => projBound p₂ I₂ f₂ (p₂ b))]
    have e : (fun a => projBound p₂ I₂ f₂ (p₁ a)) <$> mx₁ =
        (fun b => projBound p₂ I₂ f₂ (p₂ b)) <$> mx₂ := by
      have := congrArg (fun mm => projBound p₂ I₂ f₂ <$> mm) hp
      simpa only [Functor.map_map] using this
    rw [e]
  exact hleft.trans (hmid ▸ hright)

end Group101Proof
