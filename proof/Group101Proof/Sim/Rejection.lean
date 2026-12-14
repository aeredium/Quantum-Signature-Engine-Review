import Group101Proof.Sim.Ratio

/-!
# The rejection lemma, in its discrete form

`Sim/Plan.md`, section 2 (D5) and section 5, hop G9 (the paper's Section 2.6, Lemma 2.3, and
Appendix G, Lemma G.1 and Game 10). A sampler draws a value and gives it out only when a test
accepts it. The ideal sampler draws from a target and gives the value out when a coin of a
fixed bias says so. If

* an accepted value is no more likely than the bias times its probability under the target,
  for every event, and
* the test accepts with probability at least `(1 - ε)` times the bias,

then every event of the outcome of the first sampler, refusals included, is at most
`1 + ε / (M - 1)` times as likely as under the ideal sampler, where the bias is `M⁻¹`.

Both hypotheses are sums over finitely many outcomes; nothing here is continuous. For the
sampler of the paper they come from a statement about balls in real space, which is not in the
library and is not attempted here.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

variable {α : Type}

/-- The sampler with a test: a value is drawn and is given out when the test accepts it. -/
def realRej (X : ProbComp α) (acc : α → Bool) : ProbComp (Option α) :=
  (fun z => if acc z then some z else none) <$> X

/-- The ideal sampler: a coin decides whether a value of the target is given out. -/
def idealRej (chi : ProbComp α) (coin : ProbComp Bool) : ProbComp (Option α) :=
  coin >>= fun b => if b then some <$> chi else pure none

/-- An event of the ideal sampler, by the two sides of the coin. -/
theorem prEvent_idealRej (chi : ProbComp α) (coin : ProbComp Bool) (q : Option α → Prop) :
    prEvent (q <$> idealRej chi coin) =
      Pr{let b ← coin}[b = true] * Pr{let z ← chi}[q (some z)] +
        (1 - Pr{let b ← coin}[b = true]) * prEvent (pure (q none) : ProbComp Prop) := by
  unfold idealRej
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_bool]
  have hfalse : Pr{let b ← coin}[b = false] = 1 - Pr{let b ← coin}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    refine le_antisymm (prEvent_mono _ _ _ fun b hb => ?_) (prEvent_mono _ _ _ fun b hb => ?_)
    · simp [hb]
    · simpa using hb
  rw [hfalse]
  simp only [↓reduceIte, Bool.false_eq_true, prEvent_map, map_pure]

/-- What the factor must cover: with the bias `M⁻¹` and `ε ≤ 1`, the largest chance of a
refusal the acceptance bound allows is the factor times the ideal chance of a refusal. -/
theorem one_sub_le_factor_mul {M ε : ℝ≥0∞} (hM : 1 < M) (hMtop : M ≠ ⊤) (hε : ε ≤ 1) :
    1 - (1 - ε) * M⁻¹ ≤ (1 + ε / (M - 1)) * (1 - M⁻¹) := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans hM).ne'
  have hsub0 : M - 1 ≠ 0 := (tsub_pos_of_lt hM).ne'
  have hsubtop : M - 1 ≠ ⊤ := ne_top_of_le_ne_top hMtop tsub_le_self
  have hinv_le : M⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hM.le
  have hinvtop : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hM0
  have h1 : (M - 1) * M⁻¹ = 1 - M⁻¹ := by
    rw [ENNReal.sub_mul (fun _ _ => hinvtop), ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
  have h2 : ε / (M - 1) * (1 - M⁻¹) = ε * M⁻¹ := by
    rw [← h1, div_eq_mul_inv, mul_assoc, ← mul_assoc (M - 1)⁻¹,
      ENNReal.inv_mul_cancel hsub0 hsubtop, one_mul]
  rw [add_mul, one_mul, h2, tsub_le_iff_right]
  have h3 : ε * M⁻¹ + (1 - ε) * M⁻¹ = M⁻¹ := by
    rw [← add_mul, add_tsub_cancel_of_le hε, one_mul]
  rw [add_assoc, h3, tsub_add_cancel_of_le hinv_le]

/-- **The rejection lemma.** `X` is the law of the value before the test, `acc` the test, `chi`
the target, `coin` a coin that says `true` with probability `M⁻¹`, with `1 < M` finite and
`ε ≤ 1`. If an accepted value is, for every event, at most `M⁻¹` times as likely as under the
target, and the test accepts with probability at least `(1 - ε) * M⁻¹`, then the outcome of
the sampler with the test compares with the ideal sampler with the factor `1 + ε / (M - 1)`. -/
theorem realRej_ratio (X chi : ProbComp α) (acc : α → Bool) (coin : ProbComp Bool)
    (M ε : ℝ≥0∞) (hM : 1 < M) (hMtop : M ≠ ⊤) (hε : ε ≤ 1)
    (hcoin : Pr{let b ← coin}[b = true] = M⁻¹)
    (hratio : ∀ p : α → Prop,
      Pr{let z ← X}[acc z = true ∧ p z] ≤ M⁻¹ * Pr{let z ← chi}[p z])
    (hacc : (1 - ε) * M⁻¹ ≤ Pr{let z ← X}[acc z = true]) :
    RatioLe (realRej X acc) (idealRej chi coin) (1 + ε / (M - 1)) := by
  classical
  intro q
  have hκ : (1 : ℝ≥0∞) ≤ 1 + ε / (M - 1) := le_self_add
  rw [prEvent_idealRej, hcoin, prEvent_pure_prop]
  unfold realRej
  rw [prEvent_map]
  -- The event splits into an accepted value in the event and a refusal in the event.
  have hsplit : Pr{let z ← X}[q (if acc z then some z else none)] ≤
      Pr{let z ← X}[acc z = true ∧ q (some z)] + Pr{let z ← X}[¬ acc z = true ∧ q none] := by
    refine (prEvent_mono _ _ _ fun z hz => ?_).trans (prEvent_or_le X _ _)
    by_cases ha : acc z = true
    · left
      simp only [ha, ↓reduceIte] at hz
      exact ⟨ha, hz⟩
    · right
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hz
      exact ⟨ha, hz⟩
  have hA := hratio fun z => q (some z)
  have hB : Pr{let z ← X}[¬ acc z = true ∧ q none] ≤
      (1 + ε / (M - 1)) * ((1 - M⁻¹) * if q none then 1 else 0) := by
    by_cases hn : q none
    · simp only [hn, ↓reduceIte, mul_one]
      refine (prEvent_mono _ _ _ fun z hz => hz.1).trans ?_
      rw [prEvent_not_eq_one_sub]
      exact (tsub_le_tsub_left hacc 1).trans (one_sub_le_factor_mul hM hMtop hε)
    · simp only [hn, ↓reduceIte, mul_zero]
      exact (prEvent_eq_zero_of_forall_not _ _ fun z hz => hz.2).le
  calc Pr{let z ← X}[q (if acc z then some z else none)]
      ≤ M⁻¹ * Pr{let z ← chi}[q (some z)] +
          (1 + ε / (M - 1)) * ((1 - M⁻¹) * if q none then 1 else 0) :=
        hsplit.trans (add_le_add hA hB)
    _ ≤ (1 + ε / (M - 1)) * (M⁻¹ * Pr{let z ← chi}[q (some z)]) +
          (1 + ε / (M - 1)) * ((1 - M⁻¹) * if q none then 1 else 0) :=
        add_le_add (le_mul_of_one_le_left' hκ) le_rfl
    _ = (1 + ε / (M - 1)) *
          (M⁻¹ * Pr{let z ← chi}[q (some z)] + (1 - M⁻¹) * if q none then 1 else 0) := by
        rw [mul_add]

/-- A sampler that does reject: a value of `chi` beside a coin, accepted when the coin says
`true`. Its target is the value of `chi` beside `true`. -/
def coinRej (chi : ProbComp α) (coin : ProbComp Bool) : ProbComp (α × Bool) :=
  coin >>= fun b => (fun z => (z, b)) <$> chi

/-- An accepted value of `coinRej` in an event: the chance of the coin times the chance of the
event under the target. -/
theorem prEvent_coinRej (chi : ProbComp α) (coin : ProbComp Bool) (p : α × Bool → Prop) :
    Pr{let x ← coinRej chi coin}[x.2 = true ∧ p x] =
      Pr{let b ← coin}[b = true] * Pr{let x ← (fun z => (z, true)) <$> chi}[p x] := by
  unfold coinRej
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_bool]
  simp only [prEvent_map, Bool.false_eq_true, false_and, prEvent_false, mul_zero, add_zero,
    true_and]

/-- **The hypotheses of the rejection lemma can be met by a sampler that rejects.** For every
target and every coin that says `true` with probability `M⁻¹`, the sampler `coinRej` satisfies
both hypotheses with `ε = 0`: an accepted value is exactly `M⁻¹` times as likely as under the
target, and the test accepts with probability `M⁻¹`. -/
theorem rejection_hypotheses_coinRej (chi : ProbComp α) (coin : ProbComp Bool) (M : ℝ≥0∞)
    (hcoin : Pr{let b ← coin}[b = true] = M⁻¹) :
    (∀ p : α × Bool → Prop, Pr{let x ← coinRej chi coin}[Prod.snd x = true ∧ p x] ≤
        M⁻¹ * Pr{let x ← (fun z => (z, true)) <$> chi}[p x]) ∧
      (1 - 0) * M⁻¹ ≤ Pr{let x ← coinRej chi coin}[Prod.snd x = true] := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [prEvent_coinRej, hcoin]
  · have h := prEvent_coinRej chi coin fun _ => True
    rw [hcoin] at h
    have h1 : Pr{let x ← (fun z => (z, true)) <$> chi}[True] = 1 := prEvent_true_eq_one _
    rw [h1, mul_one] at h
    rw [tsub_zero, one_mul, ← h]
    exact prEvent_mono _ _ _ fun x hx => hx.1

/-- A fair coin says `true` with probability one half, so the hypothesis on the coin is met for
`M = 2`. -/
theorem fairCoin_true : Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[b = true] = (2 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool]
  norm_num

/-- **The rejection lemma applies to something.** For every target, the sampler that keeps a
value when a fair coin says so compares with the ideal sampler of bias one half with the
factor `1 + 0 / (2 - 1)`. -/
theorem coinRej_ratio (chi : ProbComp α) :
    RatioLe (realRej (coinRej chi ($ᵗ Bool : ProbComp Bool)) Prod.snd)
      (idealRej ((fun z => (z, true)) <$> chi) ($ᵗ Bool : ProbComp Bool)) (1 + 0 / (2 - 1)) :=
  have h := rejection_hypotheses_coinRej chi ($ᵗ Bool : ProbComp Bool) 2 fairCoin_true
  realRej_ratio _ _ _ _ 2 0 (by norm_num) (by norm_num) zero_le_one fairCoin_true h.1 h.2

end Group101Proof
