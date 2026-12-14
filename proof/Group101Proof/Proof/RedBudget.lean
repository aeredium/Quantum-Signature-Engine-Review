import Group101Proof.Proof.RedCost

/-!
# One answer of the reduction against a potential

`Proof/Plan.md`, section 10, step 2. The potential of the reduction's state is what its open
ceremonies and its open signing attempts may still cost in queries to the hash functions of
the scheme (`RedInv`). One answer of the reduction costs no more than the potential it
releases, one more for a query of the adversary to a hash function of the scheme,
`cerSchemeCost` more for a start query and `attemptCost` more for a query that starts an
attempt (`redImpl_step_cost`).

The statement has two weights, so that the same proof counts two kinds of queries: with
`w = 1, v = 0` the queries to the hash functions of the scheme, and with `w = 0, v = 1` the
attempts started with the signing oracle of the ideal game.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-! ## A potential over any set of places -/

section Pot

variable {κ : Type}

/-- The sum of a weight over all places. -/
noncomputable def potOf (w : κ → ℕ) : ℝ≥0∞ := ∑' k, (w k : ℝ≥0∞)

/-- The weight of one place is at most the sum. -/
theorem potOf_ge (w : κ → ℕ) (k : κ) : (w k : ℝ≥0∞) ≤ potOf w :=
  le_tsum (fun k => (w k : ℝ≥0∞)) k

/-- Changing the weight at one place moves the sum by the difference. -/
theorem potOf_update (w w' : κ → ℕ) (k₀ : κ) (hsame : ∀ k, k ≠ k₀ → w' k = w k) :
    potOf w' + w k₀ = potOf w + w' k₀ := by
  classical
  unfold potOf
  rw [tsum_eq_add_tsum_ite k₀, tsum_eq_add_tsum_ite (f := fun k => (w k : ℝ≥0∞)) k₀]
  have key : ∀ a b t₁ t₂ : ℝ≥0∞, t₁ = t₂ → (a + t₁) + b = (b + t₂) + a := by
    intro a b t₁ t₂ ht
    rw [ht]
    ring
  refine key _ _ _ _ (tsum_congr fun m => ?_)
  split_ifs with hm
  · rfl
  · rw [hsame m hm]

/-- If the sum is at most `φ` and one place moves to a weight of at most `r`, the new sum is
at most `φ + r` less the old weight. -/
theorem potOf_update_le (w w' : κ → ℕ) (k₀ : κ) (hsame : ∀ k, k ≠ k₀ → w' k = w k) {φ r : ℕ}
    (hφ : potOf w ≤ φ) (hr : w' k₀ ≤ r) : potOf w' ≤ ((φ + r - w k₀ : ℕ) : ℝ≥0∞) := by
  have h := potOf_update w w' k₀ hsame
  have h2 : potOf w' + w k₀ ≤ ((φ + r : ℕ) : ℝ≥0∞) := by
    rw [h, Nat.cast_add]
    exact add_le_add hφ (by exact_mod_cast hr)
  have hle : w k₀ ≤ φ + r := by
    have h3 : (w k₀ : ℝ≥0∞) ≤ ((φ + r : ℕ) : ℝ≥0∞) := le_trans le_add_self h2
    exact_mod_cast h3
  have e : ((φ + r : ℕ) : ℝ≥0∞) = ((φ + r - w k₀ : ℕ) : ℝ≥0∞) + w k₀ := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [e] at h2
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top _)).mp h2

end Pot

variable (S : Scheme)

/-! ## What the open signing attempts may still cost -/

/-- What the signing sessions under all keys may still cost. -/
noncomputable def signPot (c : HashCost) (sign : ℕ → SignState S) : ℝ≥0∞ :=
  potOf fun x : ℕ × B32 => sessRem S c ((sign x.1).sessions x.2)

/-- **A signing query of the honest party against the potential of the sessions.** -/
theorem signStep_scheme_cost {c : HashCost} (hc : HashCostBound S c) (h : Party) (n : ℕ)
    (q : SignQuery S) (hon : HonestState S) (φ : ℕ) (hφ : signPot S c hon.sign ≤ φ) :
    ∃ cq φ' : ℕ,
      IsQueryBoundP (signStep S h n q hon) (fun t => isWorldSchemeHash S t = true) cq ∧
      (∀ out ∈ support (signStep S h n q hon),
        out.2.cer = hon.cer ∧ signPot S c out.2.sign ≤ φ') ∧
      cq + φ' ≤ φ + (if q.startsAttempt = true then attemptCost S c else 0) := by
  unfold signStep
  split
  · rename_i cctx key hst
    obtain ⟨cq, r, hb, hsup, hle⟩ := signImpl_cost S hc h key q (hon.sign n)
    have hrem : sessRem S c ((hon.sign n).sessions (SignQuery.sid S q)) ≤ φ := by
      have h1 := (potOf_ge (fun x : ℕ × B32 => sessRem S c ((hon.sign x.1).sessions x.2))
        (n, SignQuery.sid S q)).trans hφ
      exact_mod_cast h1
    refine ⟨cq, φ + r - sessRem S c ((hon.sign n).sessions (SignQuery.sid S q)), ?_, ?_,
      by omega⟩
    · exact isQueryBoundP_bind_le (liftS_scheme_bound S _ hb)
        (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
    · intro out hout
      obtain ⟨x, hx, rfl⟩ := mem_support_bind_pure' _ _ _ hout
      have hx' : x ∈ support ((signImpl S h key q).run (hon.sign n)) := by
        have e : liftS S ((signImpl S h key q).run (hon.sign n)) =
            liftComp ((signImpl S h key q).run (hon.sign n)) (World S) := rfl
        rw [e, support_liftComp] at hx
        exact hx
      obtain ⟨o', hsess, hr⟩ := hsup x hx'
      refine ⟨rfl, ?_⟩
      refine potOf_update_le
        (fun x : ℕ × B32 => sessRem S c ((hon.sign x.1).sessions x.2)) _
        (n, SignQuery.sid S q) (fun k hk => ?_) hφ ?_
      · obtain ⟨n', sid'⟩ := k
        change sessRem S c ((Function.update hon.sign n x.2 n').sessions sid') = _
        by_cases hn : n' = n
        · subst hn
          have hsid : sid' ≠ SignQuery.sid S q := fun e => hk (by rw [e])
          rw [Function.update_self, hsess, Function.update_of_ne hsid]
        · rw [Function.update_of_ne hn]
      · change sessRem S c ((Function.update hon.sign n x.2 n).sessions (SignQuery.sid S q)) ≤ r
        rw [Function.update_self, hsess, Function.update_self]
        exact hr
  · refine ⟨0, φ, isQueryBoundP_pure _ _ _, fun out hout => ?_, by omega⟩
    rw [eq_of_mem_support_pure _ _ hout]
    exact ⟨rfl, hφ⟩

/-! ## The potential of the reduction's state -/

/-- What the guessed ceremony may still cost, from where it stands. -/
def phaseRem (c : HashCost) : Phase S → ℕ
  | .sent1 .. => c.sign + 3 * c.verify
  | .sent2 .. => c.sign + 3 * c.verify
  | .sent3 .. => c.sign + 3 * c.verify
  | .sent4 .. => 3 * c.verify
  | _ => 0

theorem phaseRem_le (c : HashCost) (ph : Phase S) : phaseRem S c ph ≤ cerSchemeCost c := by
  cases ph <;> simp [phaseRem, cerSchemeCost]

theorem phaseRem_afterRefusal (c : HashCost) (ph : Phase S) :
    phaseRem S c ph.afterRefusal ≤ phaseRem S c ph := by
  cases ph <;> simp [phaseRem, Phase.afterRefusal]

/-- **The potential of the reduction's state is at most `φ`**: what the ceremonies it plays
as the honest party, the guessed ceremony and the signing sessions may still cost. -/
def RedInv (c : HashCost) (s : RedState S) (φ : ℕ) : Prop :=
  ∃ a b : ℕ, cerPot S (cerSchemeRem S c) s.hon.cer ≤ a ∧ signPot S c s.hon.sign ≤ b ∧
    a + phaseRem S c s.ph + b ≤ φ

theorem RedInv.mono {c : HashCost} {s : RedState S} {φ φ' : ℕ} (h : RedInv S c s φ)
    (hle : φ ≤ φ') : RedInv S c s φ' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨a, b, ha, hb, hab.trans hle⟩

/-- Nothing started: the potential is 0. -/
theorem redInv_init (c : HashCost) :
    RedInv S c ⟨HonestState.init S, 0, none, .early⟩ 0 := by
  refine ⟨0, 0, ?_, ?_, by simp [phaseRem]⟩
  · simp [cerPot, HonestState.init, cerSchemeRem]
  · simp [signPot, potOf, HonestState.init, SignState.init, sessRem]

/-! ## One answer of the reduction -/

section Handler

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {p' : ι' → Prop} [DecidablePred p']
  {lf : (α : Type) → SchemeComp S α → OracleComp spec' α}
  (fwd : (q : SignQuery S) → OracleComp spec' (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- A branch that ends by changing the count of the start queries keeps what was shown of
it. -/
theorem stepOK_starts {β : Type} (c : HashCost) (φ' : ℕ)
    (B : StateT (RedTable S) (OracleComp spec') (β × RedState S)) (cq : ℕ) (k : ℕ)
    (hB : StepOK S p' (fun x : β × RedState S => RedInv S c x.2 φ') B cq) :
    StepOK S p' (fun x : β × RedState S => RedInv S c x.2 φ')
      (B >>= fun x => pure (x.1, { x.2 with starts := k })) cq := by
  intro T
  rw [StateT.run_bind]
  refine ⟨isQueryBoundP_bind_le (hB T).1 (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0)
    (by omega), fun z hz => ?_⟩
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  change z ∈ support (pure ((y.1.1, { y.1.2 with starts := k }), y.2) :
    OracleComp spec' ((β × RedState S) × RedTable S)) at hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact (hB T).2 y hy

/-- A query that does not fit where the guessed ceremony stands costs nothing. -/
theorem refuseCer_stepOK (c : HashCost) (q : CerQuery S) (s : RedState S) (φ : ℕ)
    (hI : RedInv S c s φ) :
    StepOK S p' (fun x : CerQuery.Out S q × RedState S => RedInv S c x.2 φ)
      (refuseCer S (m := OracleComp spec') q s) 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := hI
  have h1 := phaseRem_afterRefusal S c s.ph
  exact stepOK_pure S _ _ ⟨a, b, ha, hb,
    (show a + phaseRem S c s.ph.afterRefusal + b ≤ φ by omega)⟩ 0

/-- **A ceremony query that the reduction answers as the honest party** costs no more than
the ceremony releases, and `cerSchemeCost` more when it is a start query. -/
theorem honCer_stepOK {w : ℕ} (hlf : LfOK S p' lf w) {c : HashCost} (hc : HashCostBound S c)
    (q : CerQuery S) (s : RedState S) (φ : ℕ) (hI : RedInv S c s φ) :
    ∃ cq φ' : ℕ,
      StepOK S p' (fun x : CerQuery.Out S q × RedState S => RedInv S c x.2 φ')
        (honCer S lf h lpk lsk q s) (w * cq) ∧
      cq + φ' ≤ φ + (if cerIsStart S q = true then cerSchemeCost c else 0) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hI
  obtain ⟨cq, r, hbd, hsup, hle⟩ := cerStep_scheme_cost S hc h lpk lsk q (s.hon.cer q.handle)
  have hrem : cerSchemeRem S c (s.hon.cer q.handle) ≤ a := by
    have h1 := (cerPot_le S (cerSchemeRem S c) s.hon.cer q.handle).trans ha
    exact_mod_cast h1
  refine ⟨cq, (a + r - cerSchemeRem S c (s.hon.cer q.handle)) + phaseRem S c s.ph + b, ?_,
    by omega⟩
  unfold honCer
  refine stepOK_bind_inW S hlf _ _ _ cq 0 _ hbd (fun ac hac => ?_) (by omega)
  exact stepOK_pure S _ _ ⟨_, b,
    cerPot_update_le S (cerSchemeRem S c) s.hon.cer q.handle ac.2 ha (hsup ac hac), hb,
    le_rfl⟩ 0

variable (lf)

/-- **A ceremony query, as the reduction answers it, against the potential.** -/
theorem redCer_stepOK {w : ℕ} (hlf : LfOK S p' lf w) {c : HashCost} (hc : HashCostBound S c)
    (q : CerQuery S) (s : RedState S) (φ : ℕ) (hI : RedInv S c s φ) :
    ∃ cq φ' : ℕ,
      StepOK S p' (fun x : CerQuery.Out S q × RedState S => RedInv S c x.2 φ')
        (redCer S lf h lpk lsk i rho th q s) (w * cq) ∧
      cq + φ' ≤ φ + (if cerIsStart S q = true then cerSchemeCost c else 0) := by
  -- the three ways an answer is given without the guessed ceremony moving on
  have refuse : ∀ q : CerQuery S, ∃ cq φ' : ℕ,
      StepOK S p' (fun x : CerQuery.Out S q × RedState S => RedInv S c x.2 φ')
        (refuseCer S (m := OracleComp spec') q s) (w * cq) ∧
      cq + φ' ≤ φ + (if cerIsStart S q = true then cerSchemeCost c else 0) :=
    fun q => ⟨0, φ, by rw [Nat.mul_zero]; exact refuseCer_stepOK S c q s φ hI, by omega⟩
  have hon := fun q => honCer_stepOK S h lpk lsk hlf hc q s φ hI
  have hdraw : ∀ T : RedTable S, IsQueryBoundP
      ((StateT.lift (lf _ (liftM ($ᵗ B32 : ProbComp B32))) :
        StateT (RedTable S) (OracleComp spec') B32).run T) p' 0 :=
    fun T => lift_draw_bound S hlf _ T
  obtain ⟨a, b, ha, hb, hab⟩ := hI
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, sg⟩
  · -- start
    simp only [redCer]
    split
    · exact refuse _
    · split
      · refine ⟨0, a + cerSchemeCost c + b, ?_, by simp [cerIsStart]; omega⟩
        rw [Nat.mul_zero]
        refine stepOK_bind_inW S hlf _ _ _ 0 0 _ (hashH_scheme_bound S _) (fun ctx _ => ?_)
          (by omega)
        refine stepOK_bind S _ _ _ 0 0 _ hdraw (fun c0 => ?_) (by omega)
        exact stepOK_pure S _ _ ⟨a, b, ha, hb, by simp [phaseRem, cerSchemeCost]⟩ 0
      · obtain ⟨cq, φ', hok, hle⟩ := hon (.start n cid group lpks)
        exact ⟨cq, φ', stepOK_starts S c φ' _ _ _ hok, hle⟩
  · -- round 2
    simp only [redCer]
    split
    · split
      · rename_i lpks ctx cOwn hph
        rw [hph] at hab
        refine ⟨0, φ, ?_, by omega⟩
        rw [Nat.mul_zero]
        refine stepOK_bind S _ _ _ 0 0 _ hdraw (fun r0 => ?_) (by omega)
        refine stepOK_bind S _ _ _ 0 0 _ (fun T => isQueryBoundP_pure _ _ _) (fun logR => ?_)
          (by omega)
        refine stepOK_bind S _ _ _ 0 0 _ (fun T => ?_) (fun _ => ?_) (by omega)
        · split <;> exact isQueryBoundP_pure _ _ _
        · exact stepOK_pure S _ _ ⟨a, b, ha, hb, by simpa [phaseRem] using hab⟩ 0
      · exact refuse _
    · exact hon _
  · -- round 3
    simp only [redCer]
    split
    · split
      · rename_i lpks ctx rOwn c0 hph
        rw [hph] at hab
        refine ⟨0, φ, ?_, by omega⟩
        rw [Nat.mul_zero]
        refine stepOK_bind_inW S hlf _ _ _ 0 0 _ (commitROpens_scheme_bound S _ _ _)
          (fun ok _ => ?_) (by omega)
        split
        · refine stepOK_bind_inW S hlf _ _ _ 0 0 _ (hashH_scheme_bound S _) (fun _ _ => ?_)
            (by omega)
          refine stepOK_bind S _ _ _ 0 0 _ hdraw (fun d0 => ?_) (by omega)
          exact stepOK_pure S _ _ ⟨a, b, ha, hb, by simpa [phaseRem] using hab⟩ 0
        · exact stepOK_pure S _ _ ⟨a, b, ha, hb, by
            simp only [phaseRem] at hab ⊢
            omega⟩ 0
      · exact refuse _
    · exact hon _
  · -- round 4
    simp only [redCer]
    split
    · split
      · rename_i lpks ctx c0 r0 dOwn t0 hph
        rw [hph] at hab
        refine ⟨c.sign, a + 3 * c.verify + b, ?_, by
          simp only [phaseRem] at hab
          simp [cerIsStart]
          omega⟩
        refine stepOK_bind S _ _ _ 0 (w * c.sign) _ (fun T => isQueryBoundP_pure _ _ _)
          (fun _ => ?_) (by omega)
        refine stepOK_bind_inW S hlf _ _ _ c.sign 0 _ (round4_scheme_bound S hc _ _ _ _ _)
          (fun sg0 _ => ?_) (by omega)
        exact stepOK_pure S _ _ ⟨a, b, ha, hb, by simp [phaseRem]⟩ 0
      · exact refuse _
    · exact hon _
  · -- round 5
    simp only [redCer]
    split
    · split
      · rename_i lpks tr tOwn sOwn hph
        rw [hph] at hab
        refine ⟨3 * c.verify, a + b, ?_, by
          simp only [phaseRem] at hab
          simp [cerIsStart]
          omega⟩
        refine stepOK_bind_inW S hlf _ _ _ (3 * c.verify) 0 _
          (round5_scheme_bound S hc _ _ _ _ _) (fun o _ => ?_) (by omega)
        cases o <;> exact stepOK_pure S _ _ ⟨a, b, ha, hb, by simp [phaseRem]⟩ 0
      · exact refuse _
    · exact hon _

/-- **One answer of the reduction against the potential.** From a state of potential at most
`φ`, an answer asks at most `w * cq` marked queries, and `v` more when it is a signing query
that starts an attempt, and leaves a state of potential at most `φ'`, with `cq + φ'` at most
`φ`, one more for a query to a hash function of the scheme, `cerSchemeCost` more for a start
query and `attemptCost` more for a query that starts an attempt. -/
theorem redImpl_step_cost {w v : ℕ} (hlf : LfOK S p' lf w)
    (hfwd : ∀ q, IsQueryBoundP (fwd q) p' (if q.startsAttempt = true then v else 0))
    {c : HashCost} (hc : HashCostBound S c) (t : (World S + honestSpec S).Domain)
    (s : RedState S) (φ : ℕ) (hI : RedInv S c s φ) :
    ∃ cq φ' : ℕ,
      StepOK S p'
        (fun x : (World S + honestSpec S).Range t × RedState S => RedInv S c x.2 φ')
        ((redImpl S lf fwd h lpk lsk i rho th t).run s)
        (w * cq + (if isAttemptStart S t = true then v else 0)) ∧
      cq + φ' ≤ φ + (if isSchemeHash S t = true then 1 else 0) +
        (if isCeremonyStart S t = true then cerSchemeCost c else 0) +
        (if isAttemptStart S t = true then attemptCost S c else 0) := by
  rcases t with t | q | ⟨n, q⟩
  · -- an oracle of the world
    have e : (redImpl S lf fwd h lpk lsk i rho th (Sum.inl t)).run s =
        worldSim S lf t >>= fun u => pure (u, s) := rfl
    have hsame : isSchemeHash S (Sum.inl t) = isWorldSchemeHash S t := by
      rcases t with n0 | t | q <;> rfl
    have h1 : isCeremonyStart S (Sum.inl t) = false := rfl
    have h0 : isAttemptStart S (Sum.inl t) = false := rfl
    refine ⟨if isWorldSchemeHash S t = true then 1 else 0, φ, ?_, by
      rw [hsame, h1, h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega⟩
    rw [e]
    refine stepOK_bind S _ _ _ (if isWorldSchemeHash S t = true then w else 0) 0 _
      (fun T => worldSim_bound S hlf t T) (fun u => stepOK_pure S _ _ (by exact hI) 0) ?_
    rw [h0]
    split_ifs <;> simp
  · -- a ceremony query
    obtain ⟨cq, φ', hok, hle⟩ := redCer_stepOK S lf h lpk lsk i rho th hlf hc q s φ hI
    have hstart : isCeremonyStart S (Sum.inr (Sum.inl q)) = cerIsStart S q := by
      cases q <;> rfl
    have h1 : isSchemeHash S (Sum.inr (Sum.inl q)) = false := rfl
    have h0 : isAttemptStart S (Sum.inr (Sum.inl q)) = false := rfl
    refine ⟨cq, φ', ?_, by
      rw [hstart, h1, h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega⟩
    rw [h0]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact hok
  · -- a signing query
    have e : (redImpl S lf fwd h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s =
        if (decide (s.chosen = some n) && s.ph.isDone) = true then
          (StateT.lift (fwd q) : StateT (RedTable S) (OracleComp spec') _) >>= fun a =>
            pure (a, s)
        else inW S lf (signStep S h n q s.hon) >>= fun x => pure (x.1, { s with hon := x.2 }) :=
      rfl
    have hatt : isAttemptStart S (Sum.inr (Sum.inr (n, q))) = q.startsAttempt := rfl
    have h1 : isSchemeHash S (Sum.inr (Sum.inr (n, q))) = false := rfl
    have h2 : isCeremonyStart S (Sum.inr (Sum.inr (n, q))) = false := rfl
    rw [e, hatt, h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split
    · refine ⟨0, φ, ?_, by omega⟩
      refine stepOK_bind S _ _ _ (if q.startsAttempt = true then v else 0) 0 _ (fun T => ?_)
        (fun a => stepOK_pure S _ _ (by exact hI) 0) (by omega)
      change IsQueryBoundP (fwd q >>= fun a => pure (a, T)) p' _
      exact isQueryBoundP_bind_le (hfwd q) (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0)
        (by omega)
    · obtain ⟨a, b, ha, hb, hab⟩ := hI
      obtain ⟨cq, φ', hbd, hsup, hle⟩ := signStep_scheme_cost S hc h n q s.hon b hb
      refine ⟨cq, a + phaseRem S c s.ph + φ', ?_, by omega⟩
      refine stepOK_bind_inW S hlf _ _ _ cq 0 _ hbd (fun x hx => ?_) (by omega)
      refine stepOK_pure S _ _ ⟨a, φ', ?_, (hsup x hx).2, le_rfl⟩ 0
      change cerPot S (cerSchemeRem S c) x.2.cer ≤ a
      rw [(hsup x hx).1]
      exact ha

end Handler

end Group101Proof
