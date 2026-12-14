import Group101Proof.Sim.G4Dist
import Group101Proof.Sim.G4Terms
import Group101Proof.Sim.G4aJoint
import Group101Proof.Final.HonestHop

/-!
# The uniform world of the distinguisher of the hop G4

`Sim/Plan.md`, section 5, game G4, goal (m4). In the uniform world the distinguisher
`maskDist4` plays the game G4a with marks stopped at a `round2`, and makes that `round2` with
a uniform vector as the commitment of one slot. Its test of the marks then says yes only if
the uniform vector meets an input held when the run stopped:

* `prEvent_bind_le_of_support`, `prEvent_uniform_shift`, `high_shift_guess`,
  `chal_shift_guess`, `cmt_repl_guess`: the chances of one uniform vector, from `EntropyLaw`;
* `BadV`, `badV_le`: the event of the uniform vector, and its chance, counted by two lists;
* `keepAt_heldAt`, `heldSlot_true`, `sideAsk_held`, `revW_dropP_held`, `lookup_cases`,
  `ws_sum`: what the marks of a `round2` read;
* `marksW_bad`: the test of the marks says yes only on the event;
* `endAt_uniform_le`: the chance of the test at the query the run stopped at, by the number
  of the inputs asked and of the answers kept at the stop;
* `runUntil_family`, `runUntil_family2`: a property with a number, over a run that stops;
* `stop_counts`: the counts at the stop;
* `distWorld4_uniform_le`, `maskMLWE4_false_le`: **the uniform world of the distinguisher**.

The hypotheses are those of the lemma of the simulation that the counts use: `EntropyLaw`,
`HashCostBound`, `SimBudget`, a slot, and the bounds of the adversary.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-! ## The chances of one uniform vector -/

/-- A program that says yes only where a property of its first draw holds says yes with at
most the chance of that property. -/
theorem prEvent_bind_le_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (P : α → Prop) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), b = true → P a) :
    Pr{let b ← mx >>= f}[b = true] ≤ Pr{let a ← mx}[P a] := by
  have e := prEvent_bind_le_prEvent_add_of_support mx f P (fun b => b = true) (ε := 0)
    (fun a ha hp => le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt =>
      hp (h a ha b hb hbt)))
  rwa [add_zero] at e

/-- A property of a uniform vector moved by a given vector is as likely as the property. -/
theorem prEvent_uniform_shift (o : S.Rk) (p : S.Rk → Prop) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[p (v + o)] =
      Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[p v] := by
  have h := prEvent_uniform_add o (fun u => (pure u : ProbComp S.Rk)) p
  rw [bind_pure] at h
  rw [← h]
  change prEvent ((fun v => p (v + o)) <$> ($ᵗ S.Rk : ProbComp S.Rk)) =
    prEvent (p <$> (($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => pure (u + o)))
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

variable (H : HashShape S)

/-- The high part of a uniform vector moved by a given vector is a given value with the
chance of `EntropyLaw.high_guess` at most. -/
theorem high_shift_guess (hE : EntropyLaw H) (o : S.Rk) (hi : H.High) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[H.high (v + o) = hi] ≤
      (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs :=
  le_of_eq_of_le (prEvent_uniform_shift o fun v => H.high v = hi) (hE.high_guess hi)

/-- A given input is the input of the challenge hash made of some value of the message hash
and of the high part of a uniform vector moved, with that chance at most. -/
theorem chal_shift_guess (hE : EntropyLaw H) (o : S.Rk) (t : S.ιRO) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[∃ mu, t = H.chalIn mu (H.high (v + o))] ≤
      (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  by_cases h : ∃ mu0 hi0, t = H.chalIn mu0 hi0
  · obtain ⟨mu0, hi0, rfl⟩ := h
    refine le_trans (prEvent_mono_of_support _ _ _ fun v _ hv => ?_)
      (high_shift_guess H hE o hi0)
    obtain ⟨mu, e⟩ := hv
    exact (H.chalIn_inj _ _ _ _ e).2.symm
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun v _ hv => ?_) zero_le
    obtain ⟨mu, e⟩ := hv
    exact h ⟨mu, _, e⟩

variable {H} in
/-- A family with the vector of the slot of index `j` replaced is the family updated at that
slot. -/
theorem replAt_eq_update (sj : Slot S) (v : S.Rk) (W0 : Slot S → S.Rk) :
    replAt sj.val v W0 = Function.update W0 sj v := by
  funext s
  unfold replAt
  by_cases e : s = sj
  · rw [e, Function.update_self]
    exact ite_eq_left rfl
  · rw [Function.update_of_ne e]
    exact ite_eq_right fun e' => e (Fin.ext e')

/-- The input of the commitment hash of a family with a uniform slot is a given input with
the chance of `EntropyLaw.rk_guess` at most. -/
theorem cmt_repl_guess (hE : EntropyLaw H) (tr : B64) (i : Party) (sj : Slot S)
    (W0 : Slot S → S.Rk) (t : S.ιRO) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[H.cmtIn tr i (replAt sj.val v W0) = t] ≤
      ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ := by
  have h := cmtIn_uniform_slot_guess H hE tr i sj (pure W0) t
  unfold uniformSlot at h
  simp only [pure_bind] at h
  refine le_of_eq_of_le ?_ h
  change prEvent ((fun v => H.cmtIn tr i (replAt sj.val v W0) = t) <$>
      ($ᵗ S.Rk : ProbComp S.Rk)) =
    prEvent ((fun x => H.cmtIn tr i x = t) <$>
      (($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => pure (Function.update W0 sj u)))
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  simp only [replAt_eq_update]
  rfl

/-! ## The event of the uniform vector -/

/-- **The event of the uniform vector `v`**: the input of the commitment hash of the family
with `v` is on the list `lp`; or an input of the list `L` is the input of the challenge hash
made of the high part of `v` moved by `o`; or that high part is the high part `hs s` of a
slot. -/
def BadV (lp L : List S.ιRO) (tr : B64) (h : Party) (j : ℕ) (W0 : Slot S → S.Rk) (o : S.Rk)
    (hs : Slot S → H.High) (v : S.Rk) : Prop :=
  H.cmtIn tr h (replAt j v W0) ∈ lp ∨
    (∃ t ∈ L, ∃ mu, t = H.chalIn mu (H.high (v + o))) ∨
    ∃ s ∈ List.finRange S.slots, hs s = H.high (v + o)

/-- **The chance of the event of the uniform vector.** -/
theorem badV_le (hE : EntropyLaw H) (lp L : List S.ιRO) (tr : B64) (h : Party) (sj : Slot S)
    (W0 : Slot S → S.Rk) (o : S.Rk) (hs : Slot S → H.High) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[BadV H lp L tr h sj.val W0 o hs v] ≤
      ((lp.length + L.length + S.slots : ℕ) : ℝ≥0∞) *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  have h1 := prEvent_mem_list_le ($ᵗ S.Rk : ProbComp S.Rk)
    (fun v => H.cmtIn tr h (replAt sj.val v W0)) _
    (fun t => cmt_repl_guess H hE tr h sj W0 t) lp
  have h2 := prEvent_exists_mem_le ($ᵗ S.Rk : ProbComp S.Rk)
    (fun v t => ∃ mu, t = H.chalIn mu (H.high (v + o))) _
    (fun t => chal_shift_guess H hE o t) L
  have h3 := prEvent_exists_mem_le ($ᵗ S.Rk : ProbComp S.Rk)
    (fun v (s : Slot S) => hs s = H.high (v + o)) _
    (fun s => le_trans (prEvent_mono_of_support _ _ _ fun v _ hv => hv.symm)
      (high_shift_guess H hE o (hs s))) (List.finRange S.slots)
  rw [List.length_finRange] at h3
  unfold BadV
  refine le_trans (prEvent_or_le _ (fun v => H.cmtIn tr h (replAt sj.val v W0) ∈ lp)
    (fun v => (∃ t ∈ L, ∃ mu, t = H.chalIn mu (H.high (v + o))) ∨
      ∃ s ∈ List.finRange S.slots, hs s = H.high (v + o))) ?_
  refine le_trans (add_le_add h1 (le_trans (prEvent_or_le _
    (fun v => ∃ t ∈ L, ∃ mu, t = H.chalIn mu (H.high (v + o)))
    (fun v => ∃ s ∈ List.finRange S.slots, hs s = H.high (v + o))) (add_le_add h2 h3))) ?_
  refine le_trans (add_le_add (mul_le_mul' le_rfl inv_pow_le_high) le_rfl) (le_of_eq ?_)
  push_cast
  ring

/-! ## What the marks of a `round2` read -/

variable {H}

/-- An input held after an answer is kept was held, or is the input of that answer. -/
theorem keepAt_heldAt (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) (t' : S.ιRO)
    (h : (y.keepAt t u).heldAt t' = true) : y.heldAt t' = true ∨ t' = t := by
  by_cases e : t' = t
  · exact Or.inr e
  · left
    unfold G3St.keepAt at h
    by_cases hh : y.heldAt t = true
    · rwa [ite_eq_left hh] at h
    · rwa [ite_eq_right hh, G3St.heldAt_putP_ne y e u] at h

variable (H)

/-- **A mark of a slot is set only where the input of its seed was held before the seeds,
or is the input of the seed of another slot.** -/
theorem heldSlot_true (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed) :
    ∀ (l : List (Slot S)) (y : G3St H) (s : Slot S), heldSlot H mu ws seed l y s = true →
      y.heldAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s))) = true ∨
      ∃ s' ∈ l, s' ≠ s ∧ H.chalIn mu (H.high (ws 0 s' + ws 1 s' + ws 2 s')) =
        H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s))
  | [], _, _, h => absurd h Bool.false_ne_true
  | s0 :: l, y, s, h => by
    change (if s = s0 then y.heldAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
      else heldSlot H mu ws seed l
        (y.keepAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
          (H.seedAns mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) (seed s0))) s) = true at h
    by_cases e : s = s0
    · rw [ite_eq_left e] at h
      rw [e]
      exact Or.inl h
    · rw [ite_eq_right e] at h
      rcases heldSlot_true mu ws seed l _ s h with h1 | ⟨s', hs', hne, he⟩
      · rcases keepAt_heldAt _ _ _ _ h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨s0, List.mem_cons_self, fun e' => e e'.symm, h2.symm⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', hne, he⟩

/-- An input held after an answer is asked beside the table was held, or is the input
asked. -/
theorem sideAsk_held (t : S.ιRO) (y : G3St H) (a : S.roSpec.Range t × G3St H)
    (ha : a ∈ support (sideAsk H t y)) (t' : S.ιRO) (h : a.2.heldAt t' = true) :
    y.heldAt t' = true ∨ t' = t := by
  rcases h1 : y.g.st.tab t with _ | u
  · rcases h2 : y.g.pend t with _ | u
    · rw [sideAsk_fresh H t y h1 h2] at ha
      obtain ⟨u, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [mem_pure_eq ha] at h
      by_cases e : t' = t
      · exact Or.inr e
      · rw [G3St.heldAt_putP_ne y e u] at h
        exact Or.inl h
    · rw [sideAsk_pend H t y u h1 h2] at ha
      rw [mem_pure_eq ha] at h
      exact Or.inl h
  · rw [sideAsk_tab H t y u h1] at ha
    rw [mem_pure_eq ha] at h
    exact Or.inl h

/-- An input held after a `round2` answered with the commitments `W`, other than the input
of `W`, was held before. -/
theorem revW_dropP_held (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (W : Slot S → S.Rk) (r : H.Rest)
    (t' : S.ιRO) (hne : t' ≠ H.cmtIn k.tr k.h W)
    (h : ((revW H y k sid cmt msg ctx n c W r).dropP (H.cmtIn k.tr k.h W)).heldAt t' = true) :
    y.heldAt t' = true := by
  rw [G3St.heldAt_dropP_ne _ hne] at h
  change (((y.g.st.tab.cacheQuery (H.cmtIn k.tr k.h W) (H.cmtAns k.tr k.h W c r)) t').isSome ||
    (y.g.pend t').isSome) = true at h
  rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
  exact h

/-- The vectors looked up at a `round2` are found or not whatever the honest party's own
commitments, and where they are found those of the two other parties do not depend on
them. -/
theorem lookup_cases (st : SimState H) (k : SimKey S) (cmts : Party → B32) :
    (∀ W, lookup H st k cmts W = none) ∨ ∃ w1 w2 : Slot S → S.Rk, ∀ W,
      lookup H st k cmts W =
        some (Function.update (Function.update (fun _ => W) (k.h + 1) w1) (k.h + 2) w2) := by
  unfold lookup
  rcases findVec H st k.tr (k.h + 1) (cmts (k.h + 1)) with _ | w1
  · exact Or.inl fun _ => rfl
  · rcases findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) with _ | w2
    · exact Or.inl fun _ => rfl
    · exact Or.inr ⟨w1, w2, fun _ => rfl⟩

variable {H}

/-- The sum over the three parties, from any party on. -/
theorem party_sum (g : Party → S.Rk) (h : Party) :
    g 0 + g 1 + g 2 = g h + (g (h + 1) + g (h + 2)) := by
  fin_cases h
  · exact add_assoc _ _ _
  · change g 0 + g 1 + g 2 = g 1 + (g 2 + g 0)
    abel
  · change g 0 + g 1 + g 2 = g 2 + (g 0 + g 1)
    abel

/-- The sum of the three vectors of a slot as looked up. -/
theorem ws_sum (h : Party) (W w1 w2 : Slot S → S.Rk) (s : Slot S) :
    (Function.update (Function.update (fun _ => W) (h + 1) w1) (h + 2) w2) 0 s +
      (Function.update (Function.update (fun _ => W) (h + 1) w1) (h + 2) w2) 1 s +
      (Function.update (Function.update (fun _ => W) (h + 1) w1) (h + 2) w2) 2 s =
      W s + (w1 s + w2 s) := by
  rw [party_sum (fun p => (Function.update (Function.update (fun _ : Party => W) (h + 1) w1)
    (h + 2) w2) p s) h]
  rw [Function.update_of_ne (party_ne2 h).symm, Function.update_of_ne (party_ne1 h).symm,
    Function.update_of_ne (party_ne12 h), Function.update_self, Function.update_self]

/-- The test of the marks says yes only where the mark of the slot of index `j` or the mark
of the attempt is set. -/
theorem markTest_true (j : ℕ) (bs : Slot S → Bool) (bc : Bool) (h : markTest j bs bc = true) :
    (∃ s : Slot S, s.val = j ∧ bs s = true) ∨ bc = true := by
  unfold markTest at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr h

variable (H)

/-- **The test of the marks says yes only on the event of the uniform vector.** For a state
with a listed table and a list `lp` of the inputs at which it keeps an answer, a `round2`
answered with a family of commitments whose slot of index `j` holds the vector `v`: the mark
of that slot or the mark of the attempt is set only if `v` is in the event `BadV`, for a
vector and high parts that do not depend on `v`. -/
theorem marksW_bad (j : ℕ) (hj : j < S.slots) (y : G3St H) (k : SimKey S) (sid : B32)
    (cmt : Party → B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (seed : Slot S → H.Seed)
    (W0 : Slot S → S.Rk) (r : H.Rest) (hk : y.g.st.key = some k) (hL : Listed H y.g.st)
    (lp : List S.ιRO) (hlp : ∀ t, (y.g.pend t).isSome = true → t ∈ lp) :
    ∃ (o : S.Rk) (hs : Slot S → H.High), ∀ v b,
      b ∈ support (marksW H (markTest j) y k sid cmt msg ctx n c seed (replAt j v W0) r) →
      b = true →
      BadV H lp (y.g.st.asked ++ lp ++ [H.muIn k.tr msg ctx]) k.tr k.h j W0 o hs v := by
  rcases lookup_cases H y.g.st k (Function.update cmt k.h c) with hnone | ⟨w1, w2, hsome⟩
  · refine ⟨0, fun _ => H.high 0, fun v b hb hbt => ?_⟩
    unfold marksW at hb
    rw [sideStepM_else H seed sid _ _ (by
      rintro ⟨_, _, _, _, _, _, _, _, _, ws, -, -, -, hf⟩
      have hf' : Function.update y.found sid
          (lookup H y.g.st k (Function.update cmt k.h c) (replAt j v W0)) sid = some ws := hf
      rw [Function.update_self, hnone] at hf'
      cases hf'), map_pure] at hb
    rw [mem_pure_eq hb] at hbt
    rcases markTest_true _ _ _ hbt with ⟨s, -, hf⟩ | hc
    · exact absurd hf Bool.false_ne_true
    · exact Or.inl (hlp _ hc)
  · refine ⟨w1 ⟨j, hj⟩ + w2 ⟨j, hj⟩, fun s => H.high (W0 s + (w1 s + w2 s)),
      fun v b hb hbt => ?_⟩
    have hWj : replAt j v W0 ⟨j, hj⟩ = v := ite_eq_left rfl
    have hWn : ∀ s : Slot S, s ≠ ⟨j, hj⟩ → replAt j v W0 s = W0 s := fun s hs =>
      ite_eq_right fun e => hs (Fin.ext e)
    unfold marksW at hb
    rw [sideStepM_found H seed sid (replAt j v W0)
      ((revW H y k sid cmt msg ctx n c (replAt j v W0) r).dropP
        (H.cmtIn k.tr k.h (replAt j v W0))) k msg ctx n (Function.update cmt k.h c)
      none (replAt j v W0) (fun _ => none) _ hk (Function.update_self _ _ _)
      ((Function.update_self _ _ _).trans (hsome _)), support_map] at hb
    obtain ⟨mm, hmm, rfl⟩ := hb
    obtain ⟨a, ha, hmm⟩ := (mem_support_bind_iff _ _ _).mp hmm
    rw [mem_pure_eq hmm] at hbt
    rcases markTest_true _ _ _ hbt with ⟨s, hsj, hheld⟩ | hc
    · have es : s = ⟨j, hj⟩ := Fin.ext hsj
      rw [es] at hheld
      rcases heldSlot_true H _ _ seed _ a.2 _ hheld with h1 | ⟨s', -, hne, he⟩
      · right
        left
        rw [ws_sum, hWj] at h1
        refine ⟨_, ?_, H.muRead k.tr msg ctx a.1, rfl⟩
        rcases sideAsk_held H _ _ a ha _ h1 with h2 | h2
        · have h3 := revW_dropP_held H y k sid cmt msg ctx n c _ r _
            (fun e => H.cmt_ne_chal _ _ _ _ _ e.symm) h2
          unfold G3St.heldAt at h3
          rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
          · exact List.mem_append_left _ (List.mem_append_left _ (hL _ h4))
          · exact List.mem_append_left _ (List.mem_append_right _ (hlp _ h4))
        · rw [h2]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · right
        right
        have e1 := (H.chalIn_inj _ _ _ _ he).2
        rw [ws_sum, ws_sum, hWj, hWn s' hne] at e1
        exact ⟨s', List.mem_finRange s', e1⟩
    · exact Or.inl (hlp _ hc)

/-- **The chance of the test of the marks at the query the run stopped at, with a uniform
vector as the commitment of the slot of index `j`**: at most the number of the inputs asked,
twice the number of the inputs at which an answer is kept, one and the number of slots, times
the chance of `EntropyLaw.high_guess`. -/
theorem endAt_uniform_le (hE : EntropyLaw H) (j : ℕ) (hj : j < S.slots) (x : G3St H)
    (q : (IdealSpec S).Domain) (hL : Listed H x.g.st) (lp : List S.ιRO)
    (hlp : ∀ t, (x.g.pend t).isSome = true → t ∈ lp) :
    Pr{let b ← endAt H (markTest j)
        (fun _ W => ($ᵗ S.Rk : ProbComp S.Rk) >>= fun v => pure (replAt j v W)) x q}[b = true] ≤
      ((x.g.st.asked.length + 2 * lp.length + 1 + S.slots : ℕ) : ℝ≥0∞) *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  by_cases hq : ∃ sid cmt k msg ctx n c, q = Sum.inr (.round2 sid cmt) ∧ x.g.st.key = some k ∧
      x.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨sid, cmt, k, msg, ctx, n, c, rfl, hk, hs⟩ := hq
    rw [endAt_some H _ _ x sid cmt k msg ctx n c hk hs]
    simp only [map_bind]
    refine prEvent_bind_le_const _ _ _ fun seed _ => ?_
    refine prEvent_bind_le_const _ _ _ fun m _ => ?_
    refine prEvent_bind_le_const _ _ _ fun r _ => ?_
    obtain ⟨o, hs', hbad⟩ := marksW_bad H j hj x k sid cmt msg ctx n c seed
      (fun s => S.commit k.rho (m s)) r hk hL lp hlp
    have hfin : Pr{let b ← (($ᵗ S.Rk : ProbComp S.Rk) >>= fun v =>
        marksW H (markTest j) x k sid cmt msg ctx n c seed
          (replAt j v fun s => S.commit k.rho (m s)) r)}[b = true] ≤
        ((x.g.st.asked.length + 2 * lp.length + 1 + S.slots : ℕ) : ℝ≥0∞) *
          (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
      refine le_trans (prEvent_bind_le_of_support _ _ _ fun v _ b hb hbt => hbad v b hb hbt) ?_
      refine le_trans (badV_le H hE lp _ k.tr k.h ⟨j, hj⟩ _ o hs')
        (mul_le_mul' (Nat.cast_le.mpr ?_) le_rfl)
      simp only [List.length_append, List.length_singleton]
      omega
    refine le_trans (le_of_eq ?_) hfin
    simp only [bind_assoc, pure_bind, map_bind]
  · rw [endAt_else H _ _ x q hq]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt => ?_) zero_le
    rw [mem_pure_eq hb] at hbt
    exact Bool.false_ne_true hbt

/-! ## A property with a number, over a run that stops -/

/-- **A property with a number that a counted query raises by one, over a run that stops**:
`run_family` for a run stopped by a rule. -/
theorem runUntil_family {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : ι → σ → Bool) (Q : ℕ → σ → Prop)
    (hQ : ∀ c c' s, c ≤ c' → Q c s → Q c' s) (p : ι → Prop) [DecidablePred p]
    (hstep : ∀ t s c, Q c s → ∀ w ∈ support ((impl t).run s), Q (c + if p t then 1 else 0) w.2)
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : oa.IsQueryBoundP p n) (s : σ) (c : ℕ)
    (hs : Q c s) (z : Stopped spec α × σ) (hz : z ∈ support (runUntil impl stop oa s)) :
    Q (c + n) z.2 := by
  induction oa using OracleComp.inductionOn generalizing n s c with
  | pure x =>
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hQ c _ s (Nat.le_add_right _ _) hs
  | query_bind t k ih =>
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hQ c _ s (Nat.le_add_right _ _) hs
    rw [ite_eq_right hst] at hz
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hc, hk⟩ := h
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hst' := hstep t s c hs w hw
    have hi := ih w.1 (hk w.1) w.2 _ hst' hz
    by_cases hp : p t
    · have hpos : 0 < n := hc.resolve_left (not_not.2 hp)
      simp only [hp, ↓reduceIte] at hi
      exact hQ _ _ _ (by omega) hi
    · simp only [hp, ↓reduceIte] at hi
      exact hQ _ _ _ (by omega) hi

/-- **A property with a number that two kinds of counted queries raise, over a run that
stops**: `run_family2` for a run stopped by a rule. -/
theorem runUntil_family2 {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : ι → σ → Bool) (Q : ℕ → σ → Prop)
    (hQ : ∀ n n' s, n ≤ n' → Q n s → Q n' s) (p₁ p₂ : ι → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (C : ℕ)
    (hstep : ∀ t s n, Q n s → ∀ w ∈ support ((impl t).run s),
      Q (n + (if p₁ t then 1 else 0) + (if p₂ t then C else 0)) w.2)
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h1 : oa.IsQueryBoundP p₁ n₁)
    (h2 : oa.IsQueryBoundP p₂ n₂) (s : σ) (n : ℕ) (hs : Q n s) (z : Stopped spec α × σ)
    (hz : z ∈ support (runUntil impl stop oa s)) : Q (n + n₁ + C * n₂) z.2 := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s n with
  | pure a =>
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hQ n _ s (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs
  | query_bind t k ih =>
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hQ n _ s (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs
    rw [ite_eq_right hst] at hz
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    obtain ⟨hc1, hk1⟩ := h1
    obtain ⟨hc2, hk2⟩ := h2
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hst' := hstep t s n hs w hw
    have hi := ih w.1 (hk1 w.1) (hk2 w.1) w.2 _ hst' hz
    by_cases hp1 : p₁ t
    · have hpos1 : 0 < n₁ := hc1.resolve_left (not_not.2 hp1)
      by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
      · simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
    · by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
      · simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi

/-- What the signer may still add for one session is at most the sum over the sessions. -/
theorem remCost_le_pot {ι : Type} [Fintype ι] (c : HashCost) (f : ι → Option (SimSess S))
    (a : ι) : remCost S c (f a) ≤ pot S c f :=
  Finset.single_le_sum (f := fun a => remCost S c (f a)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)

/-! ## The counts at the stop -/

/-- **The counts where the game G4a with marks stopped** (`Sim/Plan.md`, G4, goal (m4)).
Under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary bounded as
the lemma asks, from a state the first stage reached and whatever key is told: where the run
of the second stage stops, the table is listed, and a list holds every input at which an
answer is kept; and where it stopped at a query, the inputs asked, twice that list, one and
the number of slots are together at most `qROs` and twice the number of slots and one times
`qS - 1`. The session of the query waits, so its attempt has added nothing yet. -/
theorem stop_counts (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (i : ℕ) (rho : B32) (z : ((Party → S.Rk) × A.St) × G3St H)
    (hz : z ∈ support ((simulateQ (base4a H) (A.choose rho)).run (G3St.init H)))
    (piece : S.Piece) (k : SimKey S) (st : A.St) (th : S.Rk) (pk : S.PK)
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G3St H) × G4Aux S))
    (hy : y ∈ support (runUntil (implM H piece) (stopAtM i) (A.main st th pk)
      ((⟨[], []⟩, z.2.setKey k), G4Aux.init))) :
    Listed H y.2.1.2.g.st ∧ ∃ lp : List S.ιRO,
      (∀ t, (y.2.1.2.g.pend t).isSome = true → t ∈ lp) ∧
      ∀ t kk, y.1 = Sum.inr ⟨t, kk⟩ →
        y.2.1.2.g.st.asked.length + 2 * lp.length + 1 + S.slots ≤
          qROs + 2 * ((S.slots + 1) * (qS - 1)) := by
  have hpos := hashCommit_pos H hc
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  -- the table is listed
  have hL1 : Listed H z.2.g.st := (base4a_run_kl H _ _ z hz).2 (listed_init H)
  obtain ⟨hL, hstop⟩ := runUntil_inv_stop (implM H piece) (stopAtM i)
    (fun s => Listed H s.1.2.g.st) (fun t s hs _ w hw => (implM_kl H piece t s w hw).2 hs)
    _ _ (show Listed H (z.2.setKey k).g.st from fun t ht => hL1 t ht) y hy
  -- the answers kept
  have h0 : KeptCount H 0 (G3St.init H) :=
    ⟨[], [], fun t ht => absurd ht Bool.false_ne_true, fun t ht => absurd ht List.not_mem_nil,
      fun t ht => absurd ht List.not_mem_nil,
      le_of_eq (by change 0 + waiting (fun _ : B32 => (none : Option (SimSess S))) = 0
                   rw [waiting_none]),
      le_of_eq (by change 0 + S.slots * waiting (fun _ : B32 => (none : Option (SimSess S))) =
                     S.slots * 0
                   rw [waiting_none, Nat.mul_zero])⟩
  have k1 : KeptCount H 0 z.2 := h0.shrink (base4a_run_shrink H _ _ z hz)
  have k2 := runUntil_family (implM H piece) (stopAtM i)
    (fun c' (s : (SimTrack S × G3St H) × G4Aux S) => KeptCount H c' s.1.2)
    (fun c c' s hcc hq => hq.mono hcc) (fun t => isIdealAttemptStart S t = true)
    (fun t s c' hs w hw => sim4a_kept H piece t s.1 hs (w.1, w.2.1)
      (implM_mem_proj H piece t s w hw)) _ (hS st th pk) _ 0 (k1.setKey k) y hy
  -- the inputs asked
  have c1 := base4a_run_calm H _ (ha rho) (G3St.init H) z hz
  have a0 : AK H c 0 (G3St.init H) :=
    ⟨[], fun t ht => absurd ht.1 Bool.false_ne_true, le_of_eq (by
      change 0 + 0 + pot S c (fun _ : B32 => (none : Option (SimSess S))) = 0
      rw [pot_none])⟩
  have a1 : AK H c (0 + a) z.2 := a0.calm c1
  have ak1 : AK H c (0 + a) (z.2.setKey k) := by
    obtain ⟨l, g1, g2⟩ := a1
    refine ⟨l, fun t ht => g1 t ⟨ht.1, ht.2.1, ht.2.2.1, fun hr => ?_⟩, g2⟩
    obtain ⟨sid, k', msg, ctx, n, cmts, fd, own, z0, -, e2, -⟩ := hr
    rw [c1.sess] at e2
    cases e2
  have a2 := runUntil_family2 (implM H piece) (stopAtM i)
    (fun n (s : (SimTrack S × G3St H) × G4Aux S) => AK H c n s.1.2)
    (fun n n' s hn hq => hq.mono hn)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s n hs w hw => sim4a_ak H hK hc piece t s.1 n hs (w.1, w.2.1)
      (implM_mem_proj H piece t s w hw)) _ (hbm st th pk) (hS st th pk) _ (0 + a) ak1 y hy
  obtain ⟨lm, ls, g1, -, -, g4, g5⟩ := (k2 : KeptCount H (0 + qS) y.2.1.2)
  obtain ⟨l, -, g6⟩ := (a2 : AK H c (0 + a + b + attCost S c * qS) y.2.1.2)
  refine ⟨hL, lm ++ ls, fun t ht => List.mem_append.mpr (g1 t ht), fun t kk hy1 => ?_⟩
  have hst := hstop t kk hy1
  obtain ⟨sid, hcm⟩ : ∃ sid, isCommitted (y.2.1.2.g.st.sess sid) = true := by
    rcases t with t | q
    · cases hst
    · cases q with
      | round2 sid cmt =>
        change (isCommitted (y.2.1.2.g.st.sess sid) && (y.2.1.2.g.st.key).isSome &&
          decide (y.2.2.n = i)) = true at hst
        exact ⟨sid, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hst).1).1⟩
      | start sid msg ctx => cases hst
      | next sid => cases hst
      | round3 sid w0 => cases hst
      | finish sid z => cases hst
  have hw := waiting_pos y.2.1.2.g.st.sess sid hcm
  obtain ⟨msg, ctx, n, c0, hs⟩ := (isCommitted_iff _).mp hcm
  have hrem : remCost S c (y.2.1.2.g.st.sess sid) = attCost S c := by
    rw [hs]
    rfl
  have hpot := remCost_le_pot c y.2.1.2.g.st.sess sid
  rw [hrem, attCost_eq] at hpot
  rw [attCost_eq] at g6
  rw [Nat.zero_add] at g4 g5
  unfold SimBudget at hb
  have h2 : 2 ≤ c.challenge := challenge_cost_two H hc msg ctx
  have hX : S.slots ≤ S.slots * (c.challenge + c.combine + c.gate) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  have hKw : S.slots * 1 ≤ S.slots * waiting y.2.1.2.g.st.sess := Nat.mul_le_mul_left _ hw
  have e1 : (S.slots + 1) * (qS - 1) = S.slots * (qS - 1) + (qS - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e2 : S.slots * (qS - 1) = S.slots * qS - S.slots := Nat.mul_sub_one _ _
  rw [List.length_append]
  omega

/-! ## The uniform world -/

/-- **The uniform world of the distinguisher of the hop G4** (`Sim/Plan.md`, G4, goal (m4)).
Under `EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with a slot, for an
adversary bounded as the lemma asks: the game stopped in which one slot of the attempt
revealed at the stop has a uniform vector says yes with probability at most `qROs` and twice
the number of slots and one times `qS - 1`, times the chance that the high part of a uniform
vector is a given value. -/
theorem distWorld4_uniform_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let b ← distWorld4 H A qS (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))}[b = true] ≤
      ((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  unfold distWorld4 stopFromV
  simp only [map_bind]
  refine prEvent_bind_le_const _ _ _ fun rho _ => ?_
  refine prEvent_bind_le_const _ _ _ fun i _ => ?_
  refine prEvent_bind_le_const _ _ _ fun j _ => ?_
  refine prEvent_bind_le_const _ _ _ fun z hz => ?_
  refine prEvent_bind_le_const _ _ _ fun piece _ => ?_
  refine prEvent_bind_le_const _ _ _ fun y hy => ?_
  obtain ⟨hL, lp, hlp, hcnt⟩ := stop_counts H hK hc hb A hA i.val rho z hz piece _ _ _ _ y hy
  have hj : j.val < S.slots := by
    have := j.isLt
    omega
  rcases y with ⟨out | q, s⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt => ?_) zero_le
    rw [mem_pure_eq hb] at hbt
    exact Bool.false_ne_true hbt
  · exact le_trans (endAt_uniform_le H hE j.val hj s.1.2 q.1 hL lp hlp)
      (mul_le_mul' (Nat.cast_le.mpr (hcnt q.1 q.2 rfl)) le_rfl)

/-- **The uniform world of the distinguisher, as the Module-LWE game of the secret
randomness with the uniform vector.** -/
theorem maskMLWE4_false_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) false) {true} ≤
      ((qROs + 2 * ((S.slots + 1) * (qS - 1)) : ℕ) : ℝ≥0∞) *
        (((2 * gamma2 + 1 : ℕ) : ℝ≥0∞) / modulusQ) ^ rkCoeffs := by
  rw [maskMLWE4_false]
  exact distWorld4_uniform_le H hE hK hc hb A hA

end Group101Proof
