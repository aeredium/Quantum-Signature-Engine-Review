import Group101Proof.Proof.RoundChecks

/-!
# The reduction's two lists hold what its table holds, and so what the list of the game holds

`Proof/Plan.md`, sections 10.2 (difference 4) and 11. The reduction extracts from two lists
it keeps beside its table (`RedTable.logR`, `RedTable.logT`); the last game extracts from the
list of the game. Section 10 left as a reading that the two hold the same entries for the two
other parties along a common run. Here it is an invariant of each side and a corollary.

* `RedTabInv`: for a party other than the honest one, an entry stands in a list of the
  reduction exactly when its table answers that input with that value.
  `redTabInv_write`: a write keeps it when the input is not one of those (the honest party's
  own commitments, a matrix seed), or when the table had no answer there.
* `KeepsT` with its rules, `redCer_keeps`, `redImpl_keeps`, `red_runUntil_redTabInv`: every
  answer of the reduction and every run of it keeps the invariant.
* `logTab_cacheQuery_unlogged`: the writes of the last game keep the agreement of its list
  and its table.
* `lists_agree_R`, `lists_agree_T`: under the two invariants, with the tables joined, the
  two lists hold the same entries for the two other parties. `extractR_agree`,
  `extractT_agree`: so the two extractions agree outside a collision.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The reduction's lists are its table**, for the parties other than the honest one. -/
def RedTabInv (h : Party) (T : RedTable S) : Prop :=
  (∀ (ctx : B64) (j : Party) (r u : B32), j ≠ h →
    ((ctx, j, r, u) ∈ T.logR ↔ T.tab (.commitR ctx j r) = some u)) ∧
  (∀ (ctx : B64) (j : Party) (t : S.Rk) (u : B32), j ≠ h →
    ((ctx, j, t, u) ∈ T.logT ↔ T.tab (.commitT ctx j t) = some u))

/-- Nothing answered: the lists are empty. -/
theorem redTabInv_empty (h : Party) : RedTabInv S h (RedTable.empty S) := by
  refine ⟨fun ctx j r u _ => ⟨fun hm => ?_, fun ht => ?_⟩,
    fun ctx j t u _ => ⟨fun hm => ?_, fun ht => ?_⟩⟩
  · cases hm
  · cases ht
  · cases hm
  · cases ht

/-- An entry under the label `COMMIT-R` is added to the first list only for its own input. -/
theorem mem_logAddR_of_ne (q : HashQuery S) (u : (cerSpec S).Range q)
    (L : List (B64 × Party × B32 × B32)) (ctx : B64) (j : Party) (r u' : B32)
    (hne : (HashQuery.commitR ctx j r : HashQuery S) ≠ q) :
    (ctx, j, r, u') ∈ logAddR S q u L ↔ (ctx, j, r, u') ∈ L := by
  cases q with
  | commitR ctx0 i r0 =>
    change (ctx, j, r, u') ∈ ((ctx0, i, r0, u) : B64 × Party × B32 × B32) :: L ↔ _
    rw [List.mem_cons]
    refine ⟨fun hm => hm.resolve_left fun e => hne ?_, Or.inr⟩
    injection e with e1 e
    injection e with e2 e
    injection e with e3 e4
    rw [e1, e2, e3]
  | _ => exact Iff.rfl

/-- An entry under the label `COMMIT-T` is added to the second list only for its own
input. -/
theorem mem_logAddT_of_ne (q : HashQuery S) (u : (cerSpec S).Range q)
    (L : List (B64 × Party × S.Rk × B32)) (ctx : B64) (j : Party) (t : S.Rk) (u' : B32)
    (hne : (HashQuery.commitT ctx j t : HashQuery S) ≠ q) :
    (ctx, j, t, u') ∈ logAddT S q u L ↔ (ctx, j, t, u') ∈ L := by
  cases q with
  | commitT ctx0 i t0 =>
    change (ctx, j, t, u') ∈ ((ctx0, i, t0, u) : B64 × Party × S.Rk × B32) :: L ↔ _
    rw [List.mem_cons]
    refine ⟨fun hm => hm.resolve_left fun e => hne ?_, Or.inr⟩
    injection e with e1 e
    injection e with e2 e
    injection e with e3 e4
    rw [e1, e2, e3]
  | _ => exact Iff.rfl

/-- **A write keeps the lists and the table together**, when its input is not one at which a
commitment of another party can be opened, or when the table had no answer there. -/
theorem redTabInv_write (h : Party) (T : RedTable S) (hT : RedTabInv S h T) (q : HashQuery S)
    (u : (cerSpec S).Range q) (hok : logged S h q = false ∨ T.tab q = none) :
    RedTabInv S h (T.write S q u) := by
  have fresh : ∀ q' : HashQuery S, logged S h q' = true → q' = q → T.tab q = none := by
    intro q' hl e
    rcases hok with hno | hfresh
    · rw [e, hno] at hl
      cases hl
    · exact hfresh
  refine ⟨fun ctx j r u' hj => ?_, fun ctx j t u' hj => ?_⟩
  · have hl : logged S h (.commitR ctx j r) = true := by simp [logged, hj]
    change (ctx, j, r, u') ∈ logAddR S q u T.logR ↔
      (T.tab.cacheQuery q u) (.commitR ctx j r) = some u'
    by_cases hk : (HashQuery.commitR ctx j r : HashQuery S) = q
    · have hnone := fresh _ hl hk
      subst hk
      rw [QueryCache.cacheQuery_self]
      change (ctx, j, r, u') ∈ ((ctx, j, r, u) : B64 × Party × B32 × B32) :: T.logR ↔
        (some u : Option B32) = some u'
      rw [List.mem_cons]
      constructor
      · rintro (e | hm)
        · injection e with _ e
          injection e with _ e
          injection e with _ e4
          rw [e4]
        · rw [(hT.1 ctx j r u' hj).mp hm] at hnone
          cases hnone
      · intro e
        injection e with e
        rw [e]
        exact Or.inl rfl
    · rw [mem_logAddR_of_ne S q u T.logR ctx j r u' hk, QueryCache.cacheQuery_of_ne _ _ hk]
      exact hT.1 ctx j r u' hj
  · have hl : logged S h (.commitT ctx j t) = true := by simp [logged, hj]
    change (ctx, j, t, u') ∈ logAddT S q u T.logT ↔
      (T.tab.cacheQuery q u) (.commitT ctx j t) = some u'
    by_cases hk : (HashQuery.commitT ctx j t : HashQuery S) = q
    · have hnone := fresh _ hl hk
      subst hk
      rw [QueryCache.cacheQuery_self]
      change (ctx, j, t, u') ∈ ((ctx, j, t, u) : B64 × Party × S.Rk × B32) :: T.logT ↔
        (some u : Option B32) = some u'
      rw [List.mem_cons]
      constructor
      · rintro (e | hm)
        · injection e with _ e
          injection e with _ e
          injection e with _ e4
          rw [e4]
        · rw [(hT.2 ctx j t u' hj).mp hm] at hnone
          cases hnone
      · intro e
        injection e with e
        rw [e]
        exact Or.inl rfl
    · rw [mem_logAddT_of_ne S q u T.logT ctx j t u' hk, QueryCache.cacheQuery_of_ne _ _ hk]
      exact hT.2 ctx j t u' hj

/-! ## Every answer of the reduction keeps the invariant -/

section Handler

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
  (lf : (α : Type) → SchemeComp S α → OracleComp spec' α)
  (fwd : (q : SignQuery S) → OracleComp spec' (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- A part of an answer of the reduction keeps its lists and its table together. -/
def KeepsT {β : Type} (B : StateT (RedTable S) (OracleComp spec') β) : Prop :=
  ∀ T, RedTabInv S h T → ∀ w ∈ support (B.run T), RedTabInv S h w.2

variable {h}

theorem keeps_pure {β : Type} (b : β) :
    KeepsT S h (pure b : StateT (RedTable S) (OracleComp spec') β) := by
  intro T hT w hw
  change w ∈ support (pure (b, T) : OracleComp spec' _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  exact hT

theorem keeps_bind {β γ : Type} {g : StateT (RedTable S) (OracleComp spec') γ}
    {f : γ → StateT (RedTable S) (OracleComp spec') β} (hg : KeepsT S h g)
    (hf : ∀ a, KeepsT S h (f a)) : KeepsT S h (g >>= f) := by
  intro T hT w hw
  rw [StateT.run_bind] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  exact hf y.1 y.2 (hg T hT y hy) w hw

theorem keeps_lift {β : Type} (y : OracleComp spec' β) :
    KeepsT S h (StateT.lift y : StateT (RedTable S) (OracleComp spec') β) := by
  intro T hT w hw
  change w ∈ support (y >>= fun a => pure (a, T)) at hw
  obtain ⟨a, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  exact hT

theorem keeps_write (q : HashQuery S) (u : (cerSpec S).Range q) (hq : logged S h q = false) :
    KeepsT S h (modify fun T : RedTable S => T.write S q u :
      StateT (RedTable S) (OracleComp spec') PUnit) := by
  intro T hT w hw
  change w ∈ support (pure (PUnit.unit, T.write S q u) : OracleComp spec' _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  exact redTabInv_write S h T hT q u (Or.inl hq)

theorem keeps_lazyH (q : HashQuery S) : KeepsT S h (lazyH S lf q) := by
  intro T hT w hw
  change w ∈ support (lazyH S lf q T) at hw
  unfold lazyH at hw
  rcases hq : T.tab q with _ | u
  · rw [hq] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact redTabInv_write S h T hT q u (Or.inr hq)
  · rw [hq] at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact hT

theorem keeps_worldSim (t : (World S).Domain) : KeepsT S h (worldSim S lf t) := by
  rcases t with n0 | t | q
  · exact keeps_lift S _
  · exact keeps_lift S _
  · exact keeps_lazyH S lf q

theorem keeps_inW {α : Type} (x : OracleComp (World S) α) : KeepsT S h (inW S lf x) := by
  intro T hT
  induction x using OracleComp.inductionOn generalizing T with
  | pure a => exact keeps_pure S a T hT
  | query_bind t k ih =>
    intro w hw
    unfold inW at hw
    rw [simulateQ_run_query_bind] at hw
    obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    exact ih y.1 y.2 (keeps_worldSim S lf t T hT y hy) w hw

variable (h)

/-- **A ceremony query, as the reduction answers it, keeps its lists and its table
together.** Its writes are at the honest party's own commitment inputs and at an input of
the matrix seed. -/
theorem redCer_keeps (q : CerQuery S) (s : RedState S) :
    KeepsT S h (redCer S lf h lpk lsk i rho th q s) := by
  have hon : ∀ q : CerQuery S, KeepsT S h (honCer S lf h lpk lsk q s) := fun q =>
    keeps_bind S (keeps_inW S lf _) fun _ => keeps_pure S _
  have refuse : ∀ q : CerQuery S, KeepsT S h (refuseCer S (m := OracleComp spec') q s) :=
    fun q => keeps_pure S _
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, sg⟩
  · simp only [redCer]
    split
    · exact refuse _
    · split
      · exact keeps_bind S (keeps_inW S lf _) fun _ =>
          keeps_bind S (keeps_lift S _) fun _ => keeps_pure S _
      · exact keeps_bind S (hon _) fun _ => keeps_pure S _
  · simp only [redCer]
    split
    · split
      · refine keeps_bind S (keeps_lift S _) fun r0 => keeps_bind S ?_ fun logR =>
          keeps_bind S ?_ fun _ => keeps_pure S _
        · intro T hT w hw
          change w ∈ support (pure (T.logR, T.write S _ _) : OracleComp spec' _) at hw
          rw [support_pure, Set.mem_singleton_iff] at hw
          rw [hw]
          exact redTabInv_write S h T hT _ _ (Or.inl (by simp [logged]))
        · split
          · exact keeps_write S _ _ rfl
          · exact keeps_pure S _
      · exact refuse _
    · exact hon _
  · simp only [redCer]
    split
    · split
      · refine keeps_bind S (keeps_inW S lf _) fun ok => ?_
        split
        · exact keeps_bind S (keeps_inW S lf _) fun _ =>
            keeps_bind S (keeps_lift S _) fun _ => keeps_pure S _
        · exact keeps_pure S _
      · exact refuse _
    · exact hon _
  · simp only [redCer]
    split
    · split
      · exact keeps_bind S (keeps_write S _ _ (by simp [logged])) fun _ =>
          keeps_bind S (keeps_inW S lf _) fun _ => keeps_pure S _
      · exact refuse _
    · exact hon _
  · simp only [redCer]
    split
    · split
      · refine keeps_bind S (keeps_inW S lf _) fun o => ?_
        cases o <;> exact keeps_pure S _
      · exact refuse _
    · exact hon _

/-- **Every answer of the reduction keeps its lists and its table together.** -/
theorem redImpl_keeps (t : (World S + honestSpec S).Domain) (s : RedState S) :
    KeepsT S h ((redImpl S lf fwd h lpk lsk i rho th t).run s) := by
  rcases t with t | q | ⟨n, q⟩
  · exact keeps_bind S (keeps_worldSim S lf t) fun _ => keeps_pure S _
  · exact redCer_keeps S lf h lpk lsk i rho th q s
  · change KeepsT S h (if (decide (s.chosen = some n) && s.ph.isDone) = true then _ else _)
    split
    · exact keeps_bind S (keeps_lift S _) fun _ => keeps_pure S _
    · exact keeps_bind S (keeps_inW S lf _) fun _ => keeps_pure S _

/-- **Every run of the reduction that stops keeps its lists and its table together.** -/
theorem red_runUntil_redTabInv {α : Type}
    (stop : (World S + honestSpec S).Domain → RedState S → Bool)
    (oa : OracleComp (World S + honestSpec S) α) (s : RedState S) (T : RedTable S)
    (hT : RedTabInv S h T) :
    ∀ z ∈ support ((runUntil (redImpl S lf fwd h lpk lsk i rho th) stop oa s).run T),
      RedTabInv S h z.2 := by
  induction oa using OracleComp.inductionOn generalizing s T with
  | pure a =>
    intro z hz
    rw [runUntil_pure] at hz
    change z ∈ support (pure ((Sum.inl a, s), T) : OracleComp spec' _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hT
  | query_bind t k ih =>
    intro z hz
    rw [runUntil_query_bind] at hz
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs] at hz
      change z ∈ support (pure ((Sum.inr ⟨t, k⟩, s), T) : OracleComp spec' _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hT
    · rw [ite_eq_right hs, StateT.run_bind] at hz
      obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih y.1.1 y.1.2 y.2 (redImpl_keeps S lf fwd h lpk lsk i rho th t s T hT y hy) z hz

end Handler

/-! ## The two lists hold the same entries -/

/-- **A write of the last game keeps its list and its table together**: the inputs it writes
at (the honest party's own commitments, a matrix seed) are not written to the list. -/
theorem logTab_cacheQuery_unlogged (h : Party) (l : HLog S) (c : WCache S)
    (hT : LogTab S h l c) (q : HashQuery S) (u : (cerSpec S).Range q)
    (hq : logged S h q = false) : LogTab S h l (c.cacheQuery (Sum.inr q) u) := by
  refine ⟨hT.1, fun q' u' hq' => ?_⟩
  have hne : (Sum.inr q' : (S.roSpec + cerSpec S).Domain) ≠ Sum.inr q := by
    intro e
    rw [Sum.inr.inj e, hq] at hq'
    cases hq'
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact hT.2 q' u' hq'

/-- **The reduction's list of random strings and the list of the game hold the same entries
for the two other parties**, when each agrees with its table and the tables are joined. -/
theorem lists_agree_R (h : Party) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (l : HLog S)
    (hR : RedTabInv S h T) (hL : LogTab S h l (joinTab S c₁ T)) (ctx : B64) (j : Party)
    (r u : B32) (hj : j ≠ h) : (ctx, j, r, u) ∈ T.logR ↔ (ctx, j, r, u) ∈ logROf S l := by
  have hl : logged S h (.commitR ctx j r) = true := by simp [logged, hj]
  rw [mem_logROf, hR.1 ctx j r u hj]
  exact hL.2 (.commitR ctx j r) u hl

/-- The same for the list of partial public keys. -/
theorem lists_agree_T (h : Party) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (l : HLog S)
    (hR : RedTabInv S h T) (hL : LogTab S h l (joinTab S c₁ T)) (ctx : B64) (j : Party)
    (t : S.Rk) (u : B32) (hj : j ≠ h) :
    (ctx, j, t, u) ∈ T.logT ↔ (ctx, j, t, u) ∈ logTOf S l := by
  have hl : logged S h (.commitT ctx j t) = true := by simp [logged, hj]
  rw [mem_logTOf, hR.2 ctx j t u hj]
  exact hL.2 (.commitT ctx j t) u hl

/-- **The two extractions of a random string agree outside a collision.** -/
theorem extractR_agree (h : Party) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (l : HLog S)
    (hR : RedTabInv S h T) (hL : LogTab S h l (joinTab S c₁ T)) (hnc : ¬ LogCollision S l)
    (ctx : B64) (j : Party) (c : B32) (hj : j ≠ h) :
    extractR T.logR ctx j c = extractR (logROf S l) ctx j c :=
  (extractR_congr (logROf S l) T.logR ctx j c
    (fun r => (lists_agree_R S h T c₁ l hR hL ctx j r c hj).symm)
    (fun r r' h1 h2 => logROf_unique S l hnc ctx j c r r' h1 h2)).symm

/-- **The two extractions of a partial public key agree outside a collision.** -/
theorem extractT_agree (h : Party) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (l : HLog S)
    (hR : RedTabInv S h T) (hL : LogTab S h l (joinTab S c₁ T)) (hnc : ¬ LogCollision S l)
    (ctx : B64) (j : Party) (d : B32) (hj : j ≠ h) :
    extractT S T.logT ctx j d = extractT S (logTOf S l) ctx j d :=
  (extractT_congr S (logTOf S l) T.logT ctx j d
    (fun t => (lists_agree_T S h T c₁ l hR hL ctx j t d hj).symm)
    (fun t t' h1 h2 => logTOf_unique S l hnc ctx j d t t' h1 h2)).symm

end Group101Proof
