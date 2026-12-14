import Group101Proof.Proof.SchemeCost

/-!
# The cost of the reduction's steps in queries to the hash functions of the scheme

`Proof/Plan.md`, section 10, step 2. The costs of `Proof/SchemeCost.lean` are brought to the
programs the reduction runs.

* `isWorldSchemeHash`: the queries of a program of the world to the hash functions of the
  scheme. `liftS_scheme_bound`, `hashH_scheme_bound`, `round4_scheme_bound`,
  `round5_scheme_bound`: the honest party's rounds.
* `cerSchemeRem`, `cerStep_scheme_cost`: what a ceremony may still cost, and one ceremony
  query against it.
* `inW_bound`: a program of the world, run by the reduction on its own table, asks the hash
  functions of the scheme no more often than the program does. It is stated for any monad of
  programs the reduction may run in (`LfOK`), so that it serves both stages.
* `StepOK`, with its rules: a way to state and to prove, branch by branch, what one answer of
  the reduction costs and what its state is afterwards.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The queries of a program of the world to the hash functions of the scheme -/

/-- Whether a query to an oracle of the world is a query to a hash function of the scheme. -/
def isWorldSchemeHash : (World S).Domain → Bool
  | .inr (.inl _) => true
  | _ => false

/-- A computation of the scheme, run in the world, asks what it asks. -/
theorem liftS_scheme_bound {α : Type} (x : SchemeComp S α) {n : ℕ}
    (hx : IsQueryBoundP x (fun t => isChooseSchemeHash S t = true) n) :
    IsQueryBoundP (liftS S x) (fun t => isWorldSchemeHash S t = true) n := by
  have e : liftS S x = liftComp x (World S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ (hx.of_imp ?_)
  rintro (n | t) h
  · exact absurd h Bool.false_ne_true
  · rfl

/-- A draw, run in the world, asks no hash function of the scheme. -/
theorem liftP_scheme_bound {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (World S) α)
      (fun t => isWorldSchemeHash S t = true) 0 := by
  have e : (liftM x : OracleComp (World S) α) = liftComp x (World S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro n h
  exact Bool.false_ne_true h

/-- A query to the hash of the ceremony is no query to a hash function of the scheme. -/
theorem hashH_scheme_bound (q : HashQuery S) :
    IsQueryBoundP (hashH S q) (fun t => isWorldSchemeHash S t = true) 0 := by
  change IsQueryBoundP
    (liftM ((World S).query (Sum.inr (Sum.inr q))) : OracleComp (World S) _) _ 0
  rw [isQueryBoundP_query_iff]
  intro h
  exact absurd h Bool.false_ne_true

/-- The check of round 3 asks no hash function of the scheme. -/
theorem commitROpens_scheme_bound (ctx : B64) (c r : Party → B32) :
    IsQueryBoundP (commitROpens S ctx c r) (fun t => isWorldSchemeHash S t = true) 0 := by
  unfold commitROpens
  have key := allParties_bound (fun t => isWorldSchemeHash S t = true)
    (fun j => (hCommitR S ctx j (r j) >>= fun c' => pure (decide (c j = c')) :
      OracleComp (World S) Bool)) 0
    (fun j => isQueryBoundP_bind_le (hashH_scheme_bound S _)
      (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega))
  rwa [Nat.mul_zero] at key

/-- Round 1 asks no hash function of the scheme. -/
theorem round1_scheme_bound (ctx : B64) (i : Party) :
    IsQueryBoundP (round1 S ctx i) (fun t => isWorldSchemeHash S t = true) 0 := by
  unfold round1
  refine isQueryBoundP_bind_le (liftP_scheme_bound S _) (fun k _ => ?_) (m := 0) (by omega)
  refine isQueryBoundP_bind_le (liftP_scheme_bound S _) (fun r _ => ?_) (m := 0) (by omega)
  refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun c _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- Round 3 asks no hash function of the scheme. -/
theorem round3_scheme_bound (ctx : B64) (i : Party) (k : B32) (c r : Party → B32) :
    IsQueryBoundP (round3 S ctx i k c r) (fun t => isWorldSchemeHash S t = true) 0 := by
  unfold round3
  refine isQueryBoundP_bind_le (commitROpens_scheme_bound S ctx c r) (fun b _ => ?_) (m := 0)
    (by omega)
  split
  · refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The message of a transcript signature asks no hash function of the scheme. -/
theorem transcriptMessage_scheme_bound (tr : Transcript) (j : Party) (t : S.Rk) :
    IsQueryBoundP (transcriptMessage S tr j t) (fun t => isWorldSchemeHash S t = true) 0 := by
  unfold transcriptMessage
  refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- Round 4: one long-term signature. -/
theorem round4_scheme_bound {c : HashCost} (hc : HashCostBound S c) (lpk : S.PK) (lsk : S.LSK)
    (tr : Transcript) (i : Party) (t : S.Rk) :
    IsQueryBoundP (round4 S lpk lsk tr i t) (fun t => isWorldSchemeHash S t = true) c.sign := by
  unfold round4
  refine isQueryBoundP_bind_le (transcriptMessage_scheme_bound S tr i t) (fun m _ => ?_)
    (m := c.sign) (by omega)
  exact liftS_scheme_bound S _ (hc.sign _ _ _)

/-- Round 5: three verifications. -/
theorem round5_scheme_bound {c : HashCost} (hc : HashCostBound S c) (lpk : Party → S.PK)
    (tr : Transcript) (rho : B32) (t : Party → S.Rk) (s : Party → S.Sig) :
    IsQueryBoundP (round5 S lpk tr rho t s) (fun t => isWorldSchemeHash S t = true)
      (3 * c.verify) := by
  unfold round5
  refine isQueryBoundP_bind_le (n := 3 * c.verify) (m := 0)
    (allParties_bound _ _ c.verify fun j => ?_) (fun b _ => ?_) (by omega)
  · refine isQueryBoundP_bind_le (transcriptMessage_scheme_bound S tr j (t j)) (fun _ _ => ?_)
      (m := c.verify) (by omega)
    refine isQueryBoundP_bind_le (liftS_scheme_bound S _ (hc.verify _ _ _)) (fun _ _ => ?_)
      (m := 0) (by omega)
    refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _
  · cases b <;> exact isQueryBoundP_pure _ _ _

/-! ## What a ceremony may still cost -/

/-- What a ceremony costs in all: one long-term signature and three verifications. -/
def cerSchemeCost (c : HashCost) : ℕ := c.sign + 3 * c.verify

/-- What a ceremony may still cost, from where it stands. -/
def cerSchemeRem (c : HashCost) : CerState S → ℕ
  | .sent1 .. => c.sign + 3 * c.verify
  | .sent2 .. => c.sign + 3 * c.verify
  | .sent3 .. => c.sign + 3 * c.verify
  | .sent4 .. => 3 * c.verify
  | _ => 0

theorem cerSchemeRem_afterRefusal (c : HashCost) (cs : CerState S) :
    cerSchemeRem S c cs.afterRefusal = 0 := by
  cases cs <;> rfl

/-- **A ceremony query costs no more than the ceremony releases**, and `cerSchemeCost` more
when it is a start query. -/
theorem cerStep_scheme_cost {c : HashCost} (hc : HashCostBound S c) (h : Party) (lpk : S.PK)
    (lsk : S.LSK) (q : CerQuery S) (cs : CerState S) :
    ∃ cq r : ℕ,
      IsQueryBoundP (cerStep S h lpk lsk q cs) (fun t => isWorldSchemeHash S t = true) cq ∧
      (∀ out ∈ support (cerStep S h lpk lsk q cs), cerSchemeRem S c out.2 ≤ r) ∧
      cq + r ≤ cerSchemeRem S c cs +
        (if cerIsStart S q = true then cerSchemeCost c else 0) := by
  have refuse : ∀ (q : CerQuery S) (cs : CerState S),
      cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) →
      ∃ cq r : ℕ,
        IsQueryBoundP (cerStep S h lpk lsk q cs) (fun t => isWorldSchemeHash S t = true) cq ∧
        (∀ out ∈ support (cerStep S h lpk lsk q cs), cerSchemeRem S c out.2 ≤ r) ∧
        cq + r ≤ cerSchemeRem S c cs +
          (if cerIsStart S q = true then cerSchemeCost c else 0) := by
    intro q cs e
    refine ⟨0, 0, ?_, ?_, by omega⟩
    · rw [e]
      exact isQueryBoundP_pure _ _ _
    · intro out hout
      rw [e, support_pure, Set.mem_singleton_iff] at hout
      rw [hout, cerSchemeRem_afterRefusal]
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, s⟩
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case idle =>
      refine ⟨0, c.sign + 3 * c.verify, ?_, ?_, by simp [cerSchemeRem, cerIsStart, cerSchemeCost]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (hashH_scheme_bound S _) (fun ctx _ => ?_) (m := 0)
          (by omega)
        refine isQueryBoundP_bind_le (round1_scheme_bound S ctx h) (fun x _ => ?_) (m := 0)
          (by omega)
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨ctx, -, x, -, rfl⟩ := hout
        simp [cerSchemeRem]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | ⟨lpks, ctx, k, r, cOwn⟩ | _ | _ | _ | _ | _
    case sent1 =>
      refine ⟨0, c.sign + 3 * c.verify, ?_, ?_, by simp [cerSchemeRem, cerIsStart]⟩
      · simp only [cerStep]
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        simp [cerSchemeRem]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | ⟨lpks, ctx, k, rOwn, c'⟩ | _ | _ | _ | _
    case sent2 =>
      refine ⟨0, c.sign + 3 * c.verify, ?_, ?_, by simp [cerSchemeRem, cerIsStart]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round3_scheme_bound S ctx h k c' _) (fun o _ => ?_)
          (m := 0) (by omega)
        cases o <;> exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff] at hout
        obtain ⟨o, -, hout⟩ := hout
        cases o <;>
          · simp only [support_pure, Set.mem_singleton_iff] at hout
            rw [hout]
            simp [cerSchemeRem]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | ⟨lpks, ctx, c', r, o⟩ | _ | _ | _
    case sent3 =>
      refine ⟨c.sign, 3 * c.verify, ?_, ?_, by simp [cerSchemeRem, cerIsStart]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round4_scheme_bound S hc _ lsk _ h o.t) (fun s _ => ?_)
          (m := 0) (by omega)
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨s, -, rfl⟩ := hout
        simp [cerSchemeRem]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | ⟨lpks, tr, o, sOwn⟩ | _ | _
    case sent4 =>
      refine ⟨3 * c.verify, 0, ?_, ?_, by simp [cerSchemeRem, cerIsStart]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round5_scheme_bound S hc lpks tr o.rho _ _) (fun pk _ => ?_)
          (m := 0) (by omega)
        cases pk <;> exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff] at hout
        obtain ⟨pk, -, hout⟩ := hout
        cases pk <;>
          · simp only [support_pure, Set.mem_singleton_iff] at hout
            rw [hout]
            simp [cerSchemeRem]
    all_goals exact refuse _ _ rfl

/-! ## A program of the world, run by the reduction -/

section Handler

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} (p' : ι' → Prop) [DecidablePred p']
  (lf : (α : Type) → SchemeComp S α → OracleComp spec' α)

/-- **What is asked of the way the reduction runs a computation of the scheme**: it asks the
marked queries at most `w` times as often as the computation asks the hash functions of the
scheme. The weight is 1 where the marked queries are those to the hash functions of the
scheme, and 0 where they are of another kind, which such a computation never asks. -/
def LfOK (w : ℕ) : Prop :=
  ∀ (α : Type) (x : SchemeComp S α) (n : ℕ),
    IsQueryBoundP x (fun t => isChooseSchemeHash S t = true) n →
      IsQueryBoundP (lf α x) p' (w * n)

variable {p' lf}

/-- A draw, run by the reduction, asks no marked query. -/
theorem lf_draw_bound {w : ℕ} (hlf : LfOK S p' lf w) {α : Type} (x : ProbComp α) :
    IsQueryBoundP (lf α (liftM x)) p' 0 := by
  have h0 := hlf _ _ 0 (liftP_choose_bound S x)
  rwa [Nat.mul_zero] at h0

/-- A query to `H`, answered from the reduction's table, asks no marked query. -/
theorem lazyH_bound {w : ℕ} (hlf : LfOK S p' lf w) (q : HashQuery S) (T : RedTable S) :
    IsQueryBoundP ((lazyH S lf q).run T) p' 0 := by
  change IsQueryBoundP (lazyH S lf q T) p' 0
  unfold lazyH
  split
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_le (lf_draw_bound S hlf _)
      (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)

/-- One query to an oracle of the world, as the reduction answers it: a marked query only for
a hash function of the scheme. -/
theorem worldSim_bound {w : ℕ} (hlf : LfOK S p' lf w) (t : (World S).Domain) (T : RedTable S) :
    IsQueryBoundP ((worldSim S lf t).run T) p'
      (if isWorldSchemeHash S t = true then w else 0) := by
  rcases t with n0 | t | q
  · have e : (worldSim S lf (Sum.inl n0)).run T =
        lf _ (liftM (unifSpec.query n0) : SchemeComp S _) >>= fun u => pure (u, T) := rfl
    have h0 := hlf _ _ 0
      ((isQueryBoundP_query_iff (spec := unifSpec + S.roSpec) _ (.inl n0) 0).2
        fun h => absurd h Bool.false_ne_true)
    rw [Nat.mul_zero] at h0
    rw [e]
    exact isQueryBoundP_bind_le h0 (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by simp)
  · have e : (worldSim S lf (Sum.inr (Sum.inl t))).run T =
        lf _ (liftM (S.roSpec.query t) : SchemeComp S _) >>= fun u => pure (u, T) := rfl
    have h1 := hlf _ _ 1
      ((isQueryBoundP_query_iff (spec := unifSpec + S.roSpec) _ (.inr t) 1).2
        fun _ => Nat.one_pos)
    rw [Nat.mul_one] at h1
    rw [e]
    exact isQueryBoundP_bind_le h1 (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0)
      (by simp [isWorldSchemeHash])
  · exact (lazyH_bound S hlf q T).mono (Nat.zero_le _)

/-- **A program of the world, run by the reduction on its own table**, asks the marked queries
at most `w` times as often as the program asks the hash functions of the scheme. -/
theorem inW_bound {w : ℕ} (hlf : LfOK S p' lf w) {α : Type} (x : OracleComp (World S) α)
    {n : ℕ} (hx : IsQueryBoundP x (fun t => isWorldSchemeHash S t = true) n) (T : RedTable S) :
    IsQueryBoundP ((inW S lf x).run T) p' (w * n) := by
  unfold inW
  induction x using OracleComp.inductionOn generalizing n T with
  | pure a =>
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hx
    rw [simulateQ_run_query_bind]
    by_cases ht : isWorldSchemeHash S t = true
    · have hpos : 0 < n := hx.1.resolve_left fun hn => hn ht
      have hk : ∀ u, IsQueryBoundP (k u) (fun t => isWorldSchemeHash S t = true) (n - 1) :=
        fun u => by simpa [ht] using hx.2 u
      have hb := worldSim_bound S hlf t T
      rw [ite_eq_left ht] at hb
      have harith : w + w * (n - 1) ≤ w * n := by
        have : w * n = w * (n - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
        rw [this, Nat.mul_succ]
        omega
      exact isQueryBoundP_bind_le hb (fun y _ => ih y.1 (hk y.1) y.2) harith
    · have hk : ∀ u, IsQueryBoundP (k u) (fun t => isWorldSchemeHash S t = true) n :=
        fun u => by simpa [ht] using hx.2 u
      have hb := worldSim_bound S hlf t T
      rw [ite_eq_right ht] at hb
      exact isQueryBoundP_bind_le hb (fun y _ => ih y.1 (hk y.1) y.2) (by omega)

/-! ## One answer of the reduction, branch by branch -/

variable (p')

/-- **A branch of an answer of the reduction**: from every table it asks at most `cq` marked
queries, and what it returns satisfies `Inv`. -/
def StepOK {β : Type} (Inv : β → Prop) (B : StateT (RedTable S) (OracleComp spec') β)
    (cq : ℕ) : Prop :=
  ∀ T, IsQueryBoundP (B.run T) p' cq ∧ ∀ z ∈ support (B.run T), Inv z.1

variable {p'}

theorem stepOK_pure {β : Type} (Inv : β → Prop) (b : β) (hb : Inv b) (cq : ℕ) :
    StepOK S p' Inv (pure b : StateT (RedTable S) (OracleComp spec') β) cq := by
  intro T
  refine ⟨isQueryBoundP_pure _ _ _, fun z hz => ?_⟩
  change z ∈ support (pure (b, T) : OracleComp spec' (β × RedTable S)) at hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact hb

/-- A program followed by a branch, when the program asks at most `n` marked queries from
every table. -/
theorem stepOK_bind {β γ : Type} (Inv : β → Prop)
    (g : StateT (RedTable S) (OracleComp spec') γ)
    (f : γ → StateT (RedTable S) (OracleComp spec') β) (n cq k : ℕ)
    (hg : ∀ T, IsQueryBoundP (g.run T) p' n) (hf : ∀ b, StepOK S p' Inv (f b) cq)
    (hk : n + cq ≤ k) : StepOK S p' Inv (g >>= f) k := by
  intro T
  rw [StateT.run_bind]
  refine ⟨isQueryBoundP_bind_le (hg T) (fun w _ => (hf w.1 w.2).1) hk, fun z hz => ?_⟩
  obtain ⟨w, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  exact (hf w.1 w.2).2 z hz

/-- A program of the world followed by a branch: only what the program can return matters. -/
theorem stepOK_bind_inW {w : ℕ} (hlf : LfOK S p' lf w) {β γ : Type} (Inv : β → Prop)
    (x : OracleComp (World S) γ) (f : γ → StateT (RedTable S) (OracleComp spec') β)
    (n cq k : ℕ) (hx : IsQueryBoundP x (fun t => isWorldSchemeHash S t = true) n)
    (hf : ∀ b ∈ support x, StepOK S p' Inv (f b) cq) (hk : w * n + cq ≤ k) :
    StepOK S p' Inv (inW S lf x >>= f) k := by
  intro T
  rw [StateT.run_bind]
  have hmem : ∀ w ∈ support ((inW S lf x).run T), w.1 ∈ support x := fun w hw =>
    mem_support_of_mem_support_simulateQ_run (worldSim S lf) x T hw
  refine ⟨isQueryBoundP_bind_le (inW_bound S hlf x hx T)
    (fun w hw => (hf w.1 (hmem w hw) w.2).1) hk, fun z hz => ?_⟩
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  exact (hf w.1 (hmem w hw) w.2).2 z hz

/-- A draw, run by the reduction, asks no marked query. -/
theorem lift_draw_bound {w : ℕ} (hlf : LfOK S p' lf w) {α : Type} (x : ProbComp α)
    (T : RedTable S) :
    IsQueryBoundP ((StateT.lift (lf _ (liftM x)) :
      StateT (RedTable S) (OracleComp spec') α).run T) p' 0 := by
  change IsQueryBoundP (lf _ (liftM x) >>= fun a => pure (a, T)) p' 0
  exact isQueryBoundP_bind_le (lf_draw_bound S hlf x)
    (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)

end Handler

end Group101Proof
