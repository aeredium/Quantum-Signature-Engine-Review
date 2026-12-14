import Group101Proof.Proof.RedBudget
import Group101Proof.Proof.MeterFree

/-!
# The meters of the reduction are never reached

`Proof/Plan.md`, sections 7.4 (part f) and 10, step 2. Under `HashCostBound S c` and for an
adversary within its budgets:

* `red_runUntil_bound`: a run of the reduction that stops, followed by anything that stays
  within what the stop left, asks at most `qRO + nC * cerSchemeCost c + qS * attemptCost S c`
  marked queries and the potential it started from (`redTotal`).
* `red_runUntil_reach`: what a stop leaves: the potential of the state and the budgets of the
  program that goes on.
* `chooseRaw_bound`: the first stage without its meter asks the hash functions of the scheme
  at most `qRO + honestSchemeCost S c nC qS` times. `chooseRaw_reach`: every state it can
  leave is within the budgets (`RedReach`).
* `mainRaw_hash_bound`, `mainRaw_attempt_bound`: from such a state the second stage without
  its meters asks the hash functions of the scheme at most as often, and starts at most `qS`
  attempts with the signing oracle.
* `toIdeal_choose_eq`, `toIdeal_main_eq`: so the two stages of `toIdeal` are the programs
  without the meters (`meter_run'_of_bound`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- A bound on the marked queries of a program that starts with a query, split at that
query. -/
theorem bound_split {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (p : ι → Bool) (t : ι)
    (k : spec.Range t → OracleComp spec α) {n : ℕ}
    (h : IsQueryBoundP ((liftM (spec.query t) : OracleComp spec _) >>= k)
      (fun t => p t = true) n) :
    ∃ n', n' + (if p t = true then 1 else 0) = n ∧
      ∀ u, IsQueryBoundP (k u) (fun t => p t = true) n' := by
  rw [isQueryBoundP_query_bind_iff] at h
  by_cases hp : p t = true
  · have hpos : 0 < n := h.1.resolve_left (not_not.mpr hp)
    refine ⟨n - 1, ?_, fun u => by simpa [hp] using h.2 u⟩
    rw [ite_eq_left hp]
    omega
  · exact ⟨n, by rw [ite_eq_right hp]; rfl, fun u => by simpa [hp] using h.2 u⟩

variable (S : Scheme)

/-- **The budgets a stopped run of the reduction leaves**: when the run stopped at a query,
the program that goes on from there asks the hash functions of the scheme at most `qR` times,
starts at most `nC` ceremonies and at most `qS` signing attempts. -/
def StoppedBound3 {α : Type} : Stopped (World S + honestSpec S) α → ℕ → ℕ → ℕ → Prop
  | .inl _, _, _, _ => True
  | .inr ⟨t, k⟩, qR, nC, qS =>
    IsQueryBoundP ((liftM ((World S + honestSpec S).query t) :
        OracleComp (World S + honestSpec S) _) >>= k)
      (fun t => isSchemeHash S t = true) qR ∧
    IsQueryBoundP ((liftM ((World S + honestSpec S).query t) :
        OracleComp (World S + honestSpec S) _) >>= k)
      (fun t => isCeremonyStart S t = true) nC ∧
    IsQueryBoundP ((liftM ((World S + honestSpec S).query t) :
        OracleComp (World S + honestSpec S) _) >>= k)
      (fun t => isAttemptStart S t = true) qS

/-- What a run within the budgets `qR`, `nC`, `qS` from a state of potential `φ` may ask, with
the two weights of `redImpl_step_cost`. -/
def redTotal (c : HashCost) (w v qR nC qS φ : ℕ) : ℕ :=
  w * (qR + nC * cerSchemeCost c + qS * attemptCost S c + φ) + v * qS

section Handler

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {p' : ι' → Prop} [DecidablePred p']
  (lf : (α : Type) → SchemeComp S α → OracleComp spec' α)
  (fwd : (q : SignQuery S) → OracleComp spec' (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- The arithmetic of one step: what the step and the rest may ask is within what the whole
may ask. -/
theorem redTotal_step (c : HashCost) (w v cq φ φ' qR nC qS qR' nC' qS' : ℕ) (pR pC pS : Prop)
    [Decidable pR] [Decidable pC] [Decidable pS]
    (hle : cq + φ' ≤ φ + (if pR then 1 else 0) + (if pC then cerSchemeCost c else 0) +
      (if pS then attemptCost S c else 0))
    (hqR : qR' + (if pR then 1 else 0) = qR) (hnC : nC' + (if pC then 1 else 0) = nC)
    (hqS : qS' + (if pS then 1 else 0) = qS) :
    cq + (qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ') ≤
        qR + nC * cerSchemeCost c + qS * attemptCost S c + φ ∧
      w * cq + (if pS then v else 0) + redTotal S c w v qR' nC' qS' φ' ≤
        redTotal S c w v qR nC qS φ := by
  have hX : cq + (qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ') ≤
      qR + nC * cerSchemeCost c + qS * attemptCost S c + φ := by
    subst hqR hnC hqS
    split_ifs at hle ⊢ <;>
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero] <;> omega
  refine ⟨hX, ?_⟩
  have hV : (if pS then v else 0) + v * qS' = v * qS := by
    subst hqS
    split_ifs
    · rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    · simp
  have hW := Nat.mul_le_mul_left w hX
  rw [Nat.mul_add] at hW
  unfold redTotal
  omega

variable {lf}

/-- **The budget of a run of the reduction that stops.** A program within the budgets `qR`,
`nC`, `qS` is run by the reduction from a state of potential at most `φ` until a stated query;
a continuation `K` follows, which asks no more marked queries than what the stop left allows.
The whole asks at most `redTotal` marked queries. -/
theorem red_runUntil_bound {w v : ℕ} (hlf : LfOK S p' lf w)
    (hfwd : ∀ q, IsQueryBoundP (fwd q) p' (if q.startsAttempt = true then v else 0))
    {c : HashCost} (hc : HashCostBound S c) {α β : Type}
    (stop : (World S + honestSpec S).Domain → RedState S → Bool)
    (K : (Stopped (World S + honestSpec S) α × RedState S) × RedTable S → OracleComp spec' β)
    (hK : ∀ z (m qR nC qS φ : ℕ), RedInv S c z.1.2 φ → StoppedBound3 S z.1.1 qR nC qS →
      redTotal S c w v qR nC qS φ ≤ m → IsQueryBoundP (K z) p' m)
    (oa : OracleComp (World S + honestSpec S) α) {qR nC qS φ : ℕ}
    (hR : IsQueryBoundP oa (fun t => isSchemeHash S t = true) qR)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (hS : IsQueryBoundP oa (fun t => isAttemptStart S t = true) qS)
    (s : RedState S) (hI : RedInv S c s φ) (T : RedTable S) :
    IsQueryBoundP
      ((runUntil (redImpl S lf fwd h lpk lsk i rho th) stop oa s).run T >>= K) p'
      (redTotal S c w v qR nC qS φ) := by
  induction oa using OracleComp.inductionOn generalizing qR nC qS φ s T with
  | pure a =>
    rw [runUntil_pure]
    change IsQueryBoundP ((pure ((Sum.inl a, s), T) : OracleComp spec' _) >>= K) p' _
    rw [pure_bind]
    exact hK _ _ qR nC qS φ hI trivial le_rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind]
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs]
      change IsQueryBoundP ((pure ((Sum.inr ⟨t, k⟩, s), T) : OracleComp spec' _) >>= K) p' _
      rw [pure_bind]
      exact hK _ _ qR nC qS φ hI ⟨hR, hC, hS⟩ le_rfl
    · rw [ite_eq_right hs, StateT.run_bind, bind_assoc]
      obtain ⟨qR', hqR, hkR⟩ := bound_split (isSchemeHash S) t k hR
      obtain ⟨nC', hnC, hkC⟩ := bound_split (isCeremonyStart S) t k hC
      obtain ⟨qS', hqS, hkS⟩ := bound_split (isAttemptStart S) t k hS
      obtain ⟨cq, φ', hok, hle⟩ :=
        redImpl_step_cost S lf fwd h lpk lsk i rho th hlf hfwd hc t s φ hI
      exact isQueryBoundP_bind_le (hok T).1
        (fun y hy => ih y.1.1 (hkR _) (hkC _) (hkS _) y.1.2 ((hok T).2 y hy) y.2)
        (redTotal_step S c w v cq φ φ' qR nC qS qR' nC' qS' _ _ _ hle hqR hnC hqS).2

/-- **What a stop of the reduction leaves.** In every run that stops, the state has a
potential and the program that goes on has budgets which together are within those the run
started with; and the attempts it may still start are no more. -/
theorem red_runUntil_reach {w v : ℕ} (hlf : LfOK S p' lf w)
    (hfwd : ∀ q, IsQueryBoundP (fwd q) p' (if q.startsAttempt = true then v else 0))
    {c : HashCost} (hc : HashCostBound S c) {α : Type}
    (stop : (World S + honestSpec S).Domain → RedState S → Bool)
    (oa : OracleComp (World S + honestSpec S) α) {qR nC qS φ : ℕ}
    (hR : IsQueryBoundP oa (fun t => isSchemeHash S t = true) qR)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (hS : IsQueryBoundP oa (fun t => isAttemptStart S t = true) qS)
    (s : RedState S) (hI : RedInv S c s φ) (T : RedTable S) :
    ∀ z ∈ support ((runUntil (redImpl S lf fwd h lpk lsk i rho th) stop oa s).run T),
      ∃ qR' nC' qS' φ' : ℕ, RedInv S c z.1.2 φ' ∧ StoppedBound3 S z.1.1 qR' nC' qS' ∧
        qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ' ≤
          qR + nC * cerSchemeCost c + qS * attemptCost S c + φ ∧ qS' ≤ qS := by
  induction oa using OracleComp.inductionOn generalizing qR nC qS φ s T with
  | pure a =>
    intro z hz
    rw [runUntil_pure] at hz
    change z ∈ support (pure ((Sum.inl a, s), T) : OracleComp spec' _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨qR, nC, qS, φ, hI, trivial, le_rfl, le_rfl⟩
  | query_bind t k ih =>
    intro z hz
    rw [runUntil_query_bind] at hz
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs] at hz
      change z ∈ support (pure ((Sum.inr ⟨t, k⟩, s), T) : OracleComp spec' _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨qR, nC, qS, φ, hI, ⟨hR, hC, hS⟩, le_rfl, le_rfl⟩
    · rw [ite_eq_right hs, StateT.run_bind] at hz
      obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨qR', hqR, hkR⟩ := bound_split (isSchemeHash S) t k hR
      obtain ⟨nC', hnC, hkC⟩ := bound_split (isCeremonyStart S) t k hC
      obtain ⟨qS', hqS, hkS⟩ := bound_split (isAttemptStart S) t k hS
      obtain ⟨cq, φ', hok, hle⟩ :=
        redImpl_step_cost S lf fwd h lpk lsk i rho th hlf hfwd hc t s φ hI
      obtain ⟨a, b, d, e, h1, h2, h3, h4⟩ :=
        ih y.1.1 (hkR _) (hkC _) (hkS _) y.1.2 ((hok T).2 y hy) y.2 z hz
      have hX := (redTotal_step S c w v cq φ φ' qR nC qS qR' nC' qS' _ _ _ hle hqR hnC hqS).1
      exact ⟨a, b, d, e, h1, h2, by omega, by omega⟩

/-- **The budget of a run of the reduction to its end.** -/
theorem red_run_bound {w v : ℕ} (hlf : LfOK S p' lf w)
    (hfwd : ∀ q, IsQueryBoundP (fwd q) p' (if q.startsAttempt = true then v else 0))
    {c : HashCost} (hc : HashCostBound S c) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {qR nC qS φ : ℕ}
    (hR : IsQueryBoundP oa (fun t => isSchemeHash S t = true) qR)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (hS : IsQueryBoundP oa (fun t => isAttemptStart S t = true) qS)
    (s : RedState S) (hI : RedInv S c s φ) (T : RedTable S) :
    IsQueryBoundP (((simulateQ (redImpl S lf fwd h lpk lsk i rho th) oa).run s).run T) p'
      (redTotal S c w v qR nC qS φ) := by
  have key := red_runUntil_bound S fwd h lpk lsk i rho th hlf hfwd hc (fun _ _ => false)
    (fun z => pure z) (fun _ _ _ _ _ _ _ _ _ => isQueryBoundP_pure _ _ _) oa hR hC hS s hI T
  rw [bind_pure, runUntil_never, StateT.run_map, isQueryBoundP_map_iff] at key
  exact key

end Handler

/-! ## The first stage -/

/-- A computation of the scheme run as it is asks what it asks. -/
theorem lfOK_id :
    LfOK S (fun t => isChooseSchemeHash S t = true) (fun (α : Type) (x : SchemeComp S α) => x)
      1 := by
  intro α x n hx
  rwa [Nat.one_mul]

/-- **The first stage of the reduction, without its meter, is within the ceiling.** Under
the bounds on the hash queries of the scheme's algorithms, for an adversary within its
budgets, it asks the hash functions of the scheme at most `qRO + honestSchemeCost S c nC qS`
times. -/
theorem chooseRaw_bound {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) (rho : B32) :
    IsQueryBoundP (chooseRaw S A nC rho) (fun t => isChooseSchemeHash S t = true)
      (qRO + honestSchemeCost S c nC qS) := by
  unfold chooseRaw
  refine isQueryBoundP_bind_le (n := 0)
    (m := c.keygen + (qRO + nC * cerSchemeCost c + qS * attemptCost S c))
    ((isQueryBoundP_query_iff (spec := unifSpec + S.roSpec) _ (.inl (nC - 1)) 0).2
      fun h => absurd h Bool.false_ne_true) (fun i _ => ?_)
    (by unfold honestSchemeCost cerSchemeCost attemptCost; omega)
  refine isQueryBoundP_bind_le hc.keygen (fun kp _ => ?_) le_rfl
  refine (red_runUntil_bound S (w := 1) (v := 0) (fun q => pure q.refuse) A.honest kp.1 kp.2
    i.val rho none (lfOK_id S) (fun q => isQueryBoundP_pure _ _ _) hc (redStop S) _
    (fun _ _ _ _ _ _ _ _ _ => isQueryBoundP_pure _ _ _) (A.main kp.1) (hA kp.1).2.2.2
    (hA kp.1).2.1 (hA kp.1).2.2.1 _ (redInv_init S c) (RedTable.empty S)).mono ?_
  unfold redTotal
  omega

/-- **A state of the reduction between its two stages that is within the budgets**: the
potential of the state and the budgets of the program that goes on are together within those
of the adversary, and it may start at most `qS` attempts more. -/
def RedReach (c : HashCost) (nC qS qRO : ℕ) (st : RedSt S) : Prop :=
  ∃ qR' nC' qS' φ' : ℕ, RedInv S c st.rs φ' ∧ StoppedBound3 S st.stopped qR' nC' qS' ∧
    qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ' ≤
      qRO + nC * cerSchemeCost c + qS * attemptCost S c ∧ qS' ≤ qS

/-- **Every state the first stage can leave is within the budgets.** -/
theorem chooseRaw_reach {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) (rho : B32) :
    ∀ z ∈ support (chooseRaw S A nC rho), RedReach S c nC qS qRO z.2 := by
  intro z hz
  unfold chooseRaw at hz
  obtain ⟨i, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨kp, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  obtain ⟨a, b, d, e, h1, h2, h3, h4⟩ :=
    red_runUntil_reach S (w := 1) (v := 0) (fun q => pure q.refuse) A.honest kp.1 kp.2
      i.val rho none (lfOK_id S) (fun q => isQueryBoundP_pure _ _ _) hc (redStop S)
      (A.main kp.1) (hA kp.1).2.2.2 (hA kp.1).2.1 (hA kp.1).2.2.1 _ (redInv_init S c)
      (RedTable.empty S) y hy
  exact ⟨a, b, d, e, h1, h2, by omega, h4⟩

/-! ## The second stage -/

/-- A computation of the scheme, run in the second stage, asks the hash functions of the
scheme as often as it does. -/
theorem lfOK_ideal_hash :
    LfOK S (fun t => isIdealSchemeHash S t = true)
      (fun (α : Type) (x : SchemeComp S α) => (liftM x : OracleComp (IdealSpec S) α)) 1 := by
  intro α x n hx
  rw [Nat.one_mul]
  change IsQueryBoundP (liftComp x (IdealSpec S)) _ _
  rw [liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ (hx.of_imp ?_)
  rintro (n | t) h
  · exact absurd h Bool.false_ne_true
  · rfl

/-- A computation of the scheme, run in the second stage, starts no attempt. -/
theorem lfOK_ideal_attempt :
    LfOK S (fun t => isIdealAttemptStart S t = true)
      (fun (α : Type) (x : SchemeComp S α) => (liftM x : OracleComp (IdealSpec S) α)) 0 := by
  intro α x n _
  rw [Nat.zero_mul]
  change IsQueryBoundP (liftComp x (IdealSpec S)) _ _
  rw [liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro (n | t) h <;> exact Bool.false_ne_true h

/-- **The second stage, without its meters, is within the ceiling of the hash queries**, from
every state within the budgets. -/
theorem mainRaw_hash_bound {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {nC qS qRO : ℕ} (st : RedSt S) (hst : RedReach S c nC qS qRO st) (th : S.Rk) :
    IsQueryBoundP (mainRaw S A st th) (fun t => isIdealSchemeHash S t = true)
      (qRO + honestSchemeCost S c nC qS) := by
  obtain ⟨qR', nC', qS', φ', hI, hSB, hsum, -⟩ := hst
  have harith : 1 * (qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ') + 0 * qS' ≤
      qRO + honestSchemeCost S c nC qS := by
    unfold honestSchemeCost
    unfold cerSchemeCost attemptCost at hsum ⊢
    omega
  unfold mainRaw
  split
  · exact isQueryBoundP_pure _ _ _
  · rename_i t k heq
    rw [heq] at hSB
    refine isQueryBoundP_bind_le (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _) le_rfl
    refine (red_run_bound S (w := 1) (v := 0) _ A.honest st.lpk st.lsk st.i st.rho (some th)
      (lfOK_ideal_hash S) (fun q => ?_) hc _ hSB.1 hSB.2.1 hSB.2.2 st.rs hI st.tbl).mono harith
    rw [ite_self]
    exact (isQueryBoundP_query_iff (spec := IdealSpec S) _ (.inr q) 0).2
      fun h => absurd h Bool.false_ne_true

/-- **The second stage, without its meters, starts at most `qS` attempts with the signing
oracle**, from every state within the budgets. -/
theorem mainRaw_attempt_bound {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {nC qS qRO : ℕ} (st : RedSt S) (hst : RedReach S c nC qS qRO st) (th : S.Rk) :
    IsQueryBoundP (mainRaw S A st th) (fun t => isIdealAttemptStart S t = true) qS := by
  obtain ⟨qR', nC', qS', φ', hI, hSB, -, hqS⟩ := hst
  have harith : 0 * (qR' + nC' * cerSchemeCost c + qS' * attemptCost S c + φ') + 1 * qS' ≤
      qS := by
    omega
  unfold mainRaw
  split
  · exact isQueryBoundP_pure _ _ _
  · rename_i t k heq
    rw [heq] at hSB
    refine isQueryBoundP_bind_le (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _) le_rfl
    refine (red_run_bound S (w := 0) (v := 1) _ A.honest st.lpk st.lsk st.i st.rho (some th)
      (lfOK_ideal_attempt S) (fun q => ?_) hc _ hSB.1 hSB.2.1 hSB.2.2 st.rs hI st.tbl).mono harith
    refine (isQueryBoundP_query_iff (spec := IdealSpec S) _ (.inr q) _).2 fun hq => ?_
    have hq' : q.startsAttempt = true := hq
    rw [ite_eq_left hq']
    exact Nat.one_pos

/-! ## The stages of the reduction are the stages without the meters -/

/-- **The first stage of the reduction is its first stage without the meter.** -/
theorem toIdeal_choose_eq {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) (rho : B32) :
    (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A).choose rho =
      chooseRaw S A nC rho :=
  meter_run'_of_bound _ _ _ _ (chooseRaw_bound S hc A hA rho)

/-- **The second stage of the reduction is its second stage without the meters**, from every
state within the budgets, so from every state the first stage can leave. -/
theorem toIdeal_main_eq {c : HashCost} (hc : HashCostBound S c) (A : Adversary S)
    {nC qS qRO : ℕ} (st : RedSt S) (hst : RedReach S c nC qS qRO st) (th : S.Rk) (pk : S.PK) :
    (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A).main st th pk =
      mainRaw S A st th := by
  change (simulateQ (meter (isIdealAttemptStart S) qS (idealStartAlt S))
    ((simulateQ (meter (isIdealSchemeHash S) _ (idealHashAlt S)) (mainRaw S A st th)).run'
      0)).run' 0 = _
  rw [meter_run'_of_bound _ _ _ _ (mainRaw_hash_bound S hc A st hst th),
    meter_run'_of_bound _ _ _ _ (mainRaw_attempt_bound S hc A st hst th)]

end Group101Proof
