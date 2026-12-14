import Group101Proof.Proof.Differences

/-!
# What the honest party's own operations cost in queries to the hash functions of the scheme

`Proof/Plan.md`, sections 7.4 (part f) and 10, step 2. The reduction runs the honest party's
operations itself and passes their queries to the hash functions of the scheme through a
meter. To show that the meter is never reached, each operation is given a cost under
`HashCostBound`, and each open ceremony and each open signing attempt a number of queries it
may still cost, in the manner of `Proof/Budget.lean`.

* `allParties_bound`, `finMapM_bound`, `firstSomeM_bound`: the three ways the statement
  repeats an operation, for any oracles and any marked queries.
* `signRound1_bound`, `signRound3_bound`, `combineGated_bound`: the rounds of signing.
* `sessRem`: what a signing session may still cost; `signImpl_cost`: a signing query costs no
  more than the session releases, and `attemptCost` more when it starts an attempt.
* `cerSchemeRem`: what a ceremony may still cost; `cerStep_scheme_cost`: a ceremony query
  costs no more than the ceremony releases, and `cerSchemeCost` more when it is a start query.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} (p : ι → Prop) [DecidablePred p]

/-- A check run for the three parties costs three times what it costs for one. -/
theorem allParties_bound (f : Party → OracleComp spec Bool) (c : ℕ)
    (hf : ∀ j, IsQueryBoundP (f j) p c) : IsQueryBoundP (allParties f) p (3 * c) := by
  unfold allParties
  refine isQueryBoundP_bind_le (hf 0) (fun _ _ => ?_) (m := 2 * c) (by omega)
  refine isQueryBoundP_bind_le (hf 1) (fun _ _ => ?_) (m := c) (by omega)
  refine isQueryBoundP_bind_le (hf 2) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- An operation run for every index below `n` costs `n` times what it costs for one. -/
theorem finMapM_bound {α : Type} (c : ℕ) : ∀ (n : ℕ) (f : Fin n → OracleComp spec α),
    (∀ i, IsQueryBoundP (f i) p c) → IsQueryBoundP (finMapM n f) p (n * c)
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, f, hf => by
    rw [finMapM]
    refine isQueryBoundP_bind_le (hf 0) (fun a _ => ?_) (m := n * c)
      (le_of_eq (by rw [Nat.succ_mul, Nat.add_comm]))
    refine isQueryBoundP_bind_le (finMapM_bound c n _ fun i => hf i.succ) (fun r _ => ?_)
      (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _

/-- An operation run for the indices below `n` until one gives a result costs at most `n`
times what it costs for one. -/
theorem firstSomeM_bound {α : Type} (c : ℕ) :
    ∀ (n : ℕ) (f : Fin n → OracleComp spec (Option α)),
    (∀ i, IsQueryBoundP (f i) p c) → IsQueryBoundP (firstSomeM n f) p (n * c)
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, f, hf => by
    rw [firstSomeM]
    refine isQueryBoundP_bind_le (hf 0) (fun o _ => ?_) (m := n * c)
      (le_of_eq (by rw [Nat.succ_mul, Nat.add_comm]))
    cases o with
    | some a => exact isQueryBoundP_pure _ _ _
    | none => exact firstSomeM_bound c n _ fun i => hf i.succ

/-- What a program that ends by applying a function returns. -/
theorem mem_support_bind_pure' {α β : Type} (x : OracleComp spec α) (f : α → β) (out : β)
    (h : out ∈ support (x >>= fun a => pure (f a))) : ∃ a ∈ support x, out = f a := by
  obtain ⟨a, ha, h⟩ := (mem_support_bind_iff _ _ _).mp h
  rw [support_pure, Set.mem_singleton_iff] at h
  exact ⟨a, ha, h⟩

/-- What a program that returns a value returns. -/
theorem eq_of_mem_support_pure {β : Type} (x out : β)
    (h : out ∈ support (pure x : OracleComp spec β)) : out = x := by
  rwa [support_pure, Set.mem_singleton_iff] at h

end Generic

variable (S : Scheme)

/-! ## The rounds of signing -/

/-- Signing round 1: one commitment hash. -/
theorem signRound1_bound {c : HashCost} (hc : HashCostBound S c) (key : SigningKey S)
    (i : Party) :
    IsQueryBoundP (signRound1 S key i) (fun t => isChooseSchemeHash S t = true)
      c.hashCommit := by
  unfold signRound1
  refine isQueryBoundP_bind_le (n := 0) (m := c.hashCommit) ?_ (fun mask _ => ?_) (by omega)
  · have key := finMapM_bound (fun t => isChooseSchemeHash S t = true) 0 S.slots
      (fun _ => (liftM S.sampleMask : SchemeComp S S.Mask)) (fun _ => liftP_choose_bound S _)
    rwa [Nat.mul_zero] at key
  · exact isQueryBoundP_bind_le (hc.hashCommit _ _ _) (fun _ _ => isQueryBoundP_pure _ _ _)
      (m := 0) (by omega)

/-- The check of signing round 3: three commitment hashes. -/
theorem commitmentsOpen_bound {c : HashCost} (hc : HashCostBound S c) (key : SigningKey S)
    (cmt : Party → B32) (w : Party → Slot S → S.Rk) :
    IsQueryBoundP (commitmentsOpen S key cmt w) (fun t => isChooseSchemeHash S t = true)
      (3 * c.hashCommit) := by
  unfold commitmentsOpen
  refine allParties_bound _ _ _ fun j => ?_
  exact isQueryBoundP_bind_le (hc.hashCommit _ _ _) (fun _ _ => isQueryBoundP_pure _ _ _)
    (m := 0) (by omega)

/-- Signing round 3: three commitment hashes and one challenge for each slot. -/
theorem signRound3_bound {c : HashCost} (hc : HashCostBound S c) (key : SigningKey S)
    (msg : S.Msg) (ctx : S.Ctx) (mask : Slot S → S.Mask) (cmt : Party → B32)
    (w : Party → Slot S → S.Rk) :
    IsQueryBoundP (signRound3 S key msg ctx mask cmt w)
      (fun t => isChooseSchemeHash S t = true) (3 * c.hashCommit + S.slots * c.challenge) := by
  unfold signRound3
  refine isQueryBoundP_bind_le (commitmentsOpen_bound S hc key cmt w) (fun b _ => ?_)
    (m := S.slots * c.challenge) (by omega)
  split
  · refine isQueryBoundP_bind_le (n := S.slots * c.challenge) (m := 0)
      (finMapM_bound _ c.challenge S.slots _ fun s => ?_)
      (fun _ _ => isQueryBoundP_pure _ _ _) (by omega)
    exact isQueryBoundP_bind_le (hc.challenge _ _ _ _) (fun _ _ => liftP_choose_bound S _)
      (m := 0) (by omega)
  · exact isQueryBoundP_pure _ _ _

/-- Combination through the gate: for each slot one combination and one pass through the
gate. -/
theorem combineGated_bound {c : HashCost} (hc : HashCostBound S c) (pk : S.PK) (msg : S.Msg)
    (ctx : S.Ctx) (w : Party → Slot S → S.Rk) (z : Party → Slot S → Option S.Resp) :
    IsQueryBoundP (combineGated S pk msg ctx w z) (fun t => isChooseSchemeHash S t = true)
      (S.slots * (c.combine + c.gate)) := by
  unfold combineGated
  refine firstSomeM_bound _ (c.combine + c.gate) S.slots _ fun s => ?_
  split
  · refine isQueryBoundP_bind_le (hc.combine _ _ _ _ _) (fun o _ => ?_) (m := c.gate)
      (by omega)
    cases o with
    | none => exact isQueryBoundP_pure _ _ _
    | some sig =>
      refine isQueryBoundP_bind_le (hc.gate _ _ _ _) (fun b _ => ?_) (m := 0) (by omega)
      split <;> exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-! ## What a signing session may still cost -/

/-- What an attempt may still cost, from where it stands: the check of round 3 with the
challenges, and the combination with the gate. -/
def attRem (c : HashCost) : AttemptState S → ℕ
  | .committed _ => 3 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)
  | .revealed .. => 3 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)
  | .responded .. => S.slots * (c.combine + c.gate)
  | .closed => 0

/-- What a session may still cost: what its current attempt may. -/
def sessRem (c : HashCost) : Option (Session S) → ℕ
  | none => 0
  | some sess => attRem S c sess.state

/-- What one signing attempt costs in all: four commitment hashes and, for each slot, one
challenge, one combination and one pass through the gate. -/
def attemptCost (c : HashCost) : ℕ :=
  4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)

/-- The session a signing query belongs to. -/
def SignQuery.sid : SignQuery S → B32
  | .start sid .. => sid
  | .next sid => sid
  | .round2 sid _ => sid
  | .round3 sid _ => sid
  | .finish sid _ => sid

/-- **A signing query costs no more than its session releases**, and `attemptCost` more when
it starts an attempt. Only the session of the query changes. -/
theorem signImpl_cost {c : HashCost} (hc : HashCostBound S c) (i : Party) (key : SigningKey S)
    (q : SignQuery S) (st : SignState S) :
    ∃ cq r : ℕ,
      IsQueryBoundP ((signImpl S i key q).run st) (fun t => isChooseSchemeHash S t = true) cq ∧
      (∀ out ∈ support ((signImpl S i key q).run st), ∃ o' : Option (Session S),
        out.2.sessions = Function.update st.sessions (SignQuery.sid S q) o' ∧
          sessRem S c o' ≤ r) ∧
      cq + r ≤ sessRem S c (st.sessions (SignQuery.sid S q)) +
        (if q.startsAttempt = true then attemptCost S c else 0) := by
  -- a query that is refused: nothing is asked, and nothing changes
  have refuse : ∀ (a : SignQuery.Out S q),
      (signImpl S i key q).run st = pure (a, st) →
      ∃ cq r : ℕ,
        IsQueryBoundP ((signImpl S i key q).run st)
          (fun t => isChooseSchemeHash S t = true) cq ∧
        (∀ out ∈ support ((signImpl S i key q).run st), ∃ o' : Option (Session S),
          out.2.sessions = Function.update st.sessions (SignQuery.sid S q) o' ∧
            sessRem S c o' ≤ r) ∧
        cq + r ≤ sessRem S c (st.sessions (SignQuery.sid S q)) +
          (if q.startsAttempt = true then attemptCost S c else 0) := by
    intro a e
    refine ⟨0, sessRem S c (st.sessions (SignQuery.sid S q)), ?_, ?_, by omega⟩
    · rw [e]
      exact isQueryBoundP_pure _ _ _
    · intro out hout
      rw [e] at hout
      rw [eq_of_mem_support_pure _ _ hout]
      exact ⟨_, (Function.update_eq_self _ _).symm, le_rfl⟩
  rcases q with ⟨sid, msg, ctx⟩ | sid | ⟨sid, cmt⟩ | ⟨sid, w⟩ | ⟨sid, z⟩
  · -- start
    rcases hs : st.sessions sid with _ | sess
    · have e : (signImpl S i key (.start sid msg ctx)).run st =
          signRound1 S key i >>= fun r1 => pure (some r1.cmt,
            ({ sessions := Function.update st.sessions sid (some ⟨msg, ctx, 1, .committed r1⟩),
               signed := (msg, ctx) :: st.signed } : SignState S)) := by
        change (match st.sessions sid with
          | some _ => _
          | none => _) = _
        rw [hs]
        rfl
      refine ⟨c.hashCommit, 3 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate),
        ?_, ?_, ?_⟩
      · rw [e]
        exact isQueryBoundP_bind_le (signRound1_bound S hc key i)
          (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
      · intro out hout
        rw [e] at hout
        obtain ⟨r1, -, rfl⟩ := mem_support_bind_pure' _ _ _ hout
        exact ⟨_, rfl, le_rfl⟩
      · change _ ≤ sessRem S c (st.sessions sid) + attemptCost S c
        unfold attemptCost
        omega
    · refine refuse none ?_
      change (match st.sessions sid with
        | some _ => _
        | none => _) = _
      rw [hs]
      rfl
  · -- next
    rcases hs : st.sessions sid with _ | sess
    · refine refuse none ?_
      change (match st.sessions sid with
        | none => _
        | some sess => _) = _
      rw [hs]
      rfl
    · by_cases hlt : sess.attempt < S.maxAttempts
      · have e : (signImpl S i key (.next sid)).run st =
            signRound1 S key i >>= fun r1 => pure (some r1.cmt,
              ({ st with sessions := Function.update st.sessions sid <|
                (some { sess with attempt := sess.attempt + 1, state := .committed r1 }) } :
                SignState S)) := by
          change (match st.sessions sid with
            | none => _
            | some sess => _) = _
          rw [hs]
          exact ite_eq_left hlt
        refine ⟨c.hashCommit, 3 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate),
          ?_, ?_, ?_⟩
        · rw [e]
          exact isQueryBoundP_bind_le (signRound1_bound S hc key i)
            (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
        · intro out hout
          rw [e] at hout
          obtain ⟨r1, -, rfl⟩ := mem_support_bind_pure' _ _ _ hout
          exact ⟨_, rfl, le_rfl⟩
        · change _ ≤ sessRem S c (st.sessions sid) + attemptCost S c
          unfold attemptCost
          omega
      · have e : (signImpl S i key (.next sid)).run st =
            pure (none, ({ st with sessions := Function.update st.sessions sid <|
              (some { sess with state := .closed }) } : SignState S)) := by
          change (match st.sessions sid with
            | none => _
            | some sess => _) = _
          rw [hs]
          exact ite_eq_right hlt
        refine ⟨0, 0, ?_, ?_, by omega⟩
        · rw [e]
          exact isQueryBoundP_pure _ _ _
        · intro out hout
          rw [e] at hout
          rw [eq_of_mem_support_pure _ _ hout]
          exact ⟨_, rfl, le_rfl⟩
  · -- round 2
    rcases hs : st.sessions sid with _ | ⟨msg, ctx, n, r1 | ⟨r1, cmt'⟩ | ⟨w', zOwn⟩ | _⟩
    case round2.some.committed =>
      have e : (signImpl S i key (.round2 sid cmt)).run st =
          pure (some r1.w, ({ st with sessions := Function.update st.sessions sid <|
            (some ⟨msg, ctx, n, .revealed r1 (Function.update cmt i r1.cmt)⟩) } :
            SignState S)) := by
        change (match st.sessions sid with
          | some ⟨msg, ctx, n, .committed r1⟩ => _
          | _ => _) = _
        rw [hs]
        rfl
      refine ⟨0, 3 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate), ?_, ?_, ?_⟩
      · rw [e]
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        rw [e] at hout
        rw [eq_of_mem_support_pure _ _ hout]
        exact ⟨_, rfl, le_rfl⟩
      · simp [sessRem, attRem, SignQuery.sid, hs]
    all_goals
      refine refuse none ?_
      change (match st.sessions sid with
        | some ⟨msg, ctx, n, .committed r1⟩ => _
        | _ => _) = _
      rw [hs]
      rfl
  · -- round 3
    rcases hs : st.sessions sid with _ | ⟨msg, ctx, n, r1 | ⟨r1, cmt'⟩ | ⟨w', zOwn⟩ | _⟩
    case round3.some.revealed =>
      have e : (signImpl S i key (.round3 sid w)).run st =
          signRound3 S key msg ctx r1.mask cmt' (Function.update w i r1.w) >>= fun z =>
            pure (z, ({ st with sessions := Function.update st.sessions sid <|
              (some ⟨msg, ctx, n,
                (match z with
                  | some zs => AttemptState.responded (Function.update w i r1.w) zs
                  | none => AttemptState.closed)⟩) } : SignState S)) := by
        change (match st.sessions sid with
          | some ⟨msg, ctx, n, .revealed r1 cmt⟩ => _
          | _ => _) = _
        rw [hs]
        rfl
      refine ⟨3 * c.hashCommit + S.slots * c.challenge, S.slots * (c.combine + c.gate),
        ?_, ?_, ?_⟩
      · rw [e]
        exact isQueryBoundP_bind_le (signRound3_bound S hc key msg ctx _ _ _)
          (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
      · intro out hout
        rw [e] at hout
        obtain ⟨z, -, rfl⟩ := mem_support_bind_pure' _ _ _ hout
        refine ⟨_, rfl, ?_⟩
        cases z <;> simp [sessRem, attRem]
      · simp only [sessRem, attRem, SignQuery.sid, hs, SignQuery.startsAttempt]
        rw [show c.challenge + c.combine + c.gate = c.challenge + (c.combine + c.gate) by omega,
          Nat.mul_add]
        simp [Nat.mul_add, Nat.add_assoc]
    all_goals
      refine refuse none ?_
      change (match st.sessions sid with
        | some ⟨msg, ctx, n, .revealed r1 cmt⟩ => _
        | _ => _) = _
      rw [hs]
      rfl
  · -- finish
    rcases hs : st.sessions sid with _ | ⟨msg, ctx, n, r1 | ⟨r1, cmt'⟩ | ⟨w', zOwn⟩ | _⟩
    case finish.some.responded =>
      have e : (signImpl S i key (.finish sid z)).run st =
          combineGated S key.pk msg ctx w' (Function.update z i zOwn) >>= fun sig =>
            pure (sig, ({ st with sessions := Function.update st.sessions sid <|
              (some ⟨msg, ctx, n, .closed⟩) } : SignState S)) := by
        change (match st.sessions sid with
          | some ⟨msg, ctx, n, .responded w zOwn⟩ => _
          | _ => _) = _
        rw [hs]
        rfl
      refine ⟨S.slots * (c.combine + c.gate), 0, ?_, ?_, ?_⟩
      · rw [e]
        exact isQueryBoundP_bind_le (combineGated_bound S hc _ _ _ _ _)
          (fun _ _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
      · intro out hout
        rw [e] at hout
        obtain ⟨sig, -, rfl⟩ := mem_support_bind_pure' _ _ _ hout
        exact ⟨_, rfl, le_rfl⟩
      · simp [sessRem, attRem, SignQuery.sid, hs]
    all_goals
      refine refuse none ?_
      change (match st.sessions sid with
        | some ⟨msg, ctx, n, .responded w zOwn⟩ => _
        | _ => _) = _
      rw [hs]
      rfl

end Group101Proof
