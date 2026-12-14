import Group101Proof.Proof.LogTable

/-!
# The budget of a run of the game with the list that stops

`Proof/Plan.md`, section 8, finding F9, and section 9. `honest_runUntil_hash_bound` is proven
for the honest party alone. The stages of the hops are runs of the game with the list that
stop at a query stated on the list and the counts, so the budget is proven again for that
handler.

* `logW_run_bound`: writing the queries to the list asks nothing more.
* `realImpl_step_cost`: one step of the honest party costs no more queries to `H` than the
  potential it releases, one more for a query of the adversary to `H` and 16 more for a start
  query.
* `log_runUntil_hash_bound`: `honest_runUntil_hash_bound` for the game with the list, for a
  rule for stopping that may read the whole state.
* `log_runUntil_alone`: the case with nothing after the stop.
* `logForgery_hash_bound`: the check of the forgery, with the list.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **Writing the queries to the list asks nothing more.** -/
theorem logW_run_bound (h : Party) {α : Type} (x : OracleComp (World S) α)
    (p : (World S).Domain → Prop) [DecidablePred p] {n : ℕ} (hx : IsQueryBoundP x p n)
    (l : HLog S) : IsQueryBoundP ((simulateQ (logW S h) x).run l) p n := by
  induction x using OracleComp.inductionOn generalizing n l with
  | pure a =>
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hx
    rw [simulateQ_run_query_bind, logW_apply, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨hx.1, fun u => ?_⟩
    rw [pure_bind]
    exact ih u (hx.2 u) _

/-- **One step of the honest party and the potential.** From a state of potential at most `φ`,
the answer to a query makes at most `c` queries to `H` and leaves a state of potential at most
`φ'`, with `c + φ'` at most `φ`, one more when the query is a query to `H`, and 16 more when
it is a start query. -/
theorem realImpl_step_cost (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (st : HonestState S) (φ : ℕ)
    (hφ : cerPotential S st.cer ≤ φ) :
    ∃ c φ' : ℕ,
      IsQueryBoundP ((realImpl S h lpk lsk t).run st)
        (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) c ∧
      (∀ x ∈ support ((realImpl S h lpk lsk t).run st), cerPotential S x.2.cer ≤ φ') ∧
      c + φ' ≤ φ + (if isCeremonyHash S t = true then 1 else 0) +
        (if isCeremonyStart S t = true then 16 else 0) := by
  rcases t with w | q | ⟨n, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w)).run st =
        (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    refine ⟨if isCeremonyHash S (Sum.inl w) = true then 1 else 0, φ, ?_, ?_,
      Nat.le_add_right_of_le (le_of_eq (Nat.add_comm _ _))⟩
    · rw [e, isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun u => isQueryBoundP_pure _ _ _⟩
      rcases w with i | t | hq
      · exact Or.inl Bool.false_ne_true
      · exact Or.inl Bool.false_ne_true
      · exact Or.inr Nat.one_pos
    · intro x hx
      rw [e] at hx
      obtain ⟨u, -, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
      rw [support_pure, Set.mem_singleton_iff] at hx
      rw [hx]
      exact hφ
  · obtain ⟨cq, r, hc, hr, hcr⟩ := cerStep_hash_cost S h lpk lsk q (st.cer q.handle)
    have hrem : cerRemaining S (st.cer q.handle) ≤ φ := by
      have := (cerRemaining_le_potential S st.cer q.handle).trans hφ
      exact_mod_cast this
    refine ⟨cq, φ + r - cerRemaining S (st.cer q.handle), ?_, ?_, ?_⟩
    · rw [realImpl_apply_cer]
      exact isQueryBoundP_bind_le hc (fun ac _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
    · intro x hx
      rw [realImpl_apply_cer] at hx
      obtain ⟨ac, hac, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
      erw [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact cerPotential_update_le S st.cer q.handle ac.2 hφ (hr ac hac)
    · have hch : cerCharge S q =
          if isCeremonyStart S (Sum.inr (Sum.inl q)) = true then 16 else 0 := by
        cases q <;> rfl
      rw [show (if isCeremonyHash S (Sum.inr (Sum.inl q)) = true then 1 else 0) = 0 from rfl,
        ← hch]
      omega
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n, q)))).run st = signStep S h n q st :=
      rfl
    refine ⟨0, φ, ?_, ?_, by
      rw [Nat.zero_add]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)⟩
    · rw [e]
      exact signStep_hash_bound S h n q st
    · intro x hx
      rw [e] at hx
      rw [signStep_cer S h n q st hx]
      exact hφ

/-- **The budget of a run of the game with the list that stops.** A program with at most `qH`
queries to `H` and at most `nC` start queries is run against the honest party with the list,
from a state of potential at most `φ`, until a query stated on the whole state. A continuation
`K` follows, which asks `H` no more than the potential of the state and the budgets the stop
left allow. The whole makes at most `qH + 16 * nC + φ` queries to `H`. -/
theorem log_runUntil_hash_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α β : Type}
    (stop : (World S + honestSpec S).Domain → LogState S → Bool)
    (K : Stopped (World S + honestSpec S) α × LogState S → OracleComp (World S) β)
    (hK : ∀ z (m qH' nC' φ' : ℕ), cerPotential S z.2.hon.cer ≤ φ' →
      StoppedBound S z.1 qH' nC' → qH' + 16 * nC' + φ' ≤ m →
      IsQueryBoundP (K z) (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (oa : OracleComp (World S + honestSpec S) α) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : LogState S) (hφ : cerPotential S s.hon.cer ≤ φ) :
    IsQueryBoundP (runUntil (logImpl S h lpk lsk) stop oa s >>= K)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  induction oa using OracleComp.inductionOn generalizing qH nC φ s with
  | pure a =>
    rw [runUntil_pure, pure_bind]
    exact hK (Sum.inl a, s) _ qH nC φ hφ trivial le_rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind]
    by_cases hs : stop t s = true
    · rw [ite_eq_left hs, pure_bind]
      exact hK (Sum.inr ⟨t, k⟩, s) _ qH nC φ hφ ⟨hH, hC⟩ le_rfl
    · rw [ite_eq_right hs, bind_assoc, logImpl_apply, bind_assoc]
      rw [isQueryBoundP_query_bind_iff] at hH hC
      obtain ⟨qH', hqH, hkH⟩ : ∃ qH', qH' + (if isCeremonyHash S t = true then 1 else 0) = qH ∧
          ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH' := by
        by_cases hp : isCeremonyHash S t = true
        · have hpos : 0 < qH := hH.1.resolve_left (not_not.mpr hp)
          refine ⟨qH - 1, ?_, fun u => by simpa [hp] using hH.2 u⟩
          rw [ite_eq_left hp]
          omega
        · exact ⟨qH, by rw [ite_eq_right hp]; rfl, fun u => by simpa [hp] using hH.2 u⟩
      obtain ⟨nC', hnC, hkC⟩ : ∃ nC', nC' + (if isCeremonyStart S t = true then 1 else 0) = nC ∧
          ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC' := by
        by_cases hp : isCeremonyStart S t = true
        · have hpos : 0 < nC := hC.1.resolve_left (not_not.mpr hp)
          refine ⟨nC - 1, ?_, fun u => by simpa [hp] using hC.2 u⟩
          rw [ite_eq_left hp]
          omega
        · exact ⟨nC, by rw [ite_eq_right hp]; rfl, fun u => by simpa [hp] using hC.2 u⟩
      obtain ⟨c, φ', hc, hsup, hle⟩ := realImpl_step_cost S h lpk lsk t s.hon φ hφ
      have h16 : (if isCeremonyStart S t = true then 16 else 0) =
          16 * (if isCeremonyStart S t = true then 1 else 0) := by
        split_ifs <;> rfl
      refine isQueryBoundP_bind_le (logW_run_bound S h _ _ hc s.log) (fun w hw => ?_)
        (m := qH' + 16 * nC' + φ') (by rw [h16] at hle; omega)
      rw [pure_bind]
      refine ih w.1.1 (hkH w.1.1) (hkC w.1.1) _ ?_
      rw [logAfter_hon]
      exact hsup w.1 (mem_support_of_mem_support_simulateQ_run _ _ s.log hw)

/-- **The stopped run of the game with the list, alone, is within the budget of the game.** -/
theorem log_runUntil_alone (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (stop : (World S + honestSpec S).Domain → LogState S → Bool)
    (oa : OracleComp (World S + honestSpec S) α) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : LogState S) (hφ : cerPotential S s.hon.cer ≤ φ) :
    IsQueryBoundP (runUntil (logImpl S h lpk lsk) stop oa s)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  have key := log_runUntil_hash_bound S h lpk lsk stop (fun z => pure z)
    (fun z m _ _ _ _ _ _ => isQueryBoundP_pure _ _ _) oa hH hC s hφ
  rwa [bind_pure] at key

/-- **The check of the forgery, with the list**, asks `H` no more than the potential of the
final state. -/
theorem logForgery_hash_bound (h : Party) (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx)
    (sig : S.Sig) (l : HLog S) (m : ℕ) (hm : cerPotential S st.cer ≤ m) :
    IsQueryBoundP ((simulateQ (logW S h) (isForgery S st n msg ctx sig)).run l)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m :=
  logW_run_bound S h _ _ (isForgery_hash_bound S st n msg ctx sig m hm) l

end Group101Proof
