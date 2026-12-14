import Group101Proof.Proof.Cut

/-!
# The budget of a run that stops

`Proof/Plan.md`, section 6.3, "The budgets of the parts". The lemmas about hiding ask for a
bound on the queries to `H` of the stages of a game, and a stage of the game is a run of the
adversary against the honest party that stops at a stated query (`runUntil`).

`honest_runUntil_hash_bound` is `honest_run_hash_bound` for such a run. What follows the stop
is given what the stop left: the potential of the honest party's state, and, when the run
stopped at a query, the budgets of the program that goes on from there (`StoppedBound`). If
what follows asks `H` no more than those allow, the whole asks `H` at most `qH + 16 * nC + φ`
times. So the budget of the game is spent once, however the run is cut into stages, and the
stages together stay within `Q`: this is the one budget that `deferred_hiding_joint` asks for.

`honest_runUntil_alone` is the case with nothing after the stop.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The budgets a stopped run leaves**: when the run stopped at a query, the program that
goes on from there asks `H` at most `qH` times and starts at most `nC` ceremonies. A run that
ended leaves nothing to bound. -/
def StoppedBound {α : Type} : Stopped (World S + honestSpec S) α → ℕ → ℕ → Prop
  | .inl _, _, _ => True
  | .inr ⟨t, k⟩, qH, nC =>
    IsQueryBoundP ((liftM ((World S + honestSpec S).query t) :
        OracleComp (World S + honestSpec S) _) >>= k)
      (fun t => isCeremonyHash S t = true) qH ∧
    IsQueryBoundP ((liftM ((World S + honestSpec S).query t) :
        OracleComp (World S + honestSpec S) _) >>= k)
      (fun t => isCeremonyStart S t = true) nC

/-- **The budget of a run against the honest party that stops.** A program with at most `qH`
queries to `H` and at most `nC` start queries is run against the honest party from a state of
potential at most `φ`, until a stated query. A continuation `K` follows, which asks `H` no more
than the potential of the state and the budgets the stop left allow. The whole makes at most
`qH + 16 * nC + φ` queries to `H`. -/
theorem honest_runUntil_hash_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α β : Type}
    (stop : (World S + honestSpec S).Domain → HonestState S → Bool)
    (K : Stopped (World S + honestSpec S) α × HonestState S → OracleComp (World S) β)
    (hK : ∀ z (m qH' nC' φ' : ℕ), cerPotential S z.2.cer ≤ φ' → StoppedBound S z.1 qH' nC' →
      qH' + 16 * nC' + φ' ≤ m →
      IsQueryBoundP (K z) (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (oa : OracleComp (World S + honestSpec S) α) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (st : HonestState S) (hφ : cerPotential S st.cer ≤ φ) :
    IsQueryBoundP (runUntil (realImpl S h lpk lsk) stop oa st >>= K)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  induction oa using OracleComp.inductionOn generalizing qH nC φ st with
  | pure a =>
    rw [runUntil_pure, pure_bind]
    exact hK (Sum.inl a, st) _ qH nC φ hφ trivial le_rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind]
    by_cases hs : stop t st = true
    · rw [ite_eq_left hs, pure_bind]
      exact hK (Sum.inr ⟨t, k⟩, st) _ qH nC φ hφ ⟨hH, hC⟩ le_rfl
    · rw [ite_eq_right hs, bind_assoc]
      rw [isQueryBoundP_query_bind_iff] at hH hC
      rcases t with w | q | ⟨n, q⟩
      · -- an oracle of the world
        have e : (realImpl S h lpk lsk (Sum.inl w)).run st =
            (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u => pure (u, st) :=
          rfl
        rw [e, bind_assoc, isQueryBoundP_query_bind_iff]
        have hC' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC :=
          fun u => hC.2 u
        rcases w with i | t | hq
        · have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
            fun u => hH.2 u
          refine ⟨Or.inl Bool.false_ne_true, fun u => ?_⟩
          rw [pure_bind]
          exact ih u (hH' u) (hC' u) st hφ
        · have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
            fun u => hH.2 u
          refine ⟨Or.inl Bool.false_ne_true, fun u => ?_⟩
          rw [pure_bind]
          exact ih u (hH' u) (hC' u) st hφ
        · have hpos : 0 < qH := hH.1.resolve_left fun hn => hn rfl
          have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) (qH - 1) :=
            fun u => hH.2 u
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          rw [pure_bind]
          change IsQueryBoundP _ _ (qH + 16 * nC + φ - 1)
          exact (ih u (hH' u) (hC' u) st hφ).mono (by omega)
      · -- a ceremony query
        rw [realImpl_apply_cer]
        erw [bind_assoc]
        have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
          fun u => hH.2 u
        obtain ⟨c, r, hc, hr, hcr⟩ := cerStep_hash_cost S h lpk lsk q (st.cer q.handle)
        have hrem : cerRemaining S (st.cer q.handle) ≤ φ := by
          have := (cerRemaining_le_potential S st.cer q.handle).trans hφ
          exact_mod_cast this
        obtain ⟨nC', hnC', hk'⟩ : ∃ nC', cerCharge S q + 16 * nC' ≤ 16 * nC ∧
            ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC' := by
          cases q with
          | start n cid group lpks =>
            have hpos : 0 < nC := hC.1.resolve_left fun hn => hn rfl
            exact ⟨nC - 1, by simp only [cerCharge]; omega, fun u => hC.2 u⟩
          | round2 n c' => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
          | round3 n r' => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
          | round4 n d => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
          | round5 n t s => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
        refine isQueryBoundP_bind_le hc (fun ac hac => ?_)
          (m := qH + 16 * nC' + (φ + r - cerRemaining S (st.cer q.handle))) (by omega)
        erw [pure_bind]
        exact ih ac.1 (hH' ac.1) (hk' ac.1) _
          (cerPotential_update_le S st.cer q.handle ac.2 hφ (hr ac hac))
      · -- a signing query
        have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n, q)))).run st =
            signStep S h n q st := rfl
        rw [e]
        have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
          fun u => hH.2 u
        have hC' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC :=
          fun u => hC.2 u
        refine isQueryBoundP_bind_le (signStep_hash_bound S h n q st) (fun p hp => ?_)
          (m := qH + 16 * nC + φ) (by omega)
        refine ih p.1 (hH' p.1) (hC' p.1) p.2 ?_
        rw [signStep_cer S h n q st hp]
        exact hφ

/-- **The stopped run alone is within the budget of the game.** -/
theorem honest_runUntil_alone (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (stop : (World S + honestSpec S).Domain → HonestState S → Bool)
    (oa : OracleComp (World S + honestSpec S) α) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (st : HonestState S) (hφ : cerPotential S st.cer ≤ φ) :
    IsQueryBoundP (runUntil (realImpl S h lpk lsk) stop oa st)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  have key := honest_runUntil_hash_bound S h lpk lsk stop (fun z => pure z)
    (fun z m _ _ _ _ _ _ => isQueryBoundP_pure _ _ _) oa hH hC st hφ
  rwa [bind_pure] at key

end Group101Proof
