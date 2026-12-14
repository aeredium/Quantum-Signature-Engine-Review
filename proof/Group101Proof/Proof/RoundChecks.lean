import Group101Proof.Proof.CutStates

/-!
# What the checks of rounds 3 and 5 write to the list, and which list is recorded

`Proof/Plan.md`, sections 10.2 (differences 2 and 3) and 11. `extractR_of_opened` and
`extractT_of_opened` need two facts that section 10 left as readings.

* The check of round 3 that passes has put, for each of the two other parties, the opening
  it compared into the list: `logW_commitROpens_mem`. The same for the check of round 5:
  `logW_round5_mem`.
* The list recorded with the commitments of a round 2 query is the list of that moment, from
  which the strings are extracted: `logImpl_round2_sent1` (the round 2 step asks `H`
  nothing). The list recorded with the commitments of a round 4 query is the list at the
  query: `logImpl_round4_sent3` (the round 4 step asks `H` only under the label of the
  transcript, which is not written to the list: `logW_run_log_eq`, `round4_commit_bound`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The list recorded at a round 2 query -/

/-- **The answer to a round 2 query of a ceremony in which round 1 was sent, with the list**:
nothing is asked, the list stays, and the two commitments of the other parties are recorded
with the list as it stands. -/
theorem logImpl_round2_sent1 (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (c' : Party → B32) (s : LogState S) (lpks : Party → S.PK) (ctx : B64) (k r cOwn : B32)
    (hs : s.hon.cer n = CerState.sent1 lpks ctx k r cOwn) :
    (logImpl S h lpk lsk (Sum.inr (Sum.inl (.round2 n c')))).run s =
      pure ((some r : Option B32),
        (⟨⟨Function.update s.hon.cer n
            (.sent2 lpks ctx k r (Function.update c' h cOwn)), s.hon.sign⟩,
          s.sr, s.log, (c' (h + 1), s.log) :: (c' (h + 2), s.log) :: s.vals⟩ : LogState S)) := by
  have hX : (realImpl S h lpk lsk (Sum.inr (Sum.inl (.round2 n c')))).run s.hon =
      pure ((some r : Option B32), (⟨Function.update s.hon.cer n
        (.sent2 lpks ctx k r (Function.update c' h cOwn)), s.hon.sign⟩ : HonestState S)) := by
    rw [realImpl_apply_cer]
    simp only [CerQuery.handle]
    rw [hs]
    simp only [cerStep]
    exact pure_bind _ _
  rw [logImpl_apply, hX]
  refine (pure_bind _ _).trans ?_
  simp [logAfter, startAdd, cerIsStart, logVals, hs, cerRank, CerQuery.handle]
  rfl

/-! ## The check of round 3 -/

/-- One comparison of the check of round 3, with the list: the list keeps what it held, and
when the comparison holds for a party other than the honest one, the opening is in it. -/
theorem logW_commitR_check (h : Party) (ctx : B64) (j : Party) (r' cj : B32) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h)
        (hCommitR S ctx j r' >>= fun c' => pure (decide (cj = c')))).run l),
      (∀ e ∈ l, e ∈ w.2) ∧ (w.1 = true → j ≠ h →
        (⟨.commitR ctx j r', cj⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ w.2) := by
  intro w hw
  rw [logW_run_bind] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  have hy' : y ∈ support ((simulateQ (logW S h) (hashH S (.commitR ctx j r'))).run l) := hy
  rw [logW_run_hashH] at hy'
  obtain ⟨u, -, hy'⟩ := (mem_support_bind_iff _ _ _).mp hy'
  erw [support_pure, Set.mem_singleton_iff] at hy'
  change w ∈ support (pure (decide (cj = y.1), y.2) : OracleComp (World S) _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  have hy2 : y.2 = logPush S h (Sum.inr (Sum.inr (.commitR ctx j r'))) y.1 l := by rw [hy']
  rw [hw]
  change (∀ e ∈ l, e ∈ y.2) ∧ (decide (cj = y.1) = true → _)
  rw [hy2]
  refine ⟨logPush_mem S h (Sum.inr (Sum.inr (.commitR ctx j r'))) y.1 l, fun htrue hj => ?_⟩
  have hcu : cj = y.1 := of_decide_eq_true htrue
  rw [hcu]
  change _ ∈ (if logged S h (.commitR ctx j r') = true then _ else l)
  have hl : logged S h (.commitR ctx j r') = true := by simp [logged, hj]
  rw [ite_eq_left hl]
  exact List.mem_cons_self

/-- **The check of round 3 puts the openings into the list.** In every run of the check with
the list, the list keeps what it held; and when the check passes, the opening of each party
other than the honest one stands in the list with the commitment it was compared with. -/
theorem logW_commitROpens_mem (h : Party) (ctx : B64) (c r : Party → B32) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h) (commitROpens S ctx c r)).run l),
      (∀ e ∈ l, e ∈ w.2) ∧ (w.1 = true → ∀ j, j ≠ h →
        (⟨.commitR ctx j (r j), c j⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ w.2) := by
  intro w hw
  unfold commitROpens allParties at hw
  rw [logW_run_bind] at hw
  obtain ⟨w0, hw0, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [logW_run_bind] at hw
  obtain ⟨w1, hw1, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [logW_run_bind] at hw
  obtain ⟨w2, hw2, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  change w ∈ support (pure (w0.1 && w1.1 && w2.1, w2.2) : OracleComp (World S) _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨k0a, k0b⟩ := logW_commitR_check S h ctx 0 (r 0) (c 0) l w0 hw0
  obtain ⟨k1a, k1b⟩ := logW_commitR_check S h ctx 1 (r 1) (c 1) w0.2 w1 hw1
  obtain ⟨k2a, k2b⟩ := logW_commitR_check S h ctx 2 (r 2) (c 2) w1.2 w2 hw2
  rw [hw]
  refine ⟨fun e he => k2a e (k1a e (k0a e he)), fun htrue j hj => ?_⟩
  have h3 : (w0.1 = true ∧ w1.1 = true) ∧ w2.1 = true := by
    simpa [Bool.and_eq_true] using htrue
  fin_cases j
  · exact k2a _ (k1a _ (k0b h3.1.1 hj))
  · exact k2a _ (k1b h3.1.2 hj)
  · exact k2b h3.2 hj

/-! ## The check of round 5 -/

/-- One party's part of the check of round 5, with the list. -/
theorem logW_round5_check (h : Party) (lpkj : S.PK) (tr : Transcript) (j : Party) (tj : S.Rk)
    (sj : S.Sig) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h)
        (transcriptMessage S tr j tj >>= fun m =>
          liftS S (S.mldsa.verify lpkj (m, S.ctxDKG) sj) >>= fun sigOk =>
            hCommitT S tr.ctx j tj >>= fun d' =>
              pure (sigOk && decide (tr.d j = d')))).run l),
      (∀ e ∈ l, e ∈ w.2) ∧ (w.1 = true → j ≠ h →
        (⟨.commitT tr.ctx j tj, tr.d j⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ w.2) := by
  intro w hw
  rw [logW_run_bind] at hw
  obtain ⟨wm, hwm, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [logW_run_bind] at hw
  obtain ⟨ws, hws, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [logW_run_bind] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  have hy' : y ∈ support ((simulateQ (logW S h) (hashH S (.commitT tr.ctx j tj))).run ws.2) := hy
  rw [logW_run_hashH] at hy'
  obtain ⟨u, -, hy'⟩ := (mem_support_bind_iff _ _ _).mp hy'
  erw [support_pure, Set.mem_singleton_iff] at hy'
  change w ∈ support (pure (ws.1 && decide (tr.d j = y.1), y.2) : OracleComp (World S) _) at hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  have hm := logW_run_mem S h _ l wm hwm
  have hs := logW_run_mem S h _ wm.2 ws hws
  have hy2 : y.2 = logPush S h (Sum.inr (Sum.inr (.commitT tr.ctx j tj))) y.1 ws.2 := by
    rw [hy']
  rw [hw]
  change (∀ e ∈ l, e ∈ y.2) ∧ ((ws.1 && decide (tr.d j = y.1)) = true → _)
  rw [hy2]
  refine ⟨fun e he => logPush_mem S h (Sum.inr (Sum.inr (.commitT tr.ctx j tj))) y.1 ws.2 e
    (hs e (hm e he)), fun htrue hj => ?_⟩
  have h2 : ws.1 = true ∧ tr.d j = y.1 := by simpa [Bool.and_eq_true] using htrue
  rw [h2.2]
  change _ ∈ (if logged S h (.commitT tr.ctx j tj) = true then _ else ws.2)
  have hl : logged S h (.commitT tr.ctx j tj) = true := by simp [logged, hj]
  rw [ite_eq_left hl]
  exact List.mem_cons_self

/-- **The check of round 5 puts the openings into the list.** In every run of round 5 with
the list, the list keeps what it held; and when round 5 gives a key, the vector of each party
other than the honest one stands in the list with the commitment of the transcript. -/
theorem logW_round5_mem (h : Party) (lpk : Party → S.PK) (tr : Transcript) (rho : B32)
    (t : Party → S.Rk) (s : Party → S.Sig) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h) (round5 S lpk tr rho t s)).run l),
      (∀ e ∈ l, e ∈ w.2) ∧ (w.1.isSome = true → ∀ j, j ≠ h →
        (⟨.commitT tr.ctx j (t j), tr.d j⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ w.2) := by
  intro w hw
  unfold round5 at hw
  rw [logW_run_bind] at hw
  obtain ⟨wa, hwa, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  unfold allParties at hwa
  rw [logW_run_bind] at hwa
  obtain ⟨w0, hw0, hwa⟩ := (mem_support_bind_iff _ _ _).mp hwa
  rw [logW_run_bind] at hwa
  obtain ⟨w1, hw1, hwa⟩ := (mem_support_bind_iff _ _ _).mp hwa
  rw [logW_run_bind] at hwa
  obtain ⟨w2, hw2, hwa⟩ := (mem_support_bind_iff _ _ _).mp hwa
  change wa ∈ support (pure (w0.1 && w1.1 && w2.1, w2.2) : OracleComp (World S) _) at hwa
  rw [support_pure, Set.mem_singleton_iff] at hwa
  rw [hwa] at hw
  obtain ⟨k0a, k0b⟩ := logW_round5_check S h (lpk 0) tr 0 (t 0) (s 0) l w0 hw0
  obtain ⟨k1a, k1b⟩ := logW_round5_check S h (lpk 1) tr 1 (t 1) (s 1) w0.2 w1 hw1
  obtain ⟨k2a, k2b⟩ := logW_round5_check S h (lpk 2) tr 2 (t 2) (s 2) w1.2 w2 hw2
  by_cases hok : (w0.1 && w1.1 && w2.1) = true
  · change w ∈ support ((simulateQ (logW S h)
      (if (w0.1 && w1.1 && w2.1) = true then _ else _)).run w2.2) at hw
    rw [ite_eq_left hok] at hw
    change w ∈ support (pure (_, w2.2) : OracleComp (World S) _) at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    refine ⟨fun e he => k2a e (k1a e (k0a e he)), fun _ j hj => ?_⟩
    have h3 : (w0.1 = true ∧ w1.1 = true) ∧ w2.1 = true := by
      simpa [Bool.and_eq_true] using hok
    fin_cases j
    · exact k2a _ (k1a _ (k0b h3.1.1 hj))
    · exact k2a _ (k1b h3.1.2 hj)
    · exact k2b h3.2 hj
  · change w ∈ support ((simulateQ (logW S h)
      (if (w0.1 && w1.1 && w2.1) = true then _ else _)).run w2.2) at hw
    rw [ite_eq_right hok] at hw
    change w ∈ support (pure (none, w2.2) : OracleComp (World S) _) at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact ⟨fun e he => k2a e (k1a e (k0a e he)), fun hsome => by cases hsome⟩

/-! ## The list recorded at a round 4 query -/

/-- An input that is written to the list is under one of the two labels of the
commitments. -/
theorem commitCounted_of_logged (h : Party) (q : HashQuery S) (hq : logged S h q = true) :
    commitCounted S (Sum.inr q) = true := by
  cases q <;> first | rfl | cases hq

/-- **A program that asks `H` nothing under the labels of the commitments leaves the list as
it is.** -/
theorem logW_run_log_eq (h : Party) {α : Type} (x : OracleComp (World S) α)
    (hx : IsQueryBoundP x (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0)
    (l : HLog S) : ∀ w ∈ support ((simulateQ (logW S h) x).run l), w.2 = l := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a =>
    intro w hw
    change w ∈ support (pure (a, l) : OracleComp (World S) _) at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
  | query_bind t k ih =>
    intro w hw
    rw [isQueryBoundP_query_bind_iff] at hx
    rw [simulateQ_run_query_bind, logW_apply, bind_assoc] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [pure_bind] at hw
    have hk : IsQueryBoundP (k u)
        (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0 :=
      (hx.2 u).mono (by split_ifs <;> omega)
    rw [ih u hk _ w hw]
    rcases t with n | t | q
    · rfl
    · rfl
    · change (if logged S h q = true then _ else l) = l
      have hnl : ¬ logged S h q = true := fun hq =>
        absurd (hx.1.resolve_left (fun hn => hn (commitCounted_of_logged S h q hq)))
          (lt_irrefl 0)
      rw [ite_eq_right hnl]

/-- Round 4 asks `H` nothing under the labels of the commitments: its one query is under the
label of the transcript. -/
theorem round4_commit_bound (lpk : S.PK) (lsk : S.LSK) (tr : Transcript) (i : Party)
    (t : S.Rk) :
    IsQueryBoundP (round4 S lpk lsk tr i t)
      (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0 := by
  unfold round4 transcriptMessage
  refine isQueryBoundP_bind_le (n := 0) (m := 0) ?_ (fun _ _ => liftS_commit_bound S _)
    (by omega)
  refine isQueryBoundP_bind_le (n := 0) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
    (by omega)
  change IsQueryBoundP
    (liftM ((World S).query (Sum.inr (Sum.inr (.transcript tr i t)))) :
      OracleComp (World S) _) _ 0
  rw [isQueryBoundP_query_iff]
  intro hh
  exact absurd hh Bool.false_ne_true

/-- **The answer to a round 4 query of a ceremony in which round 3 was answered, with the
list**: the list stays, the two commitments of the other parties are recorded with it, and
the ceremony holds the transcript they form. -/
theorem logImpl_round4_sent3 (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (d : Party → B32) (s : LogState S) (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32)
    (o : Round3Out S) (hs : s.hon.cer n = CerState.sent3 lpks ctx c r o) :
    ∀ w ∈ support ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.round4 n d)))).run s),
      ∃ sg : S.Sig, w.2.hon.cer n =
          .sent4 lpks ⟨ctx, c, r, Function.update d h o.d⟩ o sg ∧
        w.2.log = s.log ∧
        w.2.vals = (d (h + 1), s.log) :: (d (h + 2), s.log) :: s.vals := by
  intro w hw
  have hX : (realImpl S h lpk lsk (Sum.inr (Sum.inl (.round4 n d)))).run s.hon =
      round4 S (lpks h) lsk ⟨ctx, c, r, Function.update d h o.d⟩ h o.t >>= fun sg =>
        pure ((some (o.t, sg) : Option (S.Rk × S.Sig)), (⟨Function.update s.hon.cer n
          (.sent4 lpks ⟨ctx, c, r, Function.update d h o.d⟩ o sg), s.hon.sign⟩ :
            HonestState S)) := by
    rw [realImpl_apply_cer]
    simp only [CerQuery.handle]
    rw [hs]
    simp only [cerStep]
    refine (bind_assoc _ _ _).trans (bind_congr fun sg => ?_)
    exact pure_bind _ _
  rw [logImpl_apply, hX] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  erw [logW_run_bind] at hy
  obtain ⟨y4, hy4, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  have hl := logW_run_log_eq S h _ (round4_commit_bound S (lpks h) lsk _ h o.t) s.log y4 hy4
  change y ∈ support (pure (_, y4.2) : OracleComp (World S) _) at hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  refine ⟨y4.1, ?_⟩
  rw [hw, hy, hl]
  simp [logAfter, startAdd, cerIsStart, logVals, hs, cerRank, CerQuery.handle]

end Group101Proof
