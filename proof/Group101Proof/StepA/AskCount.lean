import Group101Proof.StepA.MuInv

/-!
# The count of the inputs asked along the simulated game

`StepA/PlanRound2.md`, file 3. The simulator `paperSim` puts on the list of the inputs asked
the answers it draws and the answers it writes. An attempt adds at most: the commitment
answer written and the message hash drawn at `round2`, one seed written for every slot, three
commitment hashes at `round3`, and a combination and a pass through the gate for every slot
at `finish`. The budget `SimBudget` counts for an attempt four commitment hashes and, for
every slot, one challenge, one combination and one pass through the gate. A commitment hash
costs at least one query and a challenge at least two, so with a slot the first number is at
most the second.

* `attA`, `remA`, `potA`, `askCount`: what an attempt adds; what the simulator may still add
  for a session, by its phase; the sum over the sessions; and that sum with the length of the
  list;
* `simBase_asked_add`, `simBase_asked_mono`, `foldl_writeAt_asked`: a public operation of the
  scheme that asks the hash at most `q` times adds at most `q` inputs, and never shortens the
  list; written answers add one each;
* `simSign_askCount`, `paper_run_askCount`: what a query adds to the count, and that it does
  not shorten the list;
* `attA_le`: with a slot, an attempt adds at most what `SimBudget` counts for it;
* `simLast_asked_le`: under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an
  adversary bounded as the lemma asks, the list holds at most `qROs` inputs at the end of the
  simulated game with its last state.

The count bounds a list. It bounds no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## What the simulator may still add for a session -/

variable (S) in
/-- The inputs an attempt of the simulator adds to the list, at most. -/
def attA (c : HashCost) : ℕ := 2 + S.slots + 3 * c.hashCommit + finCost S c

variable (S) in
/-- What the simulator may still add to the list for a session, by its phase. -/
def remA (c : HashCost) : Option (SimSess S) → ℕ
  | some ⟨_, _, _, .committed _⟩ => attA S c
  | some ⟨_, _, _, .revealed _ _ _ _⟩ => 3 * c.hashCommit + finCost S c
  | some ⟨_, _, _, .responded _ _⟩ => finCost S c
  | _ => 0

variable (S) in
/-- The sum over the sessions of what the simulator may still add to the list. -/
def potA {ι : Type} [Fintype ι] (c : HashCost) (f : ι → Option (SimSess S)) : ℕ :=
  ∑ a : ι, remA S c (f a)

/-- With no session the sum is 0. -/
theorem potA_none {ι : Type} [Fintype ι] (c : HashCost) :
    potA S c (fun _ : ι => (none : Option (SimSess S))) = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- A change of one session changes the sum by what that session counts. -/
theorem potA_update {ι : Type} [Fintype ι] [DecidableEq ι] (c : HashCost)
    (f : ι → Option (SimSess S)) (sid : ι) (v : Option (SimSess S)) :
    potA S c (Function.update f sid v) + remA S c (f sid) = potA S c f + remA S c v := by
  unfold potA
  have h1 := Finset.add_sum_erase Finset.univ
    (fun a => remA S c (Function.update f sid v a)) (Finset.mem_univ sid)
  have h2 := Finset.add_sum_erase Finset.univ (fun a => remA S c (f a)) (Finset.mem_univ sid)
  have e : ∑ a ∈ Finset.univ.erase sid, remA S c (Function.update f sid v a) =
      ∑ a ∈ Finset.univ.erase sid, remA S c (f a) :=
    Finset.sum_congr rfl fun a ha => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [Function.update_self, e] at h1
  omega

/-- **The count**: the length of the list of the inputs asked, with what the simulator may
still add to it for its sessions. -/
def askCount (c : HashCost) (st : SimState H) : ℕ := st.asked.length + potA S c st.sess

variable {H}

/-- The count after one session is set, from the count before; and the list is not
shorter. -/
theorem askCount_set (c : HashCost) {y x : SimState H} (sid : B32) (v : Option (SimSess S))
    (δ κ : ℕ) (hmono : x.asked.length ≤ y.asked.length)
    (hya : y.asked.length ≤ x.asked.length + δ) (hys : y.sess = Function.update x.sess sid v)
    (hr : remA S c v + δ ≤ remA S c (x.sess sid) + κ) :
    askCount H c y ≤ askCount H c x + κ ∧ x.asked.length ≤ y.asked.length := by
  refine ⟨?_, hmono⟩
  unfold askCount
  rw [hys]
  have h := potA_update c x.sess sid v
  omega

/-! ## The list along the public operations and the writes -/

/-- A hash query of the simulator does not shorten the list. -/
theorem simHash_asked_mono (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : st.asked.length ≤ z.2.asked.length := by
  cases ht : st.tab t with
  | some v =>
    rw [simHash_of_some H t st v ht] at hz
    rw [mem_pure_eq hz]
  | none =>
    rw [simHash_of_none H t st ht] at hz
    obtain ⟨v, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact Nat.le_succ _

/-- One query on the simulator's oracles does not shorten the list. -/
theorem simBase_step_asked_mono (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (z : (unifSpec + S.roSpec).Range t × SimState H)
    (hz : z ∈ support ((simBase H t).run st)) : st.asked.length ≤ z.2.asked.length := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact le_refl _
  · exact simHash_asked_mono t st z hz

/-- A public operation of the scheme on the simulator's oracles does not shorten the list. -/
theorem simBase_asked_mono {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (st : SimState H) (z : α × SimState H)
    (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) :
    st.asked.length ≤ z.2.asked.length :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simBase H) (fun s : SimState H => st.asked.length ≤ s.asked.length)
    (fun t s hs w hw => hs.trans (simBase_step_asked_mono t s w hw)) oa (le_refl _) z hz

/-- **A public operation of the scheme that asks the hash functions at most `q` times adds
at most `q` inputs to the list.** -/
theorem simBase_asked_add {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) :
    z.2.asked.length ≤ st.asked.length + q := by
  induction oa using OracleComp.inductionOn generalizing q st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [mem_pure_eq hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rcases t with n | t
    · change w ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact ih a (hcont a) st hz
    · have hlen := simHash_asked_le H t st w hw
      have hpos : 0 < q := hcan.resolve_left (fun hn => hn rfl)
      have hk := ih w.1 (hcont w.1) w.2 hz
      have hC : isChooseSchemeHash S (Sum.inr t) = true := rfl
      simp only [hC, ↓reduceIte] at hk
      omega

/-- Answers written one after the other add one input each to the list. -/
theorem foldl_writeAt_asked {β : Type} (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) :
    (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st).asked.length =
      st.asked.length + l.length := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    change (g b :: st.asked).length + l.length = _
    rw [List.length_cons]
    omega

/-- Answers written one after the other leave the list of the values drawn as it is. -/
theorem foldl_writeAt_muSeen {β : Type} (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) :
    (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st).muSeen = st.muSeen := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih]; rfl

/-- **The state after a `round2` that draws its slots, written out, with its phase**: answers
written one after the other, and the session set to a phase that waits for `round3`. -/
theorem r2Post_snd_rev (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) :
    ∃ (g : Slot S → S.ιRO) (u : (b : Slot S) → S.roSpec.Range (g b)) (cm : Party → B32)
      (fd : Option (Party → Slot S → S.Rk)) (ow : Slot S → S.Rk) (zz : Slot S → Option S.Mask),
        (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2 =
          { (List.foldl (fun acc b => writeAt H (g b) (u b) acc) r.2 (List.finRange S.slots)) with
            sess := Function.update
              (List.foldl (fun acc b => writeAt H (g b) (u b) acc) r.2
                (List.finRange S.slots)).sess sid
                (some ⟨msg, ctx, n, .revealed cm fd ow zz⟩) } :=
  ⟨_, _, _, _, _, _, rfl⟩

/-! ## What a query adds -/

variable (F : RejShape S) (coin : ProbComp Bool)

/-- **What a signing query of the simulator adds to the count**: at most what an attempt
adds if it starts one, and nothing otherwise. And it does not shorten the list. -/
theorem simSign_askCount {c : HashCost} (hc : HashCostBound S c) (q : SignQuery S)
    (st : SimState H) (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSign H F coin q).run st)) :
    askCount H c z.2 ≤ askCount H c st + (if q.startsAttempt = true then attA S c else 0) ∧
      st.asked.length ≤ z.2.asked.length := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) q).run st) at hz
  cases q with
  | start sid msg ctx =>
    change askCount H c z.2 ≤ askCount H c st + attA S c ∧ _
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
      obtain ⟨c0, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      refine askCount_set c sid _ 0 (attA S c) (le_refl _) (le_refl _) rfl ?_
      rw [hs]
      exact le_of_eq (Nat.add_comm _ _)
    · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
      rw [mem_pure_eq hz]
      exact ⟨Nat.le_add_right _ _, le_refl _⟩
  | next sid =>
    change askCount H c z.2 ≤ askCount H c st + attA S c ∧ _
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_next_none F _ sid st hs] at hz
      rw [mem_pure_eq hz]
      exact ⟨Nat.le_add_right _ _, le_refl _⟩
    · by_cases hlt : v.attempt < S.maxAttempts
      · rw [simSignD_next_some F _ sid st _ hs hlt] at hz
        obtain ⟨c0, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        refine askCount_set c sid _ 0 (attA S c) (le_refl _) (le_refl _) rfl ?_
        exact le_of_eq_of_le (Nat.add_zero _) (Nat.le_add_left _ _)
      · rw [simSignD_next_last F _ sid st _ hs hlt] at hz
        rw [mem_pure_eq hz]
        exact askCount_set c sid _ 0 (attA S c) (le_refl _) (le_refl _) rfl (Nat.zero_le _)
  | round2 sid cmt =>
    change askCount H c z.2 ≤ askCount H c st + 0 ∧ _
    by_cases hcs : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hcs
      by_cases hnf : ∃ w1 w2,
          findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
      · obtain ⟨w1, w2, h1, h2⟩ := hnf
        rw [simSignD_round2_found H F _ sid cmt st k msg ctx n own w1 w2 hk hs h1 h2] at hz
        obtain ⟨d, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [round2Found_eq] at hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        obtain ⟨g, u, cm, fd, ow, zz, e⟩ := r2Post_snd_rev k msg ctx n own cmt sid w1 w2
          (fun s => (d s).1) (ownOf H F k d) (fun s => (d s).2.1) r
        rw [e]
        have ha1 := simHash_asked_le H _ _ r hr
        have ha2 := simHash_asked_mono _ _ r hr
        change r.2.asked.length ≤ (st.asked.length + 1) + 1 at ha1
        change st.asked.length + 1 ≤ r.2.asked.length at ha2
        have hf := foldl_writeAt_asked (List.finRange S.slots) g u r.2
        rw [List.length_finRange] at hf
        refine askCount_set c sid (some ⟨msg, ctx, n, .revealed cm fd ow zz⟩) (2 + S.slots) 0
          ?_ ?_ ?_ ?_
        · exact Nat.le_trans (m := r.2.asked.length + S.slots) (by omega) (le_of_eq hf.symm)
        · exact Nat.le_trans (m := r.2.asked.length + S.slots) (le_of_eq hf) (by omega)
        · change Function.update (List.foldl (fun acc b => writeAt H (g b) (u b) acc) r.2
            (List.finRange S.slots)).sess sid _ = _
          rw [foldl_writeAt_sess, simHash_sess H _ _ r hr]
          rfl
        · rw [hs]
          change 3 * c.hashCommit + finCost S c + (2 + S.slots) ≤ attA S c + 0
          unfold attA
          omega
      · rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf] at hz
        unfold round2Lost at hz
        obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        refine askCount_set c sid _ 1 0 (Nat.le_succ _) (le_refl _) rfl ?_
        rw [hs]
        change 3 * c.hashCommit + finCost S c + 1 ≤ attA S c + 0
        unfold attA
        omega
    · rw [simSignD_round2_none H F _ sid cmt st hcs] at hz
      rw [mem_pure_eq hz]
      exact ⟨Nat.le_add_right _ _, le_refl _⟩
  | round3 sid w =>
    change askCount H c z.2 ≤ askCount H c st + 0 ∧ _
    by_cases hcs : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hs⟩ := hcs
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨⟨ph, e, hph⟩, -, ea, -⟩ := r3After_shape F sid msg ctx n found _ z0 r z hz
      have hb : (allParties fun j => (do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh) : SchemeComp S Bool)).IsQueryBoundP
          (fun t => isChooseSchemeHash S t = true) (3 * c.hashCommit) :=
        allParties_bound _ _ _ fun j =>
          isQueryBoundP_bind_le (hc.hashCommit _ _ _) (fun _ _ => isQueryBoundP_pure _ _ _)
            (m := 0) (by omega)
      have ha1 := simBase_asked_add _ hb st r hr
      have ha2 := simBase_asked_mono _ st r hr
      refine askCount_set c sid (some ⟨msg, ctx, n, ph⟩) (3 * c.hashCommit) 0 ?_ ?_ ?_ ?_
      · rw [ea]
        exact ha2
      · rw [ea]
        exact ha1
      · rw [e, simBase_sess H _ st r hr]
      · rw [hs]
        rcases hph with rfl | ⟨w0, zs, rfl⟩
        · change 0 + 3 * c.hashCommit ≤ 3 * c.hashCommit + finCost S c + 0
          omega
        · change finCost S c + 3 * c.hashCommit ≤ 3 * c.hashCommit + finCost S c + 0
          omega
    · rw [simSignD_round3_none F _ sid w st hcs] at hz
      rw [mem_pure_eq hz]
      exact ⟨Nat.le_add_right _ _, le_refl _⟩
  | finish sid zz =>
    change askCount H c z.2 ≤ askCount H c st + 0 ∧ _
    by_cases hcs : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hcs
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      have ha1 := simBase_asked_add _ (combineGated_bound S hc k.pk msg ctx w
        (Function.update zz k.h zOwn)) st r hr
      have ha2 := simBase_asked_mono _ st r hr
      refine askCount_set c sid (some ⟨msg, ctx, n, .closed⟩) (finCost S c) 0 ha2 ha1 ?_ ?_
      · change Function.update r.2.sess sid _ = _
        rw [simBase_sess H _ st r hr]
      · rw [hs]
        change 0 + finCost S c ≤ finCost S c + 0
        omega
    · rw [simSignD_finish_none F _ sid zz st hcs] at hz
      rw [mem_pure_eq hz]
      exact ⟨Nat.le_add_right _ _, le_refl _⟩

/-- **What a query of the second stage adds to the count**: at most 1 if it is a hash query,
at most what an attempt adds if it starts one, and nothing otherwise. And it does not shorten
the list. -/
theorem paper_run_askCount {c : HashCost} (hc : HashCostBound S c) (t : (IdealSpec S).Domain)
    (s : SimTrack S × SimState H) (w : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hw : w ∈ support ((simRunImpl (paperSim H F coin) t).run s)) :
    askCount H c w.2.2 ≤ askCount H c s.2 +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attA S c else 0) ∧
      s.2.asked.length ≤ w.2.2.asked.length := by
  rcases t with t | q
  · have hw' : w ∈ support ((fun a : (unifSpec + S.roSpec).Range t × SimState H =>
        ((a.1, (s.1, a.2)) : (unifSpec + S.roSpec).Range t × (SimTrack S × SimState H))) <$>
        (simBase H t).run s.2) := by
      rw [← paper_run_inl H F coin]
      exact hw
    rw [support_map] at hw'
    obtain ⟨a, ha, rfl⟩ := hw'
    refine ⟨?_, simBase_step_asked_mono t s.2 a ha⟩
    change a.2.asked.length + potA S c a.2.sess ≤ s.2.asked.length + potA S c s.2.sess + _ + _
    rw [simBase_step_sess t s.2 a ha]
    rcases t with n | t
    · change a ∈ support ((fun u => (u, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at ha
      rw [support_map] at ha
      obtain ⟨u, -, rfl⟩ := ha
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have h2 := simHash_asked_le H t s.2 a ha
      have e1 : isIdealSchemeHash S (Sum.inl (Sum.inr t)) = true := rfl
      rw [ite_eq_left e1]
      omega
  · have hw' : w ∈ support ((fun a : (signSpec S).Range q × SimState H =>
        ((a.1, (s.1.after q, a.2)) : (signSpec S).Range q × (SimTrack S × SimState H))) <$>
        (simSign H F coin q).run s.2) := by
      rw [← paper_run_inr H F coin]
      exact hw
    rw [support_map] at hw'
    obtain ⟨a, ha, rfl⟩ := hw'
    obtain ⟨h1, h2⟩ := simSign_askCount F coin hc q s.2 a ha
    refine ⟨?_, h2⟩
    have e1 : isIdealSchemeHash S (Sum.inr q) = false := rfl
    have e2 : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e1, e2, ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact h1

/-! ## The whole game -/

variable (H) in
include H in
/-- **With a slot, an attempt of the simulator adds at most what `SimBudget` counts for an
attempt**: a commitment hash costs at least one query and a challenge at least two. -/
theorem attA_le (hK : 0 < S.slots) {c : HashCost} (hc : HashCostBound S c) (msg : S.Msg)
    (ctx : S.Ctx) :
    attA S c ≤ 4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate) := by
  have h1 := hashCommit_pos H hc
  have h2 := challenge_cost_two H hc msg ctx
  have h3 : S.slots * 2 ≤ S.slots * c.challenge := Nat.mul_le_mul_left _ h2
  unfold attA finCost
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

variable (H) in
/-- **The list of the inputs asked holds at most `qROs` inputs at the end of the simulated
game**, under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary that
starts at most `qS` attempts and asks the hash functions at most `qRO` times. -/
theorem simLast_asked_le (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (rho : B32) (t : S.Rk)
    (w : Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H))
    (hw : w ∈ support (simLast H F coin A rho t)) : w.2.2.asked.length ≤ qROs := by
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  have hatt := attA_le H hK hc w.2.1.1.1 w.2.1.1.2.1
  unfold simLast at hw
  obtain ⟨z, hz, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  change v.2.asked.length ≤ qROs
  have e1 := simBase_asked_add _ (ha rho) (SimState.init H) z hz
  have e2 := run_count (simRunImpl (paperSim H F coin))
    (fun s : SimTrack S × SimState H => askCount H c s.2)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attA S c) (fun t s w hw => (paper_run_askCount F coin hc t s w hw).1) _ (hbm _ _ _)
    (hS _ _ _) _ y hy
  have e3 := simBase_asked_add _ (hc.verify _ _ _) y.2.2 v hv
  have e0 : (SimState.init H).asked.length = 0 := rfl
  have ep : potA S c z.2.sess = 0 := by
    rw [simBase_sess H _ _ z hz]
    exact potA_none c
  change y.2.2.asked.length + potA S c y.2.2.sess ≤ z.2.asked.length + potA S c z.2.sess + b +
    attA S c * qS at e2
  have hmul : attA S c * qS ≤
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left qS hatt
  unfold SimBudget at hb
  omega

end Group101Proof
