import Group101Proof.Sim.G4Inv

/-!
# The count of the hash inputs along the game G4

`Sim/Plan.md`, section 5, game G4, the count. In the game G4 a `round2` that finds the
vectors puts on the list of the inputs asked the input of the message hash and one input of
the challenge hash for every slot, beyond what the game G3 puts. The budget counts for every
slot one challenge, which costs at least two queries, and by the invariant of
`Sim/G4Inv.lean` the challenges of `round3` then ask nothing new. So the count holds in the
runs in which the invariant holds: those in which neither the flag of G2 nor the flag
`seedBad` is raised.

* `rem4`, `pot4`, `cost4`: what the signer of G4 may still add to the list for a session, by
  its phase and by whether its vectors were found; the sum over the sessions; and that sum
  with the length of the list;
* `finMapM_run_asked`, `signSlots_run_held`: the slots of `round3` add nothing to the list
  where the table holds their inputs;
* `sign4_cost4`, `sim4_cnt4`: what a query adds;
* `run_count_inv`: a bound for each query from the states of an invariant, summed over a run;
* `g4_asked_le`: at the end of the game G4 the flag of G2 is raised, or the flag `seedBad`
  is, or the list of the inputs asked holds at most `qROs` inputs;
* `sign4_seen_count`, `g4_seen_le_asked`: the list `seen` holds at most `2 · qS` values more
  than the list of the inputs asked, in every run;
* `g4_count`: the conditional count.

The hypotheses are `HashCostBound`, `SimBudget`, a slot, and an adversary bounded as the
lemma asks. The count bounds lists. It bounds no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

variable (S) in
/-- **What the signer of G4 may still add to the list for a session**, by its phase and by
whether its vectors were found. A session that has revealed with vectors found counts the
three commitment hashes of the check and the last query: its challenges ask nothing new. -/
def rem4 (c : HashCost) (fd : Option (Party → Slot S → S.Rk)) : Option (SimSess S) → ℕ
  | some ⟨_, _, _, .revealed _ _ _ _⟩ =>
    match fd with
    | some _ => 3 * c.hashCommit + finCost S c
    | none => r3Cost S c + finCost S c
  | v => remCost S c v

/-- The sum over the sessions of what the signer of G4 may still add to the list. -/
def pot4 (c : HashCost) (y : G3St H) : ℕ :=
  ∑ sid : B32, rem4 S c (y.found sid) (y.g.st.sess sid)

/-- The length of the list of the inputs asked with what the signer of G4 may still add. -/
def cost4 (c : HashCost) (y : G3St H) : ℕ := y.g.st.asked.length + pot4 H c y

/-- A sum over a finite type, after a change at one index. -/
theorem sum_change_one {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℕ) (i : ι)
    (h : ∀ s, s ≠ i → g s = f s) : ∑ a : ι, g a + f i = ∑ a : ι, f a + g i := by
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have e : ∑ a ∈ Finset.univ.erase i, g a = ∑ a ∈ Finset.univ.erase i, f a :=
    Finset.sum_congr rfl fun a ha => h a (Finset.ne_of_mem_erase ha)
  rw [e] at h1
  omega

/-- A change at one session changes the sum by what that session counts. -/
theorem pot4_change (c : HashCost) (y y' : G3St H) (sid : B32)
    (h : ∀ s, s ≠ sid → y'.g.st.sess s = y.g.st.sess s ∧ y'.found s = y.found s) :
    pot4 H c y' + rem4 S c (y.found sid) (y.g.st.sess sid) =
      pot4 H c y + rem4 S c (y'.found sid) (y'.g.st.sess sid) :=
  sum_change_one (fun a => rem4 S c (y.found a) (y.g.st.sess a))
    (fun a => rem4 S c (y'.found a) (y'.g.st.sess a)) sid
    fun s hne => congrArg₂ (rem4 S c) (h s hne).2 (h s hne).1

/-- The count after a change at one session, from the count before. -/
theorem cost4_set (c : HashCost) (y y' : G3St H) (sid : B32) (δ κ : ℕ)
    (h : ∀ s, s ≠ sid → y'.g.st.sess s = y.g.st.sess s ∧ y'.found s = y.found s)
    (ha : y'.g.st.asked.length ≤ y.g.st.asked.length + δ)
    (hr : rem4 S c (y'.found sid) (y'.g.st.sess sid) + δ ≤
      rem4 S c (y.found sid) (y.g.st.sess sid) + κ) :
    cost4 H c y' ≤ cost4 H c y + κ := by
  have hp := pot4_change H c y y' sid h
  unfold cost4
  omega

/-- The count where the sessions and the vectors found stay. -/
theorem cost4_same (c : HashCost) (y y' : G3St H) (δ : ℕ) (hs : y'.g.st.sess = y.g.st.sess)
    (hf : y'.found = y.found) (ha : y'.g.st.asked.length ≤ y.g.st.asked.length + δ) :
    cost4 H c y' ≤ cost4 H c y + δ := by
  have e : pot4 H c y' = pot4 H c y := by
    unfold pot4
    rw [hs, hf]
  unfold cost4
  omega

/-- The count after one session is set in a later state, with the flag of G2 kept. -/
theorem cost4_keep_setSess (c : HashCost) (y X : G3St H) (sid : B32) (v : Option (SimSess S))
    (δ κ : ℕ) (hs : X.g.st.sess = y.g.st.sess) (hf : X.found = y.found)
    (ha : X.g.st.asked.length ≤ y.g.st.asked.length + δ)
    (hr : rem4 S c (y.found sid) v + δ ≤ rem4 S c (y.found sid) (y.g.st.sess sid) + κ) :
    cost4 H c (y.keep (X.setSess sid v)) ≤ cost4 H c y + κ := by
  refine cost4_set H c y _ sid δ κ (fun s hne => ⟨?_, ?_⟩) ha ?_
  · change Function.update X.g.st.sess sid v s = _
    rw [Function.update_of_ne hne, hs]
  · change X.found s = _
    rw [hf]
  · change rem4 S c (X.found sid) (Function.update X.g.st.sess sid v sid) + δ ≤ _
    rw [Function.update_self, hf]
    exact hr

/-! ## The slots of `round3` where the table holds their inputs -/

/-- An operation run for every index, each of which keeps a property and adds nothing to the
list of the inputs asked, adds nothing to it. -/
theorem finMapM_run_asked {α : Type} (I : G3St H → Prop) :
    ∀ (n : ℕ) (f : Fin n → SchemeComp S α),
      (∀ i y z, I y → z ∈ support ((simulateQ (base3 H) (f i)).run y) →
        I z.2 ∧ z.2.g.st.asked.length ≤ y.g.st.asked.length) →
      ∀ (y : G3St H) (z : (Fin n → α) × G3St H), I y →
        z ∈ support ((simulateQ (base3 H) (finMapM n f)).run y) →
        z.2.g.st.asked.length ≤ y.g.st.asked.length
  | 0, f, _, y, z, _, hz => by
    change z ∈ support ((simulateQ (base3 H) (pure Fin.elim0 : SchemeComp S _)).run y) at hz
    rw [simulateQ_pure] at hz
    rw [mem_pure_eq hz]
  | n + 1, f, hf, y, z, hy, hz => by
    change z ∈ support ((simulateQ (base3 H) (f 0 >>= fun a =>
      finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))).run y) at hz
    rw [simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨r1, hr1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨r2, hr2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [simulateQ_pure] at hz
    rw [mem_pure_eq hz]
    obtain ⟨hI1, hl1⟩ := hf 0 y r1 hy hr1
    have hl2 := finMapM_run_asked I n (fun i => f i.succ) (fun i => hf i.succ) r1.2 r2 hI1 hr2
    exact hl2.trans hl1

/-- **The slots of `round3` add nothing to the list of the inputs asked**, where the table
holds the input of the message hash and the challenge input of every slot. -/
theorem signSlots_run_held (k : SimKey S) (p : S.Piece) (msg : S.Msg) (ctx : S.Ctx)
    (mask : Slot S → S.Mask) (ws : Party → Slot S → S.Rk) (y : G3St H)
    (hh : HeldSlots H y k msg ctx ws) (z : (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support ((simulateQ (base3 H) (signSlots S (keyOf k p) msg ctx mask ws)).run y)) :
    z.2.g.st.asked.length ≤ y.g.st.asked.length := by
  unfold signSlots at hz
  refine finMapM_run_asked H (fun y' => HeldSlots H y' k msg ctx ws) S.slots _
    (fun s y' z' hI hz' => ?_) y z hh hz
  rw [simulateQ_bind, StateT.run_bind] at hz'
  obtain ⟨r1, hr1, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  obtain ⟨a, ha, hsl⟩ := hI
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsl s)
  obtain ⟨et, ea⟩ := challenge_run_held H k.tr msg ctx (ws 0 s + ws 1 s + ws 2 s) y' a b ha hb
    r1 hr1
  have b2 := base3_run_base3 H _ r1.2 z' hz'
  have a2 := base3_run_asked_le H _ (liftP_choose_bound S _) r1.2 z' hz'
  refine ⟨HeldSlots.mono ⟨a, ha, hsl⟩ (fun t u ht => b2.tab t u (by rw [et]; exact ht)), ?_⟩
  rw [ea] at a2
  exact a2

/-! ## What a query adds -/

/-- A hash query of G3 adds at most one input to the list. -/
theorem hash3_asked_le (t : S.ιRO) (y : G3St H) (a : S.roSpec.Range t × G3St H)
    (ha : a ∈ support ((hash3 H t).run y)) :
    a.2.g.st.asked.length ≤ y.g.st.asked.length + 1 := by
  have hm : (a.1, a.2.g) ∈ support ((hashPlain H t).run y.g) := by
    rw [← hash3_proj H t y, support_map]
    exact ⟨a, ha, rfl⟩
  exact (hashPlain_count H t y.g _ hm).2

/-- **What a signing query of G4 adds** to the length of the list and the sum over the
sessions together, from a state with the property `Held4`, in a scheme with a slot: at most
the cost of an attempt if it starts one, and nothing otherwise. -/
theorem sign4_cost4 (hK : 0 < S.slots) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (q : SignQuery S) (y : G3St H) (h : Held4 H y) (z : (signSpec S).Range q × G3St H)
    (hz : z ∈ support (sign4 H p q y)) :
    cost4 H c z.2 ≤ cost4 H c y + (if q.startsAttempt = true then attCost S c else 0) := by
  have hpos := hashCommit_pos H hc
  cases q with
  | start sid msg ctx =>
    change z ∈ support (sign3 H true p (.start sid msg ctx) y) at hz
    change _ ≤ cost4 H c y + attCost S c
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hcs : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hcs
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      refine cost4_set H c y _ sid 0 (attCost S c) (fun s hne => ⟨?_, rfl⟩) (le_refl _) ?_
      · change Function.update y.g.st.sess sid _ s = _
        rw [Function.update_of_ne hne]
      · change rem4 S c (y.found sid) (Function.update y.g.st.sess sid _ sid) + 0 ≤ _
        rw [Function.update_self]
        exact Nat.le_add_left _ _
    · rw [signG_start_none H p sid msg ctx y.g hcs] at hr
      rw [mem_pure_eq hr]
      exact cost4_same H c y _ _ rfl rfl (Nat.le_add_right _ _)
  | next sid =>
    change z ∈ support (sign3 H true p (.next sid) y) at hz
    change _ ≤ cost4 H c y + attCost S c
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hcs : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hcs
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        refine cost4_set H c y _ sid 0 (attCost S c) (fun s hne => ⟨?_, rfl⟩) (le_refl _) ?_
        · change Function.update y.g.st.sess sid _ s = _
          rw [Function.update_of_ne hne]
        · change rem4 S c (y.found sid) (Function.update y.g.st.sess sid _ sid) + 0 ≤ _
          rw [Function.update_self]
          exact Nat.le_add_left _ _
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        refine cost4_set H c y _ sid 0 (attCost S c) (fun s hne => ⟨?_, rfl⟩) (le_refl _) ?_
        · change Function.update y.g.st.sess sid _ s = _
          rw [Function.update_of_ne hne]
        · change rem4 S c (y.found sid) (Function.update y.g.st.sess sid _ sid) + 0 ≤ _
          rw [Function.update_self]
          exact Nat.zero_le _
    · rw [signG_next_none H p sid y.g hcs] at hr
      rw [mem_pure_eq hr]
      exact cost4_same H c y _ _ rfl rfl (Nat.le_add_right _ _)
  | round2 sid cmt =>
    change _ ≤ cost4 H c y + 0
    rw [sign4_round2] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change cost4 H c y' ≤ cost4 H c y + 0
    obtain ⟨r0, hr0, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) r hr
    by_cases hcs : ∃ k msg ctx n c0, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .committed c0⟩
    · obtain ⟨k, msg, ctx, n, c0, hk, hs⟩ := hcs
      rw [signG_round2_some H p sid cmt y.g k msg ctx n c0 hk hs] at hr0
      obtain ⟨hd, -, hr0⟩ := (mem_support_bind_iff _ _ _).mp hr0
      rw [mem_pure_eq hr0] at hy'
      change y' ∈ support (seedStep H seed sid (some fun s => S.commit k.rho (hd.1 s))
        (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
          (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c0 hd)))) at hy'
      rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c0 hk hs] at hy'
      have h2 : S.slots * 2 ≤ S.slots * c.challenge :=
        Nat.mul_le_mul_left _ (challenge_cost_two H hc msg ctx)
      have key : ∀ (own : Slot S → S.Rk) (Y : G3St H), Y.g.st.key = some k →
          Y.g.st.sess = Function.update y.g.st.sess sid (some ⟨msg, ctx, n,
            .revealed (Function.update cmt k.h c0) none own (fun _ => none)⟩) →
          Y.found = Function.update y.found sid
            (lookup H y.g.st k (Function.update cmt k.h c0) own) →
          Y.g.st.asked.length = y.g.st.asked.length + 1 →
          y' ∈ support (seedStep H seed sid (some own) Y) → cost4 H c y' ≤ cost4 H c y + 0 := by
        intro own Y hYk hYs hYf hYa hy'
        have hYs' : Y.g.st.sess sid = some ⟨msg, ctx, n,
            .revealed (Function.update cmt k.h c0) none own (fun _ => none)⟩ := by
          rw [hYs, Function.update_self]
        rcases hl : lookup H y.g.st k (Function.update cmt k.h c0) own with _ | ws
        · rw [seedStep_lost H seed sid _ Y (by rw [hYf, Function.update_self, hl])] at hy'
          rw [mem_pure_eq hy']
          refine cost4_set H c y _ sid 1 0 (fun s hne => ⟨?_, ?_⟩) (le_of_eq hYa) ?_
          · rw [hYs, Function.update_of_ne hne]
          · rw [hYf, Function.update_of_ne hne]
          · rw [hYs', hYf, Function.update_self, hl, hs]
            change r3Cost S c + finCost S c + 1 ≤ c.hashCommit + r3Cost S c + finCost S c + 0
            omega
        · rw [seedStep_found H seed sid own Y k msg ctx n _ _ _ _ ws hYk hYs'
            (by rw [hYf, Function.update_self, hl])] at hy'
          obtain ⟨a, ha, hy'⟩ := (mem_support_bind_iff _ _ _).mp hy'
          rw [mem_pure_eq hy']
          have b := hash3_base3 H _ _ a ha
          have a1 := hash3_asked_le H _ _ a ha
          obtain ⟨-, -, -, -, c5, -, c7, -, -, -, -, c12⟩ :=
            writeSeeds_frame H (H.muRead k.tr msg ctx a.1) ws seed a.2
          have es : (writeSeeds H (H.muRead k.tr msg ctx a.1) ws seed a.2).g.st.sess =
              Function.update y.g.st.sess sid (some ⟨msg, ctx, n,
                .revealed (Function.update cmt k.h c0) none own (fun _ => none)⟩) :=
            (c5.trans b.sess).trans hYs
          have ef : (writeSeeds H (H.muRead k.tr msg ctx a.1) ws seed a.2).found =
              Function.update y.found sid (some ws) := by
            rw [c7, b.found, hYf, hl]
          refine cost4_set H c y _ sid (2 + S.slots) 0 (fun s hne => ⟨?_, ?_⟩) ?_ ?_
          · rw [es, Function.update_of_ne hne]
          · rw [ef, Function.update_of_ne hne]
          · rw [c12]
            omega
          · rw [es, ef, Function.update_self, Function.update_self, hs]
            change 3 * c.hashCommit + finCost S c + (2 + S.slots) ≤
              c.hashCommit + (3 * c.hashCommit + S.slots * c.challenge) + finCost S c + 0
            omega
      refine key _ _ ?_ ?_ ?_ ?_ hy'
      · exact hk
      · rfl
      · rfl
      · rfl
    · rw [signG_round2_none H p sid cmt y.g hcs] at hr0
      rw [mem_pure_eq hr0] at hy'
      rw [seedStep_none] at hy'
      rw [mem_pure_eq hy']
      exact cost4_same H c y _ _ rfl rfl (le_refl _)
  | round3 sid w =>
    change z ∈ support (sign3 H true p (.round3 sid w) y) at hz
    change _ ≤ cost4 H c y + 0
    by_cases hcs : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hcs
      rw [sign3_round3_some H true p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have a1 := base3_run_asked_le H _ (commitmentsOpen_bound S hc (keyOf k p) cmts
        (Function.update w k.h r1.w)) y r hr
      have hrem : 3 * c.hashCommit + finCost S c ≤ rem4 S c (y.found sid) (y.g.st.sess sid) := by
        rw [hs]
        rcases y.found sid with _ | ws
        · change 3 * c.hashCommit + finCost S c ≤
            3 * c.hashCommit + S.slots * c.challenge + finCost S c
          omega
        · exact le_refl _
      have hclosed : ∀ X : G3St H, X.g.st.sess = y.g.st.sess → X.found = y.found →
          X.g.st.asked.length ≤ y.g.st.asked.length + 3 * c.hashCommit →
          cost4 H c (y.keep (X.setSess sid (some ⟨msg, ctx, n, .closed⟩))) ≤ cost4 H c y + 0 :=
        fun X e1 e2 e3 => cost4_keep_setSess H c y X sid _ (3 * c.hashCommit) 0 e1 e2 e3 (by
          change 0 + 3 * c.hashCommit ≤ _
          omega)
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact hclosed (r.2.mark false) b1.sess b1.found a1
        · rename_i hag
          obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_base3 H _ _ z1 hz1
          rw [mem_pure_eq hz]
          have hagr : agrees (y.found sid) (Function.update w k.h r1.w) = true := by
            rcases e : agrees (y.found sid) (Function.update w k.h r1.w) with _ | _
            · rw [e] at hag
              exact absurd rfl hag
            · rfl
          rcases hfd : y.found sid with _ | ws
          · rw [hfd] at hagr
            cases hagr
          · have huse : useVec true (some ws) (Function.update w k.h r1.w) = ws := by
              unfold useVec
              rw [ite_eq_left rfl]
            rw [hfd, huse] at hz1
            rw [huse]
            have hheld : HeldSlots H (r.2.mark (agrees (some ws)
                (Function.update w k.h r1.w))) k msg ctx ws :=
              (h sid msg ctx n cmts fd own z0 k ws trivial hs hk hfd).mono
                (fun t u ht => b1.tab t u ht)
            have a2 := signSlots_run_held H k p msg ctx r1.mask ws _ hheld z1 hz1
            refine cost4_keep_setSess H c y z1.2 sid _ (3 * c.hashCommit) 0
              (b2.sess.trans b1.sess) (b2.found.trans b1.found) ?_ ?_
            · change z1.2.g.st.asked.length ≤ r.2.g.st.asked.length at a2
              omega
            · rw [hs, hfd]
              change finCost S c + 3 * c.hashCommit ≤ 3 * c.hashCommit + finCost S c + 0
              omega
      · rw [mem_pure_eq hz]
        exact hclosed r.2 b1.sess b1.found a1
    · rw [sign3_round3_none H true p sid w y hcs] at hz
      rw [mem_pure_eq hz]
      exact cost4_same H c y _ _ rfl rfl (le_refl _)
  | finish sid zz =>
    change z ∈ support (sign3 H true p (.finish sid zz) y) at hz
    change _ ≤ cost4 H c y + 0
    by_cases hcs : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hcs
      rw [sign3_finish_some H true p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have a1 := base3_run_asked_le H _ (combineGated_bound S hc k.pk msg ctx w
        (Function.update zz k.h zOwn)) y r hr
      rw [mem_pure_eq hz]
      refine cost4_keep_setSess H c y r.2 sid _ (finCost S c) 0 b1.sess b1.found a1 ?_
      rw [hs]
      change 0 + finCost S c ≤ finCost S c + 0
      omega
    · rw [sign3_finish_none H true p sid zz y hcs] at hz
      rw [mem_pure_eq hz]
      exact cost4_same H c y _ _ rfl rfl (le_refl _)

/-- **The count of a state of G4, read only where no answer was written over another**: the
length of the list with what the signer may still add, in a state in which neither the flag
of G2 nor the flag `seedBad` is raised, and 0 elsewhere. -/
def cnt4 (c : HashCost) (y : G3St H) : ℕ :=
  if y.g.bad = false ∧ y.seedBad = false then cost4 H c y else 0

/-- **What a query of the adversary adds, against the signer of G4**, from a state of the
invariant: at most 1 if it is a hash query, at most the cost of an attempt if it starts one,
and nothing otherwise. -/
theorem sim4_cnt4 (hK : 0 < S.slots) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H) (hI : Inv4 H s.2)
    (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4 H p) t).run s)) :
    cnt4 H c w.2.2 ≤ cnt4 H c s.2 +
      (if isIdealSchemeHash S t = true then 1 else 0) +
      (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  by_cases hd : w.2.2.g.bad = false ∧ w.2.2.seedBad = false
  swap
  · unfold cnt4
    rw [ite_eq_right hd]
    exact Nat.zero_le _
  rcases t with t | q
  · rw [sim4_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have b := base3_base3 H t s.2 a ha
    have hs : s.2.g.bad = false ∧ s.2.seedBad = false :=
      ⟨b.bad.symm.trans hd.1, (base3_seedBad H t s.2 a ha).symm.trans hd.2⟩
    unfold cnt4
    rw [ite_eq_left hd, ite_eq_left hs]
    rcases t with n | t
    · change a ∈ support ((fun u => (u, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at ha
      rw [support_map] at ha
      obtain ⟨u, -, rfl⟩ := ha
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have e1 : isIdealSchemeHash S (Sum.inl (Sum.inr t)) = true := rfl
      rw [ite_eq_left e1]
      exact le_trans (cost4_same H c s.2 a.2 1 b.sess b.found (hash3_asked_le H t s.2 a ha))
        (Nat.le_add_right _ _)
  · rw [sim4_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have hf := sign4_flag4Le H p q s.2 a ha
    have hs : s.2.g.bad = false ∧ s.2.seedBad = false := by
      refine ⟨?_, ?_⟩
      · rcases e : s.2.g.bad with _ | _
        · rfl
        · have := hf.1.1 e
          rw [hd.1] at this
          cases this
      · rcases e : s.2.seedBad with _ | _
        · rfl
        · have := hf.2 e
          rw [hd.2] at this
          cases this
    unfold cnt4
    rw [ite_eq_left hd, ite_eq_left hs]
    have e1 : isIdealSchemeHash S (Sum.inr q) = false := rfl
    have e2 : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e1, e2, ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact sign4_cost4 H hK hc p q s.2 (hI hs.1 hs.2) a ha

/-- **A bound for each query from the states of an invariant, summed over a run**: `run_count`
for steps that are bounded only from the states of an invariant that every step keeps. -/
theorem run_count_inv {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop) (Φ : σ → ℕ) (p₁ p₂ : ι → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (C : ℕ)
    (hI : ∀ t s, I s → ∀ w ∈ support ((impl t).run s), I w.2)
    (hstep : ∀ t s, I s → ∀ w ∈ support ((impl t).run s),
      Φ w.2 ≤ Φ s + (if p₁ t then 1 else 0) + (if p₂ t then C else 0))
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h1 : oa.IsQueryBoundP p₁ n₁)
    (h2 : oa.IsQueryBoundP p₂ n₂) (s : σ) (hs : I s) (z : α × σ)
    (hz : z ∈ support ((simulateQ impl oa).run s)) : Φ z.2 ≤ Φ s + n₁ + C * n₂ := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    obtain ⟨hc1, hk1⟩ := h1
    obtain ⟨hc2, hk2⟩ := h2
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hst := hstep t s hs w hw
    have hi := ih w.1 (hk1 w.1) (hk2 w.1) w.2 (hI t s hs w hw) hz
    by_cases hp1 : p₁ t
    · have hpos1 : 0 < n₁ := hc1.resolve_left (not_not.2 hp1)
      by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hst hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hst hi
        omega
    · by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hst hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hst hi
        omega

/-- **The list of the inputs asked at the end of the game G4** (`Sim/Plan.md`, G4, the
count). Under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary
that starts at most `qS` attempts and asks the hash functions at most `qRO` times: at the end
of the game the flag of G2 is raised, or the flag `seedBad` is raised, or the list of the
inputs asked holds at most `qROs` inputs. -/
theorem g4_asked_le (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (g4Run H A)) :
    z.2.g.bad = true ∨ z.2.seedBad = true ∨ z.2.g.st.asked.length ≤ qROs := by
  rcases hbad : z.2.g.bad with _ | _
  swap
  · exact Or.inl rfl
  rcases hsb : z.2.seedBad with _ | _
  swap
  · exact Or.inr (Or.inl rfl)
  refine Or.inr (Or.inr ?_)
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  unfold g4Run at hz
  rw [game4_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail4 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz] at hbad hsb ⊢
  change v.2.g.bad = false at hbad
  change v.2.seedBad = false at hsb
  change v.2.g.st.asked.length ≤ qROs
  have b1 := base3_run_base3 H _ (G3St.init H) z1 hz1
  have e1 := base3_run_asked_le H _ (ha rho) (G3St.init H) z1 hz1
  have b3 := base3_run_base3 H _ y.2.2 v hv
  have e3 := base3_run_asked_le H _ (hc.verify _ _ _) y.2.2 v hv
  have hyd : y.2.2.g.bad = false ∧ y.2.2.seedBad = false :=
    ⟨b3.bad.symm.trans hbad, (base3_run_seedBad H _ y.2.2 v hv).symm.trans hsb⟩
  have e2 := run_count_inv (simRunImpl (sim4 H piece))
    (fun s : SimTrack S × G3St H => Inv4 H s.2) (fun s : SimTrack S × G3St H => cnt4 H c s.2)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s hs w hw => sim4_inv4 H piece t s hs w hw)
    (fun t s hs w hw => sim4_cnt4 H hK hc piece t s hs w hw) _ (hbm _ _ _) (hS _ _ _) _
    (fun _ _ => held4_of_no_sess H _ b1.sess) y hy
  dsimp only at e2
  have ey : cnt4 H c y.2.2 = cost4 H c y.2.2 := by
    unfold cnt4
    rw [ite_eq_left hyd]
  have e0 : ∀ k : SimKey S, cnt4 H c (z1.2.setKey k) ≤ z1.2.g.st.asked.length := fun k => by
    unfold cnt4
    split
    · have ep : pot4 H c (z1.2.setKey k) = 0 := by
        unfold pot4
        refine Finset.sum_eq_zero fun sid _ => ?_
        change rem4 S c (z1.2.found sid) (z1.2.g.st.sess sid) = 0
        rw [b1.sess]
        rfl
      unfold cost4
      rw [ep]
      exact le_refl _
    · exact Nat.zero_le _
  have e0' := e0 ⟨A.honest, rho, S.partialKey rho piece,
    S.trOf (S.publicKey rho (keySum A z1.1.1 (S.partialKey rho piece))),
    S.publicKey rho (keySum A z1.1.1 (S.partialKey rho piece))⟩
  rw [ey] at e2
  have ei : (G3St.init H).g.st.asked.length = 0 := rfl
  have hle : y.2.2.g.st.asked.length ≤ cost4 H c y.2.2 := Nat.le_add_right _ _
  rw [attCost_eq] at e2
  unfold SimBudget at hb
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  omega

/-! ## The list `seen` -/

/-- **What a signing query of G4 adds to the list `seen` and the sessions that wait
together**: at most what it adds to the list of the inputs asked, and 2 more if it starts an
attempt. -/
theorem sign4_seen_count (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4 H p q y)) :
    z.2.seen.length + waiting z.2.g.st.sess + y.g.st.asked.length ≤
      y.seen.length + waiting y.g.st.sess + z.2.g.st.asked.length +
        (if q.startsAttempt = true then 2 else 0) := by
  by_cases hq : ∀ sid cmt, q ≠ .round2 sid cmt
  · rw [sign4_of_not_round2 H p q y hq] at hz
    exact sign3_count_gen H true p q y z hz
  · have hq' : ∃ sid cmt, q = .round2 sid cmt := by
      by_contra hno
      exact hq fun sid cmt e => hno ⟨sid, cmt, e⟩
    obtain ⟨sid, cmt, rfl⟩ := hq'
    rw [sign4_round2] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    have h1 := sign3_count_gen H true p _ y r hr
    change r.2.seen.length + waiting r.2.g.st.sess + y.g.st.asked.length ≤
      y.seen.length + waiting y.g.st.sess + r.2.g.st.asked.length + 0 at h1
    change y'.seen.length + waiting y'.g.st.sess + y.g.st.asked.length ≤
      y.seen.length + waiting y.g.st.sess + y'.g.st.asked.length + 0
    have h2 : y'.g.st.sess = r.2.g.st.sess ∧
        y'.seen.length + r.2.g.st.asked.length ≤ r.2.seen.length + y'.g.st.asked.length := by
      by_cases hcs : ∃ ownW k msg ctx n cmts fd own z ws, r.1 = some ownW ∧
          r.2.g.st.key = some k ∧
          r.2.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
          r.2.found sid = some ws
      · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, ho, hk, hs, hf⟩ := hcs
        rw [ho, seedStep_found H seed sid ownW r.2 k msg ctx n cmts fd own z0 ws hk hs hf] at hy'
        obtain ⟨a, ha, hy'⟩ := (mem_support_bind_iff _ _ _).mp hy'
        rw [mem_pure_eq hy']
        have b := hash3_base3 H _ r.2 a ha
        have cb := b.count
        obtain ⟨-, -, -, -, c5, c6, -, -, -, -, -, c12⟩ :=
          writeSeeds_frame H (H.muRead k.tr msg ctx a.1) ws seed a.2
        refine ⟨c5.trans b.sess, ?_⟩
        rw [c6, c12]
        omega
      · rw [seedStep_else H seed sid r.1 r.2 hcs] at hy'
        rw [mem_pure_eq hy']
        exact ⟨rfl, le_refl _⟩
    rw [h2.1]
    omega

/-- **The list `seen` against the list of the inputs asked, at the end of the game G4**: it
holds at most `2 · qS` values more, for an adversary that starts at most `qS` attempts. No
other hypothesis. -/
theorem g4_seen_le_asked (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4Run H A)) :
    z.2.seen.length ≤ z.2.g.st.asked.length + 2 * qS := by
  unfold g4Run at hz
  rw [game4_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail4 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  have b1 := base3_run_base3 H _ (G3St.init H) z1 hz1
  have c1 : z1.2.seen.length + 0 ≤ 0 + z1.2.g.st.asked.length := b1.count
  have w1 : waiting z1.2.g.st.sess = 0 := by
    rw [b1.sess]
    exact waiting_none
  have e2 := run_count2 (simRunImpl (sim4 H piece))
    (fun s : SimTrack S × G3St H => s.2.seen.length + waiting s.2.g.st.sess)
    (fun s : SimTrack S × G3St H => s.2.g.st.asked.length)
    (fun t => isIdealAttemptStart S t = true) 2
    (fun t s w hw => by
      rcases t with t | q
      · rw [sim4_run_inl, support_map] at hw
        obtain ⟨a, ha, rfl⟩ := hw
        have b := base3_base3 H t s.2 a ha
        have cb := b.count
        change a.2.seen.length + waiting a.2.g.st.sess + s.2.g.st.asked.length ≤
          s.2.seen.length + waiting s.2.g.st.sess + a.2.g.st.asked.length + 0
        rw [b.sess]
        omega
      · rw [sim4_run_inr, support_map] at hw
        obtain ⟨a, ha, rfl⟩ := hw
        exact sign4_seen_count H piece q s.2 a ha) _ (hA.1 _ _ _) _ y hy
  change (y.2.2.seen.length + waiting y.2.2.g.st.sess) + z1.2.g.st.asked.length ≤
    (z1.2.seen.length + waiting z1.2.g.st.sess) + y.2.2.g.st.asked.length + 2 * qS at e2
  have b3 := base3_run_base3 H _ y.2.2 v hv
  have c3 := b3.count
  change v.2.seen.length ≤ v.2.g.st.asked.length + 2 * qS
  omega

/-- **The conditional count along the game G4** (`Sim/Plan.md`, G4). Under `HashCostBound`
and `SimBudget`, in a scheme with a slot, for an adversary that starts at most `qS` attempts
and asks the hash functions at most `qRO` times: at the end of the game G4 the flag of G2 is
raised, or the flag `seedBad` is raised, or the list of the inputs asked holds at most `qROs`
inputs and the list `seen` at most `qROs + 2 · qS` values. Both flags are parts of the flag
of G4. -/
theorem g4_count (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4Run H A)) :
    z.2.g.bad = true ∨ z.2.seedBad = true ∨
      (z.2.g.st.asked.length ≤ qROs ∧ z.2.seen.length ≤ qROs + 2 * qS) := by
  have hs := g4_seen_le_asked H A hA z hz
  rcases g4_asked_le H hK hc hb A hA z hz with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, by omega⟩)

end Group101Proof
