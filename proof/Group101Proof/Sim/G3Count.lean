import Group101Proof.Sim.G4Count

/-!
# The count of the hash inputs along the game G3

`Sim/Plan.md`, section 5, games G3 and G4. The count of the list of the inputs asked and of
the list of the 32-byte values seen was proven for the game G3 that still answers, through
the game G2 (`g3x_seen_le`). The game G3 itself, in which `round3` refuses where the vectors
sent are not the vectors found, is no game G2 seen through a map, so its count is proven
here on its own state, with the potential over the phases of the sessions of
`Sim/G2Count.lean`. It is proven for both games at once (`strict`).

* `base3_run_asked_le`: a public operation of the scheme that asks the hash functions at most
  `q` times adds at most `q` inputs to the list;
* `signSlots_bound`: the slots of round 3 ask at most one challenge for each slot;
* `signG_count`, `sign3_askcount`, `sim3_askcount`: what a query adds to the list and the
  sum over the sessions together;
* `game3_asked_le`: at the end of a game on the state `G3St` the list of the inputs asked,
  with what the signer may still add to it, holds at most `qROs` inputs;
* `sign3_count_gen`, `sim3_count_gen`, `game3_seen_le`: the list `seen` holds at most
  `qROs + 2 · qS` values;
* `g3_count`: both, for the game G3.

The hypotheses are `HashCostBound` and `SimBudget`, and an adversary bounded as the lemma
asks. The count bounds lists. It bounds no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- A hash query of G2 leaves the sessions and adds at most one input to the list. -/
theorem hashPlain_count (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hashPlain H t).run x)) :
    z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1 := by
  obtain ⟨a, ha, h, -⟩ := hashPlain_st H t x z hz
  rw [h]
  exact ⟨simHash_sess H t x.st a ha, simHash_asked_le H t x.st a ha⟩

/-- **A public operation of the scheme that asks the hash functions at most `q` times, run on
the oracles of G3, adds at most `q` inputs to the list of the inputs asked.** -/
theorem base3_run_asked_le {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    z.2.g.st.asked.length ≤ y.g.st.asked.length + q := by
  have hm : (z.1, z.2.g) ∈ support ((simulateQ (baseOf H (hashPlain H)) oa).run y.g) := by
    rw [← base3_run_proj H oa y, support_map]
    exact ⟨z, hz, rfl⟩
  exact (baseOf_run_count H (hashPlain H) (fun t x w hw => hashPlain_count H t x w hw) oa hq y.g
    _ hm).2

variable (S) in
/-- The slots of round 3 ask at most one challenge for each slot. -/
theorem signSlots_bound {c : HashCost} (hc : HashCostBound S c) (key : SigningKey S)
    (msg : S.Msg) (ctx : S.Ctx) (mask : Slot S → S.Mask) (w : Party → Slot S → S.Rk) :
    IsQueryBoundP (signSlots S key msg ctx mask w) (fun t => isChooseSchemeHash S t = true)
      (S.slots * c.challenge) := by
  unfold signSlots
  refine finMapM_bound _ c.challenge S.slots _ fun s => ?_
  exact isQueryBoundP_bind_le (hc.challenge _ _ _ _) (fun _ _ => liftP_choose_bound S _)
    (m := 0) (by omega)

/-- **What a signing query of G2 adds** to the length of the list and the sum over the
sessions together: at most the cost of an attempt if it starts one, and nothing otherwise. -/
theorem signG_count {c : HashCost} (hc : HashCostBound S c) (p : S.Piece) (q : SignQuery S)
    (x : G2St H) (r : (signSpec S).Range q × G2St H) (hr : r ∈ support (signG H p q x)) :
    r.2.st.asked.length + pot S c r.2.st.sess ≤
      x.st.asked.length + pot S c x.st.sess +
        (if q.startsAttempt = true then attCost S c else 0) := by
  unfold signG at hr
  obtain ⟨a, ha, -, hst, -, -⟩ := keepBad_support _ x r hr
  rw [hst]
  exact signWith_count _ _ _
    (fun oa _ hq x z hz => baseOf_run_count H (hashPlain H)
      (fun t x w hw => hashPlain_count H t x w hw) oa hq x z hz)
    (fun k sid x z hz => by rw [openLazy_st H k sid x z hz])
    (fun k sid c x z hz => by
      obtain ⟨h1, -, t, ht⟩ := revealLazy_st H k sid c x z hz
      exact ⟨h1, by rw [ht]; exact le_of_eq rfl⟩) hc (hashCommit_pos H hc) p q x a ha

/-- **What a signing query of a game G3 adds** to the length of the list and the sum over the
sessions together, for the game G3 and for the game that still answers: at most the cost of
an attempt if it starts one, and nothing otherwise. -/
theorem sign3_askcount (strict : Bool) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (q : SignQuery S) (y : G3St H) (z : (signSpec S).Range q × G3St H)
    (hz : z ∈ support (sign3 H strict p q y)) :
    z.2.g.st.asked.length + pot S c z.2.g.st.sess ≤
      y.g.st.asked.length + pot S c y.g.st.sess +
        (if q.startsAttempt = true then attCost S c else 0) := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    have h := signG_count H hc p _ y.g r hr
    have key : ∀ g' : G2St H, g' = r.2 → g'.st.asked.length + pot S c g'.st.sess ≤
        y.g.st.asked.length + pot S c y.g.st.sess + attCost S c := fun g' e => by
      rw [e]
      exact h
    exact key _ (G3St.see_g y _ _)
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    have h := signG_count H hc p _ y.g r hr
    have key : ∀ g' : G2St H, g' = r.2 → g'.st.asked.length + pot S c g'.st.sess ≤
        y.g.st.asked.length + pot S c y.g.st.sess + attCost S c := fun g' e => by
      rw [e]
      exact h
    exact key _ (G3St.see_g y _ _)
  | round2 sid cmt =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    have h := signG_count H hc p _ y.g r hr
    have key : ∀ g' : G2St H, g' = r.2 → g'.st.asked.length + pot S c g'.st.sess ≤
        y.g.st.asked.length + pot S c y.g.st.sess + 0 := fun g' e => by
      rw [e]
      exact h
    exact key _ (G3St.reveal_g y _ _ _ _)
  | round3 sid w =>
    change _ ≤ y.g.st.asked.length + pot S c y.g.st.sess + 0
    by_cases hcs : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hcs
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have a1 := base3_run_asked_le H _ (commitmentsOpen_bound S hc (keyOf k p) cmts
        (Function.update w k.h r1.w)) y r hr
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          refine count_set H c r.2.g y.g sid _ (3 * c.hashCommit) 0 b1.sess a1 ?_
          rw [hs]
          change 0 + 3 * c.hashCommit ≤ 3 * c.hashCommit + S.slots * c.challenge + finCost S c + 0
          omega
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_base3 H _ _ z1 hz1
          have a2 := base3_run_asked_le H _ (signSlots_bound S hc (keyOf k p) msg ctx r1.mask
            (useVec strict (y.found sid) (Function.update w k.h r1.w))) _ z1 hz1
          rw [mem_pure_eq hz]
          refine count_set H c z1.2.g y.g sid _ (r3Cost S c) 0 (b2.sess.trans b1.sess) ?_ ?_
          · change z1.2.g.st.asked.length ≤
              y.g.st.asked.length + (3 * c.hashCommit + S.slots * c.challenge)
            change z1.2.g.st.asked.length ≤ r.2.g.st.asked.length + S.slots * c.challenge at a2
            omega
          · rw [hs]
            change finCost S c + r3Cost S c ≤ r3Cost S c + finCost S c + 0
            omega
      · rw [mem_pure_eq hz]
        refine count_set H c r.2.g y.g sid _ (3 * c.hashCommit) 0 b1.sess a1 ?_
        rw [hs]
        change 0 + 3 * c.hashCommit ≤ 3 * c.hashCommit + S.slots * c.challenge + finCost S c + 0
        omega
    · rw [sign3_round3_none H strict p sid w y hcs] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _
  | finish sid zz =>
    change _ ≤ y.g.st.asked.length + pot S c y.g.st.sess + 0
    by_cases hcs : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hcs
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have a1 := base3_run_asked_le H _ (combineGated_bound S hc k.pk msg ctx w
        (Function.update zz k.h zOwn)) y r hr
      rw [mem_pure_eq hz]
      refine count_set H c r.2.g y.g sid _ (finCost S c) 0 b1.sess a1 ?_
      rw [hs]
      exact le_of_eq_of_le (Nat.zero_add _) (Nat.le_add_right _ _)
    · rw [sign3_finish_none H strict p sid zz y hcs] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _

/-- **What a query of the adversary adds**, against a signer of a game G3: at most 1 if it is
a hash query, at most the cost of an attempt if it starts one, and nothing otherwise. -/
theorem sim3_askcount (strict : Bool) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim3 H strict p) t).run s)) :
    w.2.2.g.st.asked.length + pot S c w.2.2.g.st.sess ≤
      s.2.g.st.asked.length + pot S c s.2.g.st.sess +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have b := base3_base3 H t s.2 a ha
    change a.2.g.st.asked.length + pot S c a.2.g.st.sess ≤ _
    rw [b.sess]
    rcases t with n | t
    · change a ∈ support ((fun u => (u, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at ha
      rw [support_map] at ha
      obtain ⟨u, -, rfl⟩ := ha
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have hm : (a.1, a.2.g) ∈ support ((hashPlain H t).run s.2.g) := by
        rw [← hash3_proj H t s.2, support_map]
        exact ⟨a, ha, rfl⟩
      have h2 := (hashPlain_count H t s.2.g _ hm).2
      have e1 : isIdealSchemeHash S (Sum.inl (Sum.inr t)) = true := rfl
      rw [ite_eq_left e1]
      change a.2.g.st.asked.length ≤ s.2.g.st.asked.length + 1 at h2
      omega
  · rw [sim3_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have h := sign3_askcount H strict hc p q s.2 a ha
    have e1 : isIdealSchemeHash S (Sum.inr q) = false := rfl
    have e2 : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e1, e2, ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact h

/-- **The count of the list of the inputs asked along a game on the state `G3St`**
(`Sim/Plan.md`, G3), for the game G3 (`strict = true`) and for the game that still answers.
Under `HashCostBound` and `SimBudget`, for an adversary that starts at most `qS` attempts and
asks the hash functions at most `qRO` times: at the end of the game the list of the inputs
asked, with what the signer may still add to it for the sessions that are open, holds at
most `qROs` inputs. -/
theorem game3_asked_le (strict : Bool) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (game3 H strict A)) :
    z.2.g.st.asked.length + pot S c z.2.g.st.sess ≤ qROs := by
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  rw [game3_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail3 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  change v.2.g.st.asked.length + pot S c v.2.g.st.sess ≤ qROs
  have e1 := base3_run_asked_le H _ (ha rho) (G3St.init H) z1 hz1
  have i1 := (base3_run_base3 H _ _ z1 hz1).sess
  have e2 := run_count (simRunImpl (sim3 H strict piece))
    (fun s : SimTrack S × G3St H => s.2.g.st.asked.length + pot S c s.2.g.st.sess)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s w hw => sim3_askcount H strict hc piece t s w hw) _ (hbm _ _ _)
    (hS _ _ _) _ y hy
  have e3 := base3_run_asked_le H _ (hc.verify _ _ _) y.2.2 v hv
  have i3 := (base3_run_base3 H _ _ v hv).sess
  rw [i3]
  have e0 : (G3St.init H).g.st.asked.length = 0 := rfl
  have ep : ∀ k : SimKey S, pot S c (z1.2.setKey k).g.st.sess = 0 := fun k => by
    change pot S c z1.2.g.st.sess = 0
    rw [i1]
    exact pot_none c
  dsimp only at e2
  rw [ep] at e2
  change y.2.2.g.st.asked.length + pot S c y.2.2.g.st.sess ≤ z1.2.g.st.asked.length + 0 + b +
    attCost S c * qS at e2
  rw [attCost_eq] at e2
  unfold SimBudget at hb
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  omega

/-! ## The list `seen` -/

/-- **What a signing query adds to the list `seen` and the sessions that wait together**, in
the game G3 and in the game that still answers: at most what it adds to the list of the
inputs asked, and 2 more if it starts an attempt. -/
theorem sign3_count_gen (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    z.2.seen.length + waiting z.2.g.st.sess + y.g.st.asked.length ≤
      y.seen.length + waiting y.g.st.sess + z.2.g.st.asked.length +
        (if q.startsAttempt = true then 2 else 0) := by
  cases q with
  | start sid msg ctx => exact sign3_count H p _ y z hz
  | next sid => exact sign3_count H p _ y z hz
  | round2 sid cmt => exact sign3_count H p _ y z hz
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have c1 := b1.count
      have hclosed : r.2.seen.length + waiting (Function.update r.2.g.st.sess sid
            (some ⟨msg, ctx, n, .closed⟩)) + y.g.st.asked.length ≤
          y.seen.length + waiting y.g.st.sess + r.2.g.st.asked.length + 0 := by
        have hw := waiting_update_of_not r.2.g.st.sess sid (some ⟨msg, ctx, n, .closed⟩) rfl
        rw [b1.sess] at hw
        rw [b1.sess]
        omega
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact hclosed
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_base3 H _ _ z1 hz1
          have c2 : z1.2.seen.length + r.2.g.st.asked.length ≤
              r.2.seen.length + z1.2.g.st.asked.length := b2.count
          have hs2 : z1.2.g.st.sess = y.g.st.sess := b2.sess.trans b1.sess
          rw [mem_pure_eq hz]
          have hw := waiting_update_of_not z1.2.g.st.sess sid
            (some ⟨msg, ctx, n, .responded (useVec strict (y.found sid)
              (Function.update w k.h r1.w)) z1.1⟩) rfl
          rw [hs2] at hw
          change z1.2.seen.length + waiting (Function.update z1.2.g.st.sess sid _) +
            y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess +
              z1.2.g.st.asked.length + 0
          rw [hs2]
          omega
      · rw [mem_pure_eq hz]
        exact hclosed
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have c1 := b1.count
      rw [mem_pure_eq hz]
      have hw := waiting_update_of_not r.2.g.st.sess sid (some ⟨msg, ctx, n, .closed⟩) rfl
      rw [b1.sess] at hw
      change r.2.seen.length + waiting (Function.update r.2.g.st.sess sid _) +
        y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess + r.2.g.st.asked.length + 0
      rw [b1.sess]
      omega
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _

/-- What a query of the adversary adds to the list `seen` and the sessions that wait
together, against a signer of a game G3. -/
theorem sim3_count_gen (strict : Bool) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G3St H) (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim3 H strict p) t).run s)) :
    (w.2.2.seen.length + waiting w.2.2.g.st.sess) + s.2.g.st.asked.length ≤
      (s.2.seen.length + waiting s.2.g.st.sess) + w.2.2.g.st.asked.length +
        (if isIdealAttemptStart S t = true then 2 else 0) := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have b := base3_base3 H t s.2 a ha
    have c1 := b.count
    change a.2.seen.length + waiting a.2.g.st.sess + s.2.g.st.asked.length ≤
      s.2.seen.length + waiting s.2.g.st.sess + a.2.g.st.asked.length + 0
    rw [b.sess]
    omega
  · rw [sim3_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign3_count_gen H strict p q s.2 a ha

/-- **The list `seen` at the end of a game on the state `G3St`** (`Sim/Plan.md`, G3), for the
game G3 and for the game that still answers: under `HashCostBound` and `SimBudget`, for an
adversary that starts at most `qS` attempts and asks the hash functions at most `qRO` times,
it holds at most `qROs + 2 · qS` values. -/
theorem game3_seen_le (strict : Bool) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (game3 H strict A)) :
    z.2.seen.length ≤ qROs + 2 * qS := by
  have hask : z.2.g.st.asked.length ≤ qROs :=
    le_trans (Nat.le_add_right _ _) (game3_asked_le H strict hc hb A hA z hz)
  rw [game3_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail3 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz] at hask ⊢
  have b1 := base3_run_base3 H _ (G3St.init H) z1 hz1
  have c1 : z1.2.seen.length + 0 ≤ 0 + z1.2.g.st.asked.length := b1.count
  have w1 : waiting z1.2.g.st.sess = 0 := by
    rw [b1.sess]
    exact waiting_none
  have e2 := run_count2 (simRunImpl (sim3 H strict piece))
    (fun s : SimTrack S × G3St H => s.2.seen.length + waiting s.2.g.st.sess)
    (fun s : SimTrack S × G3St H => s.2.g.st.asked.length)
    (fun t => isIdealAttemptStart S t = true) 2
    (fun t s w hw => sim3_count_gen H strict piece t s w hw) _ (hA.1 _ _ _) _ y hy
  change (y.2.2.seen.length + waiting y.2.2.g.st.sess) + z1.2.g.st.asked.length ≤
    (z1.2.seen.length + waiting z1.2.g.st.sess) + y.2.2.g.st.asked.length + 2 * qS at e2
  have b3 := base3_run_base3 H _ y.2.2 v hv
  have c3 := b3.count
  change v.2.g.st.asked.length ≤ qROs at hask
  change v.2.seen.length ≤ qROs + 2 * qS
  omega

/-- **The count for the game G3** (`Sim/Plan.md`, G3 and G4). Under `HashCostBound` and
`SimBudget`, for an adversary that starts at most `qS` attempts and asks the hash functions
at most `qRO` times: at the end of the game G3, in which `round3` answers only with the
vectors found, the list of the inputs asked holds at most `qROs` inputs and the list `seen`
at most `qROs + 2 · qS` values. -/
theorem g3_count {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g3Run H A)) :
    z.2.g.st.asked.length ≤ qROs ∧ z.2.seen.length ≤ qROs + 2 * qS :=
  ⟨le_trans (Nat.le_add_right _ _) (game3_asked_le H true hc hb A hA z hz),
    game3_seen_le H true hc hb A hA z hz⟩

end Group101Proof
