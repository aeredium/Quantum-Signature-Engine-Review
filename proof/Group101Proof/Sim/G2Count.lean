import Group101Proof.Sim.G2Honest
import Group101Proof.Proof.SchemeCost

/-!
# The count of the list of the inputs asked along a game on the state of G2b

`Sim/Plan.md`, section 5, game G2, and section 2, D7. The bad state of G2b is counted against
the inputs the table holds and the attempts that wait. This file bounds them along a whole
game, for the game of the honest signer on the state of G2b and for G2b:

* `simHash_asked_le`, `hash2_st`, `base2_asked_le`: a hash query adds at most one input to
  the list, and a public operation of the scheme that asks the hash functions at most `q`
  times adds at most `q`;
* `remCost`, `pot`, `pot_update`: what the signer may still ask for a session, by its phase,
  and the sum over the sessions. A session that waits for its `round2` counts the write of
  its commitment answer, the check of `round3`, the challenges, and the combination and the
  gate of every slot; a session that has revealed counts the same less the write;
* `sign2_count`, `sim2_count`: a query of the adversary raises the length of the list and
  that sum together by at most 1 if it is a hash query, and by at most the cost of an
  attempt if it starts one, and by nothing otherwise;
* `run_count`: such a bound for each query, summed over a run of a program with two bounds
  on its queries;
* `game2_asked_le`: under `HashCostBound` and `SimBudget`, for an adversary bounded as the
  lemma asks, the list holds at most `qROs` inputs at the end of the game, the cost of the
  sessions that are still open included.

It uses `HashCostBound` and `SimBudget` in the form the statement has, and the law
`hashCommit_eq` of `HashShape` for one fact: the commitment hash asks the oracle once, so
its number in `HashCostBound` is at least 1.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **A hash query of the simulator adds at most one input to the list.** -/
theorem simHash_asked_le (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : z.2.asked.length ≤ st.asked.length + 1 := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_succ _
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact le_of_eq rfl

/-- **What a hash query of either game does to the state of the simulator**: nothing, or
what a hash query of the simulator does. -/
theorem hash2_st (lz : Bool) (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H lz t).run x)) :
    z.2.st = x.st ∨ ∃ a ∈ support ((simHash H t).run x.st), z.2.st = a.2 := by
  unfold hash2 at hz
  change z ∈ support ((fun r : S.roSpec.Range t × G2St H =>
    (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  change r.2.st = x.st ∨ ∃ a ∈ support ((simHash H t).run x.st), r.2.st = a.2
  have hmap : ∀ (b : Bool) (r : S.roSpec.Range t × G2St H),
      r ∈ support ((fun r : S.roSpec.Range t × SimState H =>
        (r.1, ({ x with st := r.2, bad := b } : G2St H))) <$> (simHash H t).run x.st) →
      ∃ a ∈ support ((simHash H t).run x.st), r.2.st = a.2 := fun b r hr => by
    rw [support_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    exact ⟨a, ha, rfl⟩
  dsimp only at hr
  cases lz
  · split at hr
    · rw [ite_eq_right Bool.false_ne_true] at hr
      exact Or.inr (hmap true r hr)
    · exact Or.inr (hmap x.bad r hr)
  · split at hr
    · rw [ite_eq_left rfl, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact Or.inl rfl
    · exact Or.inr (hmap x.bad r hr)

/-- A hash query of either game adds at most one input to the list. -/
theorem hash2_asked_le (lz : Bool) (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H lz t).run x)) :
    z.2.st.asked.length ≤ x.st.asked.length + 1 := by
  rcases hash2_st H lz t x z hz with h | ⟨a, ha, h⟩
  · rw [h]
    exact Nat.le_succ _
  · rw [h]
    exact simHash_asked_le H t x.st a ha

/-- **A public operation of the scheme that asks the hash functions at most `q` times, run on
the oracles of either game, adds at most `q` inputs to the list.** -/
theorem base2_asked_le (lz : Bool) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (x : G2St H)
    (z : α × G2St H) (hz : z ∈ support ((simulateQ (baseOf H (hash2 H lz)) oa).run x)) :
    z.2.st.asked.length ≤ x.st.asked.length + q := by
  induction oa using OracleComp.inductionOn generalizing q x with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, x) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rcases t with n | t
    · change w ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact ih a (hcont a) x hz
    · have hlen := hash2_asked_le H lz t x w hw
      have hpos : 0 < q := hcan.resolve_left (fun hn => hn rfl)
      have hk := ih w.1 (hcont w.1) w.2 hz
      have hC : isChooseSchemeHash S (Sum.inr t) = true := rfl
      simp only [hC, ↓reduceIte] at hk
      omega

/-! ## What the signer may still ask for a session -/

variable (S) in
/-- The hash queries of `round3`: three commitment hashes and a challenge for each slot. -/
def r3Cost (c : HashCost) : ℕ := 3 * c.hashCommit + S.slots * c.challenge

variable (S) in
/-- The hash queries of `finish`: a combination and a pass through the gate for each slot. -/
def finCost (c : HashCost) : ℕ := S.slots * (c.combine + c.gate)

variable (S) in
/-- The inputs an attempt adds to the list, at most: the write of its commitment answer,
counted as one commitment hash, and the queries of `round3` and of `finish`. -/
def attCost (c : HashCost) : ℕ := c.hashCommit + r3Cost S c + finCost S c

variable (S) in
/-- What the signer may still add to the list for a session, by its phase. -/
def remCost (c : HashCost) : Option (SimSess S) → ℕ
  | some ⟨_, _, _, .committed _⟩ => attCost S c
  | some ⟨_, _, _, .revealed _ _ _ _⟩ => r3Cost S c + finCost S c
  | some ⟨_, _, _, .responded _ _⟩ => finCost S c
  | _ => 0

variable (S) in
/-- The sum over the sessions of what the signer may still add to the list. It is defined for
sessions named by the values of any finite type, and used for the session identifiers. -/
def pot {ι : Type} [Fintype ι] (c : HashCost) (f : ι → Option (SimSess S)) : ℕ :=
  ∑ a : ι, remCost S c (f a)

/-- With no session the sum is 0. -/
theorem pot_none {ι : Type} [Fintype ι] (c : HashCost) :
    pot S c (fun _ : ι => (none : Option (SimSess S))) = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- **A change of one session changes the sum by what that session counts.** -/
theorem pot_update {ι : Type} [Fintype ι] [DecidableEq ι] (c : HashCost)
    (f : ι → Option (SimSess S)) (sid : ι) (v : Option (SimSess S)) :
    pot S c (Function.update f sid v) + remCost S c (f sid) = pot S c f + remCost S c v := by
  unfold pot
  have h1 := Finset.add_sum_erase Finset.univ
    (fun a => remCost S c (Function.update f sid v a)) (Finset.mem_univ sid)
  have h2 := Finset.add_sum_erase Finset.univ (fun a => remCost S c (f a)) (Finset.mem_univ sid)
  have e : ∑ a ∈ Finset.univ.erase sid, remCost S c (Function.update f sid v a) =
      ∑ a ∈ Finset.univ.erase sid, remCost S c (f a) :=
    Finset.sum_congr rfl fun a ha => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [Function.update_self, e] at h1
  omega

/-- The count after one session is set, from the count before. -/
theorem count_set (c : HashCost) (y x : G2St H) (sid : B32) (v : Option (SimSess S)) (δ κ : ℕ)
    (hs : y.st.sess = x.st.sess) (ha : y.st.asked.length ≤ x.st.asked.length + δ)
    (hr : remCost S c v + δ ≤ remCost S c (x.st.sess sid) + κ) :
    (y.setSess sid v).st.asked.length + pot S c (y.setSess sid v).st.sess ≤
      x.st.asked.length + pot S c x.st.sess + κ := by
  change y.st.asked.length + pot S c (Function.update y.st.sess sid v) ≤ _
  rw [hs]
  have h := pot_update c x.st.sess sid v
  omega

include H in
/-- **The commitment hash costs at least one query**, by the shape of the hash. -/
theorem hashCommit_pos {c : HashCost} (hc : HashCostBound S c) : 0 < c.hashCommit := by
  have h := hc.hashCommit default 0 (fun _ => 0)
  rw [H.hashCommit_eq, map_eq_bind_pure_comp] at h
  have e : (liftM (S.roSpec.query (H.cmtIn default 0 fun _ => 0)) : SchemeComp S _) =
      (liftM ((unifSpec + S.roSpec).query (Sum.inr (H.cmtIn default 0 fun _ => 0))) :
        SchemeComp S _) := rfl
  rw [e, isQueryBoundP_query_bind_iff] at h
  exact h.1.resolve_left (fun hn => hn rfl)

/-- A write of the answer kept adds at most one input to the list. -/
theorem writeKept_asked (t : S.ιRO) (x : G2St H) :
    (writeKept H t x).st.asked.length ≤ x.st.asked.length + 1 := by
  unfold writeKept
  split
  · exact le_of_eq rfl
  · exact Nat.le_succ _

/-- The reveal of the honest signer and of G2b adds at most one input to the list. -/
theorem revealKept_asked (k : SimKey S) (sid : B32) (c : B32) (x : G2St H)
    (z : Option ((Slot S → S.Rk) × B32) × G2St H) (hz : z ∈ support (revealKept H k sid c x)) :
    z.2.st.asked.length ≤ x.st.asked.length + 1 := by
  unfold revealKept at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact writeKept_asked H _ x
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Nat.le_succ _

/-- **What a signing query of the honest signer or of G2b adds** to the length of the list
and the sum over the sessions together: at most the cost of an attempt if it starts one, and
nothing otherwise. -/
theorem sign2_count (lz : Bool) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (q : SignQuery S) (x : G2St H) (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith (baseOf H (hash2 H lz)) (openCmt H lz) (revealKept H) p q x)) :
    a.2.st.asked.length + pot S c a.2.st.sess ≤
      x.st.asked.length + pot S c x.st.sess + (if q.startsAttempt = true then attCost S c else 0) := by
  have hpos := hashCommit_pos H hc
  cases q with
  | start sid msg ctx =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + attCost S c
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      have hst := openCmt_st H lz k sid x r hr
      rw [ha]
      refine count_set H c r.2 x sid _ 0 (attCost S c) (by rw [hst]) (by rw [hst]; rfl) ?_
      rw [hs]
      exact le_of_eq (Nat.add_comm _ _)
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _
  | next sid =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + attCost S c
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k ss hk hs
      split at ha
      · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        have hst := openCmt_st H lz k sid x r hr
        rw [ha]
        refine count_set H c r.2 x sid _ 0 (attCost S c) (by rw [hst]) (by rw [hst]; rfl) ?_
        exact le_of_eq_of_le (Nat.add_zero _) (Nat.le_add_left _ _)
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact count_set H c x x sid _ 0 (attCost S c) rfl (le_of_eq rfl) (Nat.zero_le _)
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _
  | round2 sid cmt =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + 0
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n c0 hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨h1, -⟩ := revealKept_keeps H k sid c0 x r hr
      have h2 := revealKept_asked H k sid c0 x r hr
      split at ha
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        refine count_set H c r.2 x sid _ 1 0 h1 h2 ?_
        rw [hs]
        change r3Cost S c + finCost S c + 1 ≤ c.hashCommit + r3Cost S c + finCost S c + 0
        omega
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact Nat.le_add_right _ _
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _
  | round3 sid w =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + 0
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n cm fd own z r1 hk hs hau
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨h1, -, -⟩ := base2_run_inert H lz _ x r hr
      have h2 := base2_asked_le H lz _ (signRound3_bound S hc (keyOf k p) msg ctx r1.mask cm
        (Function.update w k.h r1.w)) x r hr
      rw [ha]
      refine count_set H c r.2 x sid _ (r3Cost S c) 0 h1 h2 ?_
      rw [hs]
      rcases r with ⟨_ | zs, y⟩
      · exact le_of_eq_of_le (Nat.zero_add _) (Nat.le_add_right _ _)
      · change finCost S c + r3Cost S c ≤ r3Cost S c + finCost S c + 0
        omega
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _
  | finish sid zz =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + 0
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n w zOwn hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨h1, -, -⟩ := base2_run_inert H lz _ x r hr
      have h2 := base2_asked_le H lz _ (combineGated_bound S hc k.pk msg ctx w
        (Function.update zz k.h zOwn)) x r hr
      rw [ha]
      refine count_set H c r.2 x sid _ (finCost S c) 0 h1 h2 ?_
      rw [hs]
      exact le_of_eq_of_le (Nat.zero_add _) (Nat.le_add_right _ _)
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _

/-- **What a query of the adversary adds**, against the honest signer on the state of G2b or
against the signer of G2b, to the length of the list and the sum over the sessions together:
at most 1 if it is a hash query, at most the cost of an attempt if it starts one, and nothing
otherwise. -/
theorem sim2_count (lz : Bool) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (w : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hw : w ∈ support ((simRunImpl (sim2 (hash2 H lz) (openCmt H lz) (revealKept H) p) t).run s)) :
    w.2.2.st.asked.length + pot S c w.2.2.st.sess ≤
      s.2.st.asked.length + pot S c s.2.st.sess +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨h1, -, -⟩ := base2_inert H lz t s.2 a ha
    change a.2.st.asked.length + pot S c a.2.st.sess ≤ _
    rw [h1]
    rcases t with n | t
    · change a ∈ support ((fun u => (u, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at ha
      rw [support_map] at ha
      obtain ⟨u, -, rfl⟩ := ha
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have h2 := hash2_asked_le H lz t s.2 a ha
      have e1 : isIdealSchemeHash S (Sum.inl (Sum.inr t)) = true := rfl
      rw [ite_eq_left e1]
      omega
  · rw [sim2_run_inr, support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    obtain ⟨a, ha, -, hst, -, -⟩ := keepBad_support _ s.2 b hb
    have h := sign2_count H lz hc p q s.2 a ha
    change b.2.st.asked.length + pot S c b.2.st.sess ≤ _
    rw [hst]
    have e1 : isIdealSchemeHash S (Sum.inr q) = false := rfl
    have e2 : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e1, e2, ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact h

/-- **A bound for each query, summed over a run**: if each query raises a number read off
the state by at most 1 when it is of the first kind and by at most `C` when it is of the
second, a program with at most `n₁` queries of the first kind and `n₂` of the second raises
it by at most `n₁ + C * n₂`. -/
theorem run_count {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (Φ : σ → ℕ) (p₁ p₂ : ι → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (C : ℕ)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s),
      Φ w.2 ≤ Φ s + (if p₁ t then 1 else 0) + (if p₂ t then C else 0))
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h1 : oa.IsQueryBoundP p₁ n₁)
    (h2 : oa.IsQueryBoundP p₂ n₂) (s : σ) (z : α × σ)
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
    have hs := hstep t s w hw
    have hi := ih w.1 (hk1 w.1) (hk2 w.1) w.2 hz
    by_cases hp1 : p₁ t
    · have hpos1 : 0 < n₁ := hc1.resolve_left (not_not.2 hp1)
      by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
    · by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega
      · simp only [hp1, hp2, ↓reduceIte] at hs hi
        omega

/-- The cost of an attempt is the number that `SimBudget` counts for an attempt. -/
theorem attCost_eq (c : HashCost) :
    attCost S c = 4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate) := by
  unfold attCost r3Cost finCost
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

/-- **The count of the list along a whole game** (`Sim/Plan.md`, G2), for the game of the
honest signer on the state of G2b (`lz = true`) and for the game G2b (`lz = false`). Under
`HashCostBound` and `SimBudget`, for an adversary that starts at most `qS` attempts and asks
the hash functions at most `qRO` times: at the end of the game the list of the inputs asked,
with what the signer may still add to it for the sessions that are open, holds at most `qROs`
inputs. -/
theorem game2_asked_le (lz : Bool) {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H)
    (hz : z ∈ support (game2 (hash2 H lz) (openCmt H lz) (revealKept H) A)) :
    z.2.st.asked.length + pot S c z.2.st.sess ≤ qROs := by
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  rw [game2_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail2 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  change v.2.st.asked.length + pot S c v.2.st.sess ≤ qROs
  have e1 := base2_asked_le H lz _ (ha rho) (G2St.init H) z1 hz1
  obtain ⟨i1, -, -⟩ := base2_run_inert H lz _ _ z1 hz1
  have e2 := run_count (simRunImpl (sim2 (hash2 H lz) (openCmt H lz) (revealKept H) piece))
    (fun s : SimTrack S × G2St H => s.2.st.asked.length + pot S c s.2.st.sess)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s w hw => sim2_count H lz hc piece t s w hw) _ (hbm _ _ _) (hS _ _ _)
    _ y hy
  have e3 := base2_asked_le H lz _ (hc.verify _ _ _) y.2.2 v hv
  obtain ⟨i3, -, -⟩ := base2_run_inert H lz _ _ v hv
  rw [i3]
  have e0 : (G2St.init H).st.asked.length = 0 := rfl
  have ep : pot S c (z1.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z1.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z1.1.1 (S.partialKey rho piece))⟩).st.sess = 0 := by
    change pot S c z1.2.st.sess = 0
    rw [i1]
    exact pot_none c
  dsimp only at e2
  rw [ep] at e2
  change y.2.2.st.asked.length + pot S c y.2.2.st.sess ≤ z1.2.st.asked.length + 0 + b +
    attCost S c * qS at e2
  rw [attCost_eq] at e2
  unfold SimBudget at hb
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  omega

/-- **The list of the inputs asked holds at most `qROs` inputs at the end of the game G2b**
(`Sim/Plan.md`, G2), under `HashCostBound` and `SimBudget`, for an adversary bounded as the
lemma asks. -/
theorem g2b_asked_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H) (hz : z ∈ support (g2bRun H A)) : z.2.st.asked.length ≤ qROs :=
  le_trans (Nat.le_add_right _ _) (game2_asked_le H false hc hb A hA z hz)

end Group101Proof
