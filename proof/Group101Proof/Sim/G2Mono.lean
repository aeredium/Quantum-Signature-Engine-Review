import Group101Proof.Sim.G2Move

/-!
# The count along the games G2b and G2: the list never shrinks, and the same count for G2

`Sim/Plan.md`, section 5, game G2, and section 8, goal 5. `Sim/G2Count.lean` bounds the list
of the inputs asked at the end of the game G2b. This file adds what the plan left of that
count:

* the list never shrinks. Every step of a signer on the state `G2St` leaves the old list as
  the end of the new one (`signWith_suffix`, `sim2_suffix`, `sim2_run_suffix`), for the honest
  signer, for G2b and for G2 (`simLB_run_suffix`, `simG_run_suffix`). So a bound on the list
  at the end of a run is a bound on it at every query of the run;
* the sessions that wait are at most the sum `pot` in number (`waiting_le_pot`), because a
  session that waits counts there for the cost of an attempt, which is at least 1;
* the count of `Sim/G2Count.lean` for any signer whose oracles, first message and reveal add
  to the list what those of G2b add (`signWith_count`, `sim2_count_gen`, `game2_count_gen`),
  and with it the count for the game G2 (`g2_asked_le`): under `HashCostBound` and
  `SimBudget`, at the end of G2 the list, with what the signer may still add to it for the
  sessions that are open, holds at most `qROs` inputs;
* `g2b_asked_waiting_le`, `g2_asked_waiting_le`: the list and the sessions that wait are
  together at most `qROs` at the end of G2b and of G2.

One thing is not counted here and is needed for the flag of G2b: the answers kept for the
attempts that were left by `next`. They are neither on the list nor among the sessions that
wait, and the state has no count of them (`Sim/Plan.md`, G2, point (c)).

The count bounds lists. It bounds no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The list never shrinks -/

/-- A hash query of the simulator leaves the old list as the end of the new one. -/
theorem simHash_suffix (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : st.asked <:+ z.2.asked := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact List.suffix_cons t _

/-- What a hash query of G2 does to the state: what a hash query of the simulator does, and
nothing to what is kept. -/
theorem hashPlain_st (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hashPlain H t).run x)) :
    ∃ a ∈ support ((simHash H t).run x.st), z.2.st = a.2 ∧ z.2.kept = x.kept := by
  unfold hashPlain at hz
  change z ∈ support ((fun r : S.roSpec.Range t × G2St H =>
    (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rw [support_map] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact ⟨a, ha, rfl, rfl⟩

/-- A hash query of the honest signer or of G2b leaves the old list as the end of the new. -/
theorem hash2_suffix (lz : Bool) (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H lz t).run x)) : x.st.asked <:+ z.2.st.asked := by
  rcases hash2_st H lz t x z hz with h | ⟨a, ha, h⟩
  · rw [h]
  · rw [h]
    exact simHash_suffix H t x.st a ha

/-- A hash query of G2 leaves the old list as the end of the new one. -/
theorem hashPlain_suffix (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hashPlain H t).run x)) : x.st.asked <:+ z.2.st.asked := by
  obtain ⟨a, ha, h, -⟩ := hashPlain_st H t x z hz
  rw [h]
  exact simHash_suffix H t x.st a ha

/-- One query on the oracles of a hash that never shortens the list never shortens it. -/
theorem baseOf_suffix (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x), x.st.asked <:+ z.2.st.asked)
    (t : (unifSpec + S.roSpec).Domain) (x : G2St H)
    (z : (unifSpec + S.roSpec).Range t × G2St H) (hz : z ∈ support ((baseOf H hsh t).run x)) :
    x.st.asked <:+ z.2.st.asked := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact List.suffix_refl _
  · exact hh t x z hz

/-- A public operation of the scheme on such oracles never shortens the list. -/
theorem baseOf_run_suffix (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x), x.st.asked <:+ z.2.st.asked) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H hsh) oa).run x)) : x.st.asked <:+ z.2.st.asked :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H hsh) (fun y => x.st.asked <:+ y.st.asked)
    (fun t s hs w hw => hs.trans (baseOf_suffix H hsh hh t s w hw)) oa (List.suffix_refl _) z hz

/-- The reveal of the honest signer and of G2b never shortens the list. -/
theorem revealKept_suffix (k : SimKey S) (sid : B32) (c : B32) (x : G2St H)
    (z : Option ((Slot S → S.Rk) × B32) × G2St H) (hz : z ∈ support (revealKept H k sid c x)) :
    x.st.asked <:+ z.2.st.asked := by
  unfold revealKept at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    rcases writeKept_cases H _ x with e | ⟨-, u, -, e⟩
    · rw [e]
    · rw [e]
      exact List.suffix_cons _ _
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

/-- What the reveal of G2 does to the sessions, the key and the list: the sessions and the
key stay, and one input is put on the list. -/
theorem revealLazy_st (k : SimKey S) (sid : B32) (c : B32) (x : G2St H)
    (z : Option ((Slot S → S.Rk) × B32) × G2St H) (hz : z ∈ support (revealLazy H k sid c x)) :
    z.2.st.sess = x.st.sess ∧ z.2.st.key = x.st.key ∧ ∃ t, z.2.st.asked = t :: x.st.asked := by
  rw [revealLazy_eq] at hz
  obtain ⟨h, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold revealWith at hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact ⟨rfl, rfl, _, rfl⟩

/-- The first message of an attempt of G2 leaves the state as it was. -/
theorem openLazy_st (k : SimKey S) (sid : B32) (x : G2St H) (z : B32 × G2St H)
    (hz : z ∈ support (openLazy H k sid x)) : z.2 = x := by
  unfold openLazy at hz
  obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

variable {H}

/-- **A signing query never shortens the list**, for a signer whose oracles, first message
and reveal never shorten it. -/
theorem signWith_suffix (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hB : ∀ {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H) (z : α × G2St H),
      z ∈ support ((simulateQ B oa).run x) → x.st.asked <:+ z.2.st.asked)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → x.st.asked <:+ z.2.st.asked)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) → x.st.asked <:+ z.2.st.asked)
    (p : S.Piece) (q : SignQuery S) (x : G2St H) (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith B op rv p q x)) : x.st.asked <:+ a.2.st.asked := by
  cases q with
  | start sid msg ctx =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hop _ sid x r hr
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
  | next sid =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · split at ha
      · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact hop _ sid x r hr
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact List.suffix_refl _
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
  | round2 sid cmt =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      have h := hrv _ sid _ x r hr
      split at ha
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact h
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
  | round3 sid w =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hB _ x r hr
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
  | finish sid zz =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hB _ x r hr
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]

variable (H)

/-- **One query of the adversary never shortens the list**, against a signer `sim2` whose
hash, first message and reveal never shorten it. -/
theorem sim2_suffix (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x), x.st.asked <:+ z.2.st.asked)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → x.st.asked <:+ z.2.st.asked)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) → x.st.asked <:+ z.2.st.asked)
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (w : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hw : w ∈ support ((simRunImpl (sim2 hsh op rv p) t).run s)) :
    s.2.st.asked <:+ w.2.2.st.asked := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact baseOf_suffix H hsh hh t s.2 a ha
  · rw [sim2_run_inr, support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    obtain ⟨a, ha, -, hst, -, -⟩ := keepBad_support _ s.2 b hb
    change s.2.st.asked <:+ b.2.st.asked
    rw [hst]
    exact signWith_suffix _ _ _ (fun oa x z hz => baseOf_run_suffix H hsh hh oa x z hz) hop hrv
      p q s.2 a ha

/-- **The second stage never shortens the list** (`Sim/Plan.md`, G2): the list at any state
of a run is the end of the list at the end of the run. -/
theorem sim2_run_suffix (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x), x.st.asked <:+ z.2.st.asked)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → x.st.asked <:+ z.2.st.asked)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) → x.st.asked <:+ z.2.st.asked)
    (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × G2St H)
    (z : α × (SimTrack S × G2St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim2 hsh op rv p)) oa).run s)) :
    s.2.st.asked <:+ z.2.2.st.asked :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim2 hsh op rv p)) (fun y => s.2.st.asked <:+ y.2.st.asked)
    (fun t s' hs w hw => hs.trans (sim2_suffix H hsh op rv hh hop hrv p t s' w hw)) oa
    (List.suffix_refl _) z hz

/-- The list never shrinks in the second stage against the honest signer on the state of G2b
(`lz = true`) and against the signer of G2b (`lz = false`). -/
theorem simLB_run_suffix (lz : Bool) (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G2St H) (z : α × (SimTrack S × G2St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim2 (hash2 H lz) (openCmt H lz) (revealKept H)
      p)) oa).run s)) : s.2.st.asked <:+ z.2.2.st.asked :=
  sim2_run_suffix H _ _ _ (fun t x z hz => hash2_suffix H lz t x z hz)
    (fun k sid x z hz => by rw [openCmt_st H lz k sid x z hz])
    (fun k sid c x z hz => revealKept_suffix H k sid c x z hz) p oa s z hz

/-- The list never shrinks in the second stage against the signer of G2. -/
theorem simG_run_suffix (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G2St H) (z : α × (SimTrack S × G2St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (simG H p)) oa).run s)) :
    s.2.st.asked <:+ z.2.2.st.asked :=
  sim2_run_suffix H _ _ _ (fun t x z hz => hashPlain_suffix H t x z hz)
    (fun k sid x z hz => by rw [openLazy_st H k sid x z hz])
    (fun k sid c x z hz => by
      obtain ⟨-, -, t, ht⟩ := revealLazy_st H k sid c x z hz
      rw [ht]
      exact List.suffix_cons _ _) p oa s z hz

/-! ## The sessions that wait are counted in the sum -/

/-- **The sessions that wait are at most the sum `pot` in number**, when the commitment hash
costs at least one query: a session that waits counts there for the cost of an attempt. -/
theorem waiting_le_pot {ι : Type} [Fintype ι] {c : HashCost} (hpos : 0 < c.hashCommit)
    (f : ι → Option (SimSess S)) : waiting f ≤ pot S c f := by
  unfold waiting pot
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases hf : f a with _ | ⟨msg, ctx, n, c0 | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _⟩
  · exact Nat.zero_le _
  · change 1 ≤ c.hashCommit + r3Cost S c + finCost S c
    omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-! ## The count for any signer on the state `G2St` -/

variable {H}

/-- **What a signing query adds** to the length of the list and the sum over the sessions
together, for a signer whose oracles add at most the number of hash queries of an operation
and leave the sessions, whose first message leaves the state of the simulator, and whose
reveal leaves the sessions and adds at most one input: at most the cost of an attempt if the
query starts one, and nothing otherwise. -/
theorem signWith_count (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hBa : ∀ {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ},
      oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q → ∀ (x : G2St H)
      (z : α × G2St H), z ∈ support ((simulateQ B oa).run x) →
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + q)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → z.2.st = x.st)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) →
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    {c : HashCost} (hc : HashCostBound S c) (hpos : 0 < c.hashCommit) (p : S.Piece)
    (q : SignQuery S) (x : G2St H) (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith B op rv p q x)) :
    a.2.st.asked.length + pot S c a.2.st.sess ≤
      x.st.asked.length + pot S c x.st.sess +
        (if q.startsAttempt = true then attCost S c else 0) := by
  cases q with
  | start sid msg ctx =>
    change _ ≤ x.st.asked.length + pot S c x.st.sess + attCost S c
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      have hst := hop k sid x r hr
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
        have hst := hop k sid x r hr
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
      obtain ⟨h1, h2⟩ := hrv k sid c0 x r hr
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
      obtain ⟨h1, h2⟩ := hBa _ (signRound3_bound S hc (keyOf k p) msg ctx r1.mask cm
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
      obtain ⟨h1, h2⟩ := hBa _ (combineGated_bound S hc k.pk msg ctx w
        (Function.update zz k.h zOwn)) x r hr
      rw [ha]
      refine count_set H c r.2 x sid _ (finCost S c) 0 h1 h2 ?_
      rw [hs]
      exact le_of_eq_of_le (Nat.zero_add _) (Nat.le_add_right _ _)
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact Nat.le_add_right _ _

variable (H)

/-- A public operation of the scheme that asks the hash functions at most `q` times, run on
the oracles of a hash that leaves the sessions and adds at most one input a query, leaves the
sessions and adds at most `q` inputs to the list. -/
theorem baseOf_run_count (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x),
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (x : G2St H)
    (z : α × G2St H) (hz : z ∈ support ((simulateQ (baseOf H hsh) oa).run x)) :
    z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + q := by
  induction oa using OracleComp.inductionOn generalizing q x with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, x) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨rfl, Nat.le_add_right _ _⟩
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
    · obtain ⟨hs1, hlen⟩ := hh t x w hw
      have hpos : 0 < q := hcan.resolve_left (fun hn => hn rfl)
      obtain ⟨hs2, hk⟩ := ih w.1 (hcont w.1) w.2 hz
      have hC : isChooseSchemeHash S (Sum.inr t) = true := rfl
      simp only [hC, ↓reduceIte] at hk
      exact ⟨hs2.trans hs1, by omega⟩

/-- **What a query of the adversary adds**, against a signer `sim2` of that kind: at most 1
if it is a hash query, at most the cost of an attempt if it starts one, and nothing
otherwise. -/
theorem sim2_count_gen (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x),
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → z.2.st = x.st)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) →
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    {c : HashCost} (hc : HashCostBound S c) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G2St H) (w : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hw : w ∈ support ((simRunImpl (sim2 hsh op rv p) t).run s)) :
    w.2.2.st.asked.length + pot S c w.2.2.st.sess ≤
      s.2.st.asked.length + pot S c s.2.st.sess +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    change a.2.st.asked.length + pot S c a.2.st.sess ≤ _
    rcases t with n | t
    · change a ∈ support ((fun u => (u, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at ha
      rw [support_map] at ha
      obtain ⟨u, -, rfl⟩ := ha
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · obtain ⟨h1, h2⟩ := hh t s.2 a ha
      rw [h1]
      have e1 : isIdealSchemeHash S (Sum.inl (Sum.inr t)) = true := rfl
      rw [ite_eq_left e1]
      omega
  · rw [sim2_run_inr, support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    obtain ⟨a, ha, -, hst, -, -⟩ := keepBad_support _ s.2 b hb
    have h := signWith_count _ op rv
      (fun oa _ hq x z hz => baseOf_run_count H hsh hh oa hq x z hz) hop hrv hc
      (hashCommit_pos H hc) p q s.2 a ha
    change b.2.st.asked.length + pot S c b.2.st.sess ≤ _
    rw [hst]
    have e1 : isIdealSchemeHash S (Sum.inr q) = false := rfl
    have e2 : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e1, e2, ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact h

/-- **The count of the list along a whole game on the state `G2St`**, for a signer of that
kind. Under `HashCostBound` and `SimBudget`, for an adversary that starts at most `qS`
attempts and asks the hash functions at most `qRO` times: at the end of the game the list of
the inputs asked, with what the signer may still add to it for the sessions that are open,
holds at most `qROs` inputs. -/
theorem game2_count_gen (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hh : ∀ t x, ∀ z ∈ support ((hsh t).run x),
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) → z.2.st = x.st)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) →
      z.2.st.sess = x.st.sess ∧ z.2.st.asked.length ≤ x.st.asked.length + 1)
    {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) (z : Bool × G2St H)
    (hz : z ∈ support (game2 hsh op rv A)) :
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
  obtain ⟨i1, e1⟩ := baseOf_run_count H hsh hh _ (ha rho) (G2St.init H) z1 hz1
  have e2 := run_count (simRunImpl (sim2 hsh op rv piece))
    (fun s : SimTrack S × G2St H => s.2.st.asked.length + pot S c s.2.st.sess)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s w hw => sim2_count_gen H hsh op rv hh hop hrv hc piece t s w hw) _
    (hbm _ _ _) (hS _ _ _) _ y hy
  obtain ⟨i3, e3⟩ := baseOf_run_count H hsh hh _ (hc.verify _ _ _) y.2.2 v hv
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

/-- **The count of the list along the game G2** (`Sim/Plan.md`, G2): under `HashCostBound`
and `SimBudget`, for an adversary bounded as the lemma asks, at the end of G2 the list of the
inputs asked, with what the signer may still add to it for the sessions that are open, holds
at most `qROs` inputs. -/
theorem g2_asked_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H) (hz : z ∈ support (g2Run H A)) :
    z.2.st.asked.length + pot S c z.2.st.sess ≤ qROs :=
  game2_count_gen H _ _ _
    (fun t x z hz => by
      obtain ⟨a, ha, h, -⟩ := hashPlain_st H t x z hz
      rw [h]
      exact ⟨simHash_sess H t x.st a ha, simHash_asked_le H t x.st a ha⟩)
    (fun k sid x z hz => by rw [openLazy_st H k sid x z hz])
    (fun k sid c x z hz => by
      obtain ⟨h1, -, t, ht⟩ := revealLazy_st H k sid c x z hz
      exact ⟨h1, by rw [ht]; exact le_of_eq rfl⟩) hc hb A hA z hz

/-- **The list and the sessions that wait, at the end of the game G2b**: together at most
`qROs`, under `HashCostBound` and `SimBudget`. The answers kept for attempts that were left
are not counted here: they are neither on the list nor among the sessions that wait
(`Sim/Plan.md`, G2, point (c)). -/
theorem g2b_asked_waiting_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H) (hz : z ∈ support (g2bRun H A)) :
    z.2.st.asked.length + waiting z.2.st.sess ≤ qROs :=
  le_trans (Nat.add_le_add_left (waiting_le_pot (hashCommit_pos H hc) _) _)
    (game2_asked_le H false hc hb A hA z hz)

/-- The list and the sessions that wait, at the end of the game G2: together at most
`qROs`, under `HashCostBound` and `SimBudget`. -/
theorem g2_asked_waiting_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H) (hz : z ∈ support (g2Run H A)) :
    z.2.st.asked.length + waiting z.2.st.sess ≤ qROs :=
  le_trans (Nat.add_le_add_left (waiting_le_pot (hashCommit_pos H hc) _) _)
    (g2_asked_le H hc hb A hA z hz)

end Group101Proof
