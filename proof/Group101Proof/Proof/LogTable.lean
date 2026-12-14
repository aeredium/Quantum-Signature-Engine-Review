import Group101Proof.Proof.LogGame

/-!
# The list of the game is its table, and the two bad events read on the list

`Proof/Plan.md`, section 8, finding F8, and section 9. In a run of the game with the list from
a table that agrees with the list, the list and the table of the hash of the ceremony hold the
same answers at every moment (`LogTab`, `logW_run_logTab`, `log_run_logTab`,
`logGame_logTab`). So the two bad events that are taken off in the real game can be read on
what the game itself returns:

* `LogCollision`: two different inputs in the list with the same commitment as answer. In the
  game with the list it has the bound of `realGame_collision_bound`
  (`logGame_collision_bound`).
* `LogOpened`: a commitment the adversary handed over has an opening in the list that was not
  in the list of that moment. In the game with the list it has the bound of
  `recordedGame_opening_bound` (`logGame_opening_bound`).

`realAdvantage_le_logGame` is the real advantage, up to those two bounds, as the probability of
a forgery in a run of the game with the list in which neither event happens. And
`log_run_start_index` is `recorded_run_start_index` for this game: a ceremony the honest party
is in was opened by a start query whose number is below `nC`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- An event of a mapped program is the event of the map, for the program. -/
theorem prEvent_comp_map {α β : Type} (mx : ProbComp α) (f : α → β) (p : β → Prop) :
    Pr{let z ← f <$> mx}[p z] = Pr{let w ← mx}[p (f w)] := by
  rw [Functor.map_map]

/-- Two related lists: an element of the first has a related element in the second. -/
theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ σ' ρ : Type}

/-- **A handler with a record, seen through a map on its state.** If `impl'` is `impl` through
the map `f`, then `impl'` with the record updated from the mapped states is `impl` with the
record, through `f`. -/
theorem withRecord_map_state (impl' : QueryImpl spec (StateT σ' ProbComp))
    (impl : QueryImpl spec (StateT σ ProbComp)) (f : σ' → σ)
    (hstep : ∀ t s, (fun w : spec.Range t × σ' => (w.1, f w.2)) <$> (impl' t).run s =
      (impl t).run (f s))
    (upd : (t : ι) → σ → spec.Range t → σ → ρ → ρ) {α : Type} (oa : OracleComp spec α)
    (s : σ') (r : ρ) :
    (fun z : α × (σ' × ρ) => (z.1, (f z.2.1, z.2.2))) <$>
        (simulateQ (withRecord impl' (fun t s u s' r => upd t (f s) u (f s') r)) oa).run
          (s, r) =
      (simulateQ (withRecord impl upd) oa).run (f s, r) := by
  refine simulateQ_run_map_state
    (withRecord impl' (fun t s u s' r => upd t (f s) u (f s') r)) (withRecord impl upd)
    (fun x : σ' × ρ => (f x.1, x.2)) (fun t x => ?_) oa (s, r)
  obtain ⟨s, r⟩ := x
  rw [withRecord_run, withRecord_run, ← hstep, bind_map_left, map_bind]
  refine bind_congr fun w => ?_
  rw [map_pure]

end Generic

variable (S : Scheme)

/-! ## The list is the table -/

/-- One step of the table only adds answers. -/
theorem worldRun_le_step (t : (World S).Domain) (c : WCache S)
    {p : (World S).Range t × WCache S}
    (hp : p ∈ support (((unifFwdImpl (S.roSpec + cerSpec S) +
      (S.roSpec + cerSpec S).randomOracle) t).run c)) : c ≤ p.2 :=
  le_snd_of_mem_support_step t c hp

/-- **The list and the table agree**: the list holds only inputs that are followed, and such
an input has the answer `u` in the table exactly when the list holds it with `u`. -/
def LogTab (h : Party) (l : HLog S) (c : WCache S) : Prop :=
  (∀ e ∈ l, logged S h e.1 = true) ∧
    ∀ (q : HashQuery S) (u : (cerSpec S).Range q), logged S h q = true →
      (c (Sum.inr q) = some u ↔ (⟨q, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l)

/-- The empty list and the empty table agree. -/
theorem logTab_empty (h : Party) : LogTab S h [] ∅ := by
  refine ⟨fun e he => ?_, fun q u _ => ?_⟩
  · cases he
  · constructor
    · intro h1
      cases h1
    · intro h1
      cases h1

/-- One step of the table keeps the agreement, when its answer is written to the list. -/
theorem logTab_step (h : Party) (t : (World S).Domain) (l : HLog S) (c : WCache S)
    (hT : LogTab S h l c) {p : (World S).Range t × WCache S}
    (hp : p ∈ support (((unifFwdImpl (S.roSpec + cerSpec S) +
      (S.roSpec + cerSpec S).randomOracle) t).run c)) :
    LogTab S h (logPush S h t p.1 l) p.2 := by
  rcases t with i | t
  · rw [QueryImpl.add_apply_inl] at hp
    rw [unifFwdImpl.snd_eq_of_mem_support_run i c hp]
    exact hT
  · rw [QueryImpl.add_apply_inr] at hp
    rcases t with t | q0
    · -- a hash function of the scheme: the table of `H` and the list stay
      have hsame : ∀ q : HashQuery S, p.2 (Sum.inr q) = c (Sum.inr q) := by
        intro q
        rcases hc : c (Sum.inl t) with _ | u
        · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hp
          obtain ⟨u, -, rfl⟩ := hp
          exact QueryCache.cacheQuery_of_ne _ _ (by simp)
        · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hp
          rw [hp]
      refine ⟨hT.1, fun q u' hq => ?_⟩
      rw [hsame q]
      exact hT.2 q u' hq
    · -- a query to `H`: the answer is the one in the table after the step
      have hans : p.2 (Sum.inr q0) = some p.1 := by
        rcases hc : c (Sum.inr q0) with _ | u
        · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hp
          obtain ⟨u, -, rfl⟩ := hp
          exact QueryCache.cacheQuery_self _ _ _
        · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hp
          rw [hp]
          exact hc
      have hother : ∀ q : HashQuery S, q ≠ q0 → p.2 (Sum.inr q) = c (Sum.inr q) := by
        intro q hq
        rcases hc : c (Sum.inr q0) with _ | u
        · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hp
          obtain ⟨u, -, rfl⟩ := hp
          exact QueryCache.cacheQuery_of_ne _ _ (fun e => hq (Sum.inr.inj e))
        · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hp
          rw [hp]
      have hold : ∀ u : (cerSpec S).Range q0, c (Sum.inr q0) = some u → u = p.1 := by
        intro u hu
        have h1 := worldRun_le_step S (Sum.inr (Sum.inr q0)) c
          (by rw [QueryImpl.add_apply_inr]; exact hp) hu
        rw [hans] at h1
        exact (Option.some.inj h1).symm
      change LogTab S h (if logged S h q0 = true then
        (⟨q0, p.1⟩ : (q : HashQuery S) × (cerSpec S).Range q) :: l else l) p.2
      by_cases hl : logged S h q0 = true
      · rw [ite_eq_left hl]
        refine ⟨fun e he => ?_, fun q u' hq => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hl
          · exact hT.1 e he'
        · by_cases hqq : q = q0
          · subst hqq
            rw [hans]
            constructor
            · intro h1
              cases h1
              exact List.mem_cons_self
            · intro h1
              rcases List.mem_cons.mp h1 with h1 | h1
              · cases h1
                rfl
              · rw [hold u' ((hT.2 q u' hq).mpr h1)]
          · rw [hother q hqq]
            constructor
            · intro h1
              exact List.mem_cons_of_mem _ ((hT.2 q u' hq).mp h1)
            · intro h1
              rcases List.mem_cons.mp h1 with h1 | h1
              · cases h1
                exact absurd rfl hqq
              · exact (hT.2 q u' hq).mpr h1
      · rw [ite_eq_right hl]
        refine ⟨hT.1, fun q u' hq => ?_⟩
        have hqq : q ≠ q0 := fun e => hl (e ▸ hq)
        rw [hother q hqq]
        exact hT.2 q u' hq

/-- **A program run with the list keeps the agreement of the list and the table.** -/
theorem logW_run_logTab (h : Party) {α : Type} (x : OracleComp (World S) α) (l : HLog S)
    (c : WCache S) (hT : LogTab S h l c) :
    ∀ z ∈ support (worldRun S ((simulateQ (logW S h) x).run l) c), LogTab S h z.1.2 z.2 := by
  induction x using OracleComp.inductionOn generalizing l c with
  | pure a =>
    intro z hz
    change z ∈ support (pure ((a, l), c) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hT
  | query_bind t k ih =>
    intro z hz
    have e : (simulateQ (logW S h)
        ((liftM ((World S).query t) : OracleComp (World S) _) >>= k)).run l =
        (liftM ((World S).query t) : OracleComp (World S) _) >>= fun u =>
          (simulateQ (logW S h) (k u)).run (logPush S h t u l) := by
      rw [simulateQ_run_query_bind, logW_apply, bind_assoc]
      refine bind_congr fun u => ?_
      rw [pure_bind]
    rw [e] at hz
    unfold worldRun at hz
    rw [run_query_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact ih p.1 _ p.2 (logTab_step S h t l c hT hp) z hz

/-- A run with the table only adds answers. -/
theorem worldRun_le {α : Type} (x : OracleComp (World S) α) (c : WCache S)
    {z : α × WCache S} (hz : z ∈ support (worldRun S x c)) : c ≤ z.2 :=
  le_snd_of_mem_support_run x c hz

/-! ## One step of the game with the list and the table -/

/-- **What a step of the game with the list and the table returns**: the honest party's step,
run with the list and the table, and the state brought up to date. -/
theorem tabLog_step_support (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (ls : LogState S) (c : WCache S)
    {z : (World S + honestSpec S).Range t × (LogState S × WCache S)}
    (hz : z ∈ support (((tabOf S (logImpl S h lpk lsk)) t).run (ls, c))) :
    ∃ y ∈ support (worldRun S
        ((simulateQ (logW S h) ((realImpl S h lpk lsk t).run ls.hon)).run ls.log) c),
      z = (y.1.1.1, (logAfter S h t ls y.1.1.2 y.1.2, y.2)) := by
  rw [tabOf_step, logImpl_apply, worldRun_bind, support_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨y, hy, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  rw [worldRun_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨y, hy, rfl⟩

/-- A step of the game with the list and the table, with what was added forgotten, is the step
of the honest party and the table. -/
theorem tabLog_step_forget (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (x : LogState S × WCache S) :
    (fun w : (World S + honestSpec S).Range t × (LogState S × WCache S) =>
        (w.1, (w.2.1.hon, w.2.2))) <$> ((tabOf S (logImpl S h lpk lsk)) t).run x =
      ((gameImpl S h lpk lsk) t).run (x.1.hon, x.2) := by
  obtain ⟨ls, c⟩ := x
  rw [tabOf_step, gameImpl_step, ← logImpl_step_forget S h lpk lsk t ls, worldRun_map,
    Functor.map_map, Functor.map_map]

/-- **A run of the game with the list keeps the agreement of the list and the table.** -/
theorem log_run_logTab (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (ls : LogState S) (c : WCache S)
    (hT : LogTab S h ls.log c) :
    ∀ z ∈ support (worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run ls) c),
      LogTab S h z.1.2.log z.2 := by
  intro z hz
  have key := simulateQ_run_preservesInv (tabOf S (logImpl S h lpk lsk))
    (fun x : LogState S × WCache S => LogTab S h x.1.log x.2)
    (fun t x hx w hw => by
      obtain ⟨ls', c'⟩ := x
      obtain ⟨y, hy, rfl⟩ := tabLog_step_support S h lpk lsk t ls' c' hw
      change LogTab S h (logAfter S h t ls' y.1.1.2 y.1.2).log y.2
      rw [logAfter_log]
      exact logW_run_logTab S h _ _ _ hx y hy) oa (ls, c) hT
  have hz' : (z.1.1, (z.1.2, z.2)) ∈
      support ((simulateQ (tabOf S (logImpl S h lpk lsk)) oa).run (ls, c)) := by
    rw [tabOf_run, support_map]
    exact ⟨z, hz, rfl⟩
  exact key _ hz'

/-! ## The run of the whole game, in its three parts -/

/-- **The run of the game with the list, spelled out**: key generation, the adversary against
the honest party, the check of the forgery, each with the list and the table. -/
theorem logGame_run (A : Adversary S) (c : WCache S) :
    worldRun S (logGame S A) c =
      worldRun S ((simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run []) c >>= fun kz =>
        worldRun S ((simulateQ (logImpl S A.honest kz.1.1.1 kz.1.1.2) (A.main kz.1.1.1)).run
            (LogState.init S kz.1.2)) kz.2 >>= fun z =>
          worldRun S ((simulateQ (logW S A.honest)
              (isForgery S z.1.2.hon z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2)).run
              z.1.2.log) z.2 >>= fun w =>
            pure ((w.1.1, z.1.1.1, ({ z.1.2 with log := w.1.2 } : LogState S)), w.2) := by
  unfold logGame
  rw [worldRun_bind]
  refine bind_congr fun kz => ?_
  rw [worldRun_bind]
  refine bind_congr fun z => ?_
  rw [worldRun_bind]
  refine bind_congr fun w => ?_
  rfl

/-- **At the end of the game with the list, the list is the table.** -/
theorem logGame_logTab (A : Adversary S) :
    ∀ z ∈ support (worldRun S (logGame S A) ∅), LogTab S A.honest z.1.2.2.log z.2 := by
  intro z hz
  rw [logGame_run] at hz
  obtain ⟨kz, hkz, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have h1 := logW_run_logTab S A.honest _ [] ∅ (logTab_empty S A.honest) kz hkz
  have h2 := log_run_logTab S A.honest kz.1.1.1 kz.1.1.2 (A.main kz.1.1.1)
    (LogState.init S kz.1.2) kz.2 h1 y hy
  exact logW_run_logTab S A.honest _ _ _ h2 w hw

/-! ## The first bad event, on the list -/

/-- The commitment that an entry of the list is. -/
def cvLog (e : (q : HashQuery S) × (cerSpec S).Range q) : Option B32 :=
  commitValue S (Sum.inr e.1) e.2

/-- **Two commitments collide, read on the list**: two entries with different inputs and the
same commitment as answer. -/
def LogCollision (l : HLog S) : Prop :=
  ∃ e₁ ∈ l, ∃ e₂ ∈ l, e₁.1 ≠ e₂.1 ∧ ∃ v : B32, cvLog S e₁ = some v ∧ cvLog S e₂ = some v

/-- A collision on the list is a collision in the table. -/
theorem hasValueCollision_of_logCollision {h : Party} {l : HLog S} {c : WCache S}
    (hT : LogTab S h l c)
    (h : LogCollision S l) : HasValueCollision (commitValue S) c := by
  obtain ⟨⟨q₁, u₁⟩, h₁, ⟨q₂, u₂⟩, h₂, hne, v, hv₁, hv₂⟩ := h
  exact ⟨Sum.inr q₁, Sum.inr q₂, u₁, u₂, v, fun e => hne (Sum.inr.inj e),
    (hT.2 q₁ u₁ (hT.1 _ h₁)).mpr h₁, (hT.2 q₂ u₂ (hT.1 _ h₂)).mpr h₂, hv₁, hv₂⟩

/-- **No two commitments collide in the game with the list** (hop G1, on the list). -/
theorem logGame_collision_bound (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    Pr{let z ← worldRun S (logGame S A) ∅}[LogCollision S z.1.2.2.log] ≤
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => HasValueCollision (commitValue S) z.2) fun z hz hcol =>
      hasValueCollision_of_logCollision S (logGame_logTab S A z hz) hcol) ?_
  have key := realGame_collision_bound S A hA
  rw [← logGame_run_forget S A ∅, prEvent_comp_map] at key
  exact key

/-! ## The second bad event, on the list -/

/-- **An opening asked after its commitment, read on the list**: a commitment the adversary
handed over is the answer of an entry of the list that was not in the list of that moment. -/
def LogOpened (vals : List (B32 × HLog S)) (l : HLog S) : Prop :=
  ∃ e ∈ vals, ∃ x ∈ l, x ∉ e.2 ∧ cvLog S x = some e.1

/-- The commitments recorded with their lists and with their tables grow together. -/
theorem logVals_g2Add (h : Party) (l' : HLog S) (c' : WCache S) (valsL : List (B32 × HLog S))
    (valsT : List (B32 × WCache S)) (q : CerQuery S) (cs cs' : CerState S)
    (hR : List.Forall₂ (fun a b => a.1 = b.1 ∧ LogTab S h a.2 b.2) valsL valsT)
    (hT : LogTab S h l' c') :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ LogTab S h a.2 b.2)
      (logVals S h l' valsL q (cerRank S cs) (cerRank S cs')) (g2Add S h c' valsT q cs cs') := by
  cases q <;> cases cs <;> cases cs' <;>
    simp only [logVals, g2Add, cerRank] <;>
    first
      | exact hR
      | exact List.Forall₂.cons ⟨rfl, hT⟩ (List.Forall₂.cons ⟨rfl, hT⟩ hR)

/-- The game with the list and the table, with a record of the commitments and their tables
kept beside it: the record of `Proof/Extraction.lean`, read from the honest party's state. -/
def jointUpd (h : Party) (t : (World S + honestSpec S).Domain) (s : LogState S × WCache S)
    (u : (World S + honestSpec S).Range t) (s' : LogState S × WCache S) (rec : G2Rec S) :
    G2Rec S :=
  g2Update S h t (s.1.hon, s.2) u (s'.1.hon, s'.2) rec

/-- The invariant of that game: the list is the table; the commitments recorded with their
lists are those recorded with their tables, and each such list is its table; and every
recorded table lies below the table of the moment. -/
def JointInv (h : Party) (x : (LogState S × WCache S) × G2Rec S) : Prop :=
  LogTab S h x.1.1.log x.1.2 ∧
    List.Forall₂ (fun a b => a.1 = b.1 ∧ LogTab S h a.2 b.2) x.1.1.vals x.2.vals ∧
    ∀ b ∈ x.2.vals, b.2 ≤ x.1.2

/-- Under the invariant, the event on the list is the event on the tables. -/
theorem g2Bad_of_logOpened {h : Party} {x : (LogState S × WCache S) × G2Rec S}
    (hJ : JointInv S h x)
    (h : LogOpened S x.1.1.vals x.1.1.log) : G2Bad S x.2.vals x.1.2 := by
  obtain ⟨hT, hR, hle⟩ := hJ
  obtain ⟨e, he, ⟨q, u⟩, hx, hnot, hv⟩ := h
  obtain ⟨b, hb, hval, hTb⟩ := forall₂_exists_of_mem hR he
  have hq : logged S h q = true := hT.1 _ hx
  have hcu : x.1.2 (Sum.inr q) = some u := (hT.2 q u hq).mpr hx
  refine ⟨b, hb, Sum.inr q, u, ?_, hcu, ?_⟩
  · rcases hbq : b.2 (Sum.inr q) with _ | u'
    · rfl
    · have h2 := hle b hb hbq
      rw [hcu] at h2
      cases h2
      exact absurd ((hTb.2 q u hq).mp hbq) hnot
  · rw [← hval]
    exact hv

/-- One step keeps the invariant. -/
theorem jointInv_step (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (x : (LogState S × WCache S) × G2Rec S)
    (hJ : JointInv S h x) :
    ∀ w ∈ support (((withRecord (tabOf S (logImpl S h lpk lsk)) (jointUpd S h)) t).run x),
      JointInv S h w.2 := by
  obtain ⟨⟨ls, c⟩, rec⟩ := x
  obtain ⟨hT, hR, hle⟩ := hJ
  intro w hw
  rw [withRecord_run] at hw
  obtain ⟨p, hp, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  obtain ⟨y, hy, rfl⟩ := tabLog_step_support S h lpk lsk t ls c hp
  have hT' : LogTab S h y.1.2 y.2 := logW_run_logTab S h _ _ _ hT y hy
  have hc : c ≤ y.2 := worldRun_le S _ c hy
  refine ⟨?_, ?_, ?_⟩
  · change LogTab S h (logAfter S h t ls y.1.1.2 y.1.2).log y.2
    rw [logAfter_log]
    exact hT'
  · rcases t with w' | q | sq
    · exact hR
    · have key := logVals_g2Add S h y.1.2 y.2 ls.vals rec.vals q (ls.hon.cer q.handle)
        (y.1.1.2.cer q.handle) hR hT'
      exact key
    · exact hR
  · rcases t with w' | q | sq
    · exact fun b hb => (hle b hb).trans hc
    · intro b hb
      have hb' : b ∈ g2Add S h y.2 rec.vals q (ls.hon.cer q.handle) (y.1.1.2.cer q.handle) := hb
      rcases g2Add_mem S h _ _ _ _ _ hb' with hmem | heq
      · exact (hle b hmem).trans hc
      · rw [heq]
    · exact fun b hb => (hle b hb).trans hc

/-- **An opening asked after its commitment, in a run of the game with the list.** For a
program that makes at most `qH` queries to `H` and starts at most `nC` ceremonies, run against
the honest party with the list from a list that agrees with the table: the event has
probability at most `nC * (4 * (Q / 2^256))`, `Q = qH + 16 * nC`. -/
theorem log_run_opening_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {qH nC : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC) (lk : HLog S)
    (c : WCache S) (hT : LogTab S h lk c) :
    Pr{let z ← worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run (LogState.init S lk)) c}[
        LogOpened S z.1.2.vals z.1.2.log] ≤
      (nC : ℝ≥0∞) *
        (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  -- the run with the table is the run of the joined handler, which is the run with the
  -- record of the tables, the record forgotten
  have e1 := prEvent_comp_map
    (worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run (LogState.init S lk)) c)
    (fun p : (α × LogState S) × WCache S => (p.1.1, (p.1.2, p.2)))
    (fun z => LogOpened S z.2.1.vals z.2.1.log)
  rw [← tabOf_run, ← withRecord_forget (tabOf S (logImpl S h lpk lsk)) (jointUpd S h) oa
    (LogState.init S lk, c) ⟨[], 0⟩, prEvent_comp_map] at e1
  refine le_of_eq_of_le e1.symm ?_
  -- in that run the event on the list is the event on the tables
  have hinv := simulateQ_run_preservesInv
    (withRecord (tabOf S (logImpl S h lpk lsk)) (jointUpd S h)) (JointInv S h)
    (fun t x hx w hw => jointInv_step S h lpk lsk t x hx w hw) oa
    ((LogState.init S lk, c), ⟨[], 0⟩) ⟨hT, List.Forall₂.nil, fun b hb => by cases hb⟩
  refine le_trans (prEvent_mono_of_support _ _ (fun z => G2Bad S z.2.2.vals z.2.1.2)
    fun z hz hop => g2Bad_of_logOpened S (hinv z hz) hop) ?_
  -- and the run with the record of the tables is that of the honest party and the table
  have e4 := withRecord_map_state (tabOf S (logImpl S h lpk lsk)) (gameImpl S h lpk lsk)
    (fun x : LogState S × WCache S => (x.1.hon, x.2)) (tabLog_step_forget S h lpk lsk)
    (g2Update S h) oa (LogState.init S lk, c) ⟨[], 0⟩
  have key := recorded_run_opening_bound S h lpk lsk oa hH hC c
  have hinit : ((LogState.init S lk).hon, c) = (HonestState.init S, c) := rfl
  rw [← hinit, ← e4, prEvent_comp_map] at key
  exact key

/-- An entry that is no commitment creates no opening. -/
theorem logOpened_cons_of_none (vals : List (B32 × HLog S)) (l : HLog S)
    (x : (q : HashQuery S) × (cerSpec S).Range q) (hx : cvLog S x = none)
    (h : LogOpened S vals (x :: l)) : LogOpened S vals l := by
  obtain ⟨e, he, y, hy, hnot, hv⟩ := h
  rcases List.mem_cons.mp hy with rfl | hy'
  · rw [hx] at hv
    cases hv
  · exact ⟨e, he, y, hy', hnot, hv⟩

/-- A program that asks `H` nothing under the labels of the commitments, run with the list,
creates no opening. -/
theorem logW_run_logOpened (h : Party) {α : Type} (x : OracleComp (World S) α)
    (hx : IsQueryBoundP x (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0)
    (vals : List (B32 × HLog S)) (l : HLog S) :
    ∀ w ∈ support ((simulateQ (logW S h) x).run l), LogOpened S vals w.2 → LogOpened S vals l := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a =>
    intro w hw
    change w ∈ support (pure (a, l) : OracleComp (World S) _) at hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact id
  | query_bind t k ih =>
    intro w hw hop
    rw [isQueryBoundP_query_bind_iff] at hx
    rw [simulateQ_run_query_bind, logW_apply, bind_assoc] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [pure_bind] at hw
    have hk : IsQueryBoundP (k u)
        (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0 :=
      (hx.2 u).mono (by split_ifs <;> omega)
    have h1 := ih u hk _ w hw hop
    rcases t with n | t | q
    · exact h1
    · exact h1
    · change LogOpened S vals (if logged S h q = true then
        (⟨q, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) :: l else l) at h1
      split_ifs at h1
      swap
      · exact h1
      refine logOpened_cons_of_none S vals l ⟨q, u⟩ ?_ h1
      have hnc : commitCounted S (Sum.inr q) = false := by
        rcases hcq : commitCounted S (Sum.inr q) with _ | _
        · rfl
        · exact absurd (hx.1.resolve_left (fun hn => hn hcq)) (lt_irrefl 0)
      exact commitValue_of_not_commitCounted S (Sum.inr q) hnc u

/-- **The second bad event, in the game with the list** (hop G2, on the list). For every
adversary within its budgets, in the game with the list: some commitment the adversary handed
over ends with an opening that was not in the list when the honest party had answered, with
probability at most `nC * (4 * (Q / 2^256))`, where `Q = qH + 16 * nC`. -/
theorem logGame_opening_bound (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    Pr{let z ← worldRun S (logGame S A) ∅}[LogOpened S z.1.2.2.vals z.1.2.2.log] ≤
      (nC : ℝ≥0∞) *
        (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  rw [logGame_run]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kz hkz => ?_
  have hT := logW_run_logTab S A.honest _ [] ∅ (logTab_empty S A.honest) kz hkz
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun z => LogOpened S z.1.2.vals z.1.2.log) _ fun z _ hz => ?_).trans
    (log_run_opening_bound S A.honest kz.1.1.1 kz.1.1.2 (A.main kz.1.1.1) (hA kz.1.1.1).1
      (hA kz.1.1.1).2.1 kz.1.2 kz.2 hT)
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun x hx hbad => ?_
  obtain ⟨w, hw, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  have hw' : w.1 ∈ support ((simulateQ (logW S A.honest)
      (isForgery S z.1.2.hon z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2)).run z.1.2.log) :=
    mem_support_of_mem_support_simulateQ_run _ _ z.2 hw
  exact hz (logW_run_logOpened S A.honest _ (isForgery_commit_bound S _ _ _ _ _) _ _ w.1 hw' hbad)

/-! ## The advantage, up to the two bad events -/

/-- **The real advantage, up to the two bad events, in the game with the list.** For every
adversary within its budgets, the advantage is at most the probability that the game with the
list ends with a forgery, with no two commitments that collide and no opening asked after its
commitment, plus `Q * (Q / 2^256)` and `nC * (4 * (Q / 2^256))`. -/
theorem realAdvantage_le_logGame (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤
      Pr{let z ← worldRun S (logGame S A) ∅}[
          z.1.1 = true ∧ ¬ LogCollision S z.1.2.2.log ∧
            ¬ LogOpened S z.1.2.2.vals z.1.2.2.log] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  rw [realAdvantage_eq_run, ← logGame_run_forget S A ∅, prEvent_comp_map]
  refine (prEvent_le_prEvent_add_prEvent_and_not _
    (fun z : (Bool × ℕ × LogState S) × WCache S => z.1.1 = true)
    (fun z => LogCollision S z.1.2.2.log ∨ LogOpened S z.1.2.2.vals z.1.2.2.log)).trans ?_
  rw [add_comm, add_assoc]
  refine add_le_add (prEvent_mono_of_support _ _ _ fun z _ hz => ⟨hz.1, not_or.mp hz.2⟩) ?_
  exact (prEvent_or_le _ _ _).trans
    (add_le_add (logGame_collision_bound S A hA) (logGame_opening_bound S A hA))

/-! ## The number of the start query that opened a ceremony -/

/-- A step of the game with the list and the table, seen as a step of the honest party and the
table with the record of the start queries. -/
theorem tabLog_step_start (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (x : LogState S × WCache S) :
    (fun w : (World S + honestSpec S).Range t × (LogState S × WCache S) =>
        (w.1, ((w.2.1.hon, w.2.2), w.2.1.sr))) <$> ((tabOf S (logImpl S h lpk lsk)) t).run x =
      ((withRecord (gameImpl S h lpk lsk) (startUpdate S)) t).run ((x.1.hon, x.2), x.1.sr) := by
  obtain ⟨ls, c⟩ := x
  rw [recorded_step_eq, tabOf_step, logImpl_apply, worldRun_bind, Functor.map_map, map_bind,
    ← worldRun_logW_fst S h ((realImpl S h lpk lsk t).run ls.hon) ls.log c, bind_map_left]
  refine bind_congr fun y => ?_
  rw [worldRun_pure, map_pure]
  rcases t with w | q | sq <;> rfl

/-- **Every ceremony the honest party is in was opened by a start query below `nC`**, in the
game with the list. A program that starts at most `nC` ceremonies is run against the honest
party with the list, from the start. At the end, every ceremony in which round 1 was sent and
no fault occurred has the number of the start query that opened it, below `nC`. -/
theorem log_run_start_index (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {nC : ℕ}
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC) (lk : HLog S)
    (c : WCache S) :
    ∀ z ∈ support (worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run (LogState.init S lk)) c),
      ∀ n, cerLive S (z.1.2.hon.cer n) = true → ∃ i, z.1.2.sr.idx n = some i ∧ i < nC := by
  intro z hz n hn
  have hz' : (z.1.1, (z.1.2, z.2)) ∈
      support ((simulateQ (tabOf S (logImpl S h lpk lsk)) oa).run (LogState.init S lk, c)) := by
    rw [tabOf_run, support_map]
    exact ⟨z, hz, rfl⟩
  have e := simulateQ_run_map_state (tabOf S (logImpl S h lpk lsk))
    (withRecord (gameImpl S h lpk lsk) (startUpdate S))
    (fun x : LogState S × WCache S => ((x.1.hon, x.2), x.1.sr))
    (tabLog_step_start S h lpk lsk) oa (LogState.init S lk, c)
  have hz'' : (z.1.1, ((z.1.2.hon, z.2), z.1.2.sr)) ∈
      support ((simulateQ (withRecord (gameImpl S h lpk lsk) (startUpdate S)) oa).run
        ((HonestState.init S, c), ⟨fun _ => none, 0⟩)) := by
    have hinit : ((fun x : LogState S × WCache S => ((x.1.hon, x.2), x.1.sr))
        (LogState.init S lk, c)) = ((HonestState.init S, c), ⟨fun _ => none, 0⟩) := rfl
    rw [← hinit, ← e, support_map]
    exact ⟨_, hz', rfl⟩
  exact recorded_run_start_index S h lpk lsk oa hC c _ hz'' n hn

end Group101Proof
