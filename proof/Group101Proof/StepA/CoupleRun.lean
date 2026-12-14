import Group101Proof.StepA.CoupleSign

/-!
# A query of the adversary on the two sides, and the verification

`StepA/PlanRound1.md`, file 3, third part.

* `main_cpl`: one query of the adversary's second stage, against the simulator with the record
  of sessions and against the forger with the oracle of the game, from related states;
* `StepBad msg ctx st`: the bad event of step A, on a state of the simulator, for the pair of a
  forgery: the message-hash input of the pair is of the kind the simulator writes; or the value
  of the message hash that the table holds for the pair is the value it holds for the pair of
  a session;
* `verify_rel`: under `VerifyShape`, the verification of a forgery on the simulator's oracles
  and on the oracle of the game, from related states, compare until the flag or `StepBad`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- A function of the outcome of the first program only. -/
theorem RelLe.map_left {σ τ α β σ' : Type} {R : σ → τ → Prop} {bad : σ → Prop}
    {mx : ProbComp (α × σ)} {my : ProbComp (β × τ)} {R' : σ' → τ → Prop} {bad' : σ' → Prop}
    (u : α × σ → β × σ')
    (h : ∀ (F' : α × σ → ProbComp Prop) (G' : β × τ → ProbComp Prop),
      (∀ z, bad z.2 → prEvent (F' z) = 0) →
      (∀ a s t, (a, s) ∈ support mx → ¬bad s → R s t →
        prEvent (F' (a, s)) ≤ prEvent (G' ((u (a, s)).1, t))) →
      prEvent (mx >>= F') ≤ prEvent (my >>= G'))
    (hbad : ∀ z, bad z.2 → bad' (u z).2)
    (hu : ∀ a s t, (a, s) ∈ support mx → ¬bad s → R s t → ¬bad' (u (a, s)).2 →
      R' (u (a, s)).2 t) :
    RelLe R' bad' (u <$> mx) my := fun F' G' hF hFG => by
  rw [bind_map_left]
  refine h (fun z => F' (u z)) G' (fun z hz => hF _ (hbad z hz)) fun a s t hm hs hR => ?_
  by_cases hb : bad' (u (a, s)).2
  · rw [hF _ hb]
    exact zero_le
  · exact hFG (u (a, s)).1 (u (a, s)).2 t (by rw [support_map]; exact ⟨(a, s), hm, rfl⟩) hb
      (hu a s t hm hs hR hb)

/-- A comparison under a relation is a comparison under a weaker relation. -/
theorem RelLe.weaken {σ τ α : Type} {R R' : σ → τ → Prop} {bad : σ → Prop}
    {mx : ProbComp (α × σ)} {my : ProbComp (α × τ)} (h : RelLe R bad mx my)
    (hR : ∀ s t, R s t → R' s t) : RelLe R' bad mx my := fun F' G' hF hFG =>
  h F' G' hF fun a s t hm hs hr => hFG a s t hm hs (hR s t hr)

/-! ## One query of the adversary -/

/-- A sampling or hash query of the adversary against the simulator, written out. -/
theorem paper_run_inl (t : (unifSpec + S.roSpec).Domain) (s : SimTrack S × SimState H) :
    (simRunImpl (paperSim H F coin) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × SimState H => (a.1, (s.1, a.2))) <$>
        (simBase H t).run s.2 := by
  rcases t with n | t
  · change flatSt <$> ((fun a => (a, s.2)) <$>
        (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2)) =
      (fun a : (unifSpec + S.roSpec).Range (Sum.inl n) × SimState H => (a.1, (s.1, a.2))) <$>
        ((fun a => (a, s.2)) <$> (liftM (unifSpec.query n) : ProbComp _))
    simp only [Functor.map_map, map_bind, bind_map_left, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · change flatSt <$> ((simHash H t).run s.2 >>= fun a => pure ((a.1, s.1), a.2)) =
      (fun a : (unifSpec + S.roSpec).Range (Sum.inr t) × SimState H => (a.1, (s.1, a.2))) <$>
        (simHash H t).run s.2
    simp only [map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl

/-- A signing query of the adversary against the simulator, written out. -/
theorem paper_run_inr (q : SignQuery S) (s : SimTrack S × SimState H) :
    (simRunImpl (paperSim H F coin) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × SimState H => (a.1, (s.1.after q, a.2))) <$>
        (simSign H F coin q).run s.2 := by
  change flatSt <$> ((simSign H F coin q).run s.2 >>= fun a =>
    pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- **The state after a query of the adversary comes after the state before.** -/
theorem paper_run_ext (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (paperSim H F coin) t).run s)) : Ext H s.2 z.2.2 := by
  rcases t with t | q
  · have hz' : z ∈ support ((fun a : (unifSpec + S.roSpec).Range t × SimState H =>
        ((a.1, (s.1, a.2)) : (unifSpec + S.roSpec).Range t × (SimTrack S × SimState H))) <$>
        (simBase H t).run s.2) := by
      rw [← paper_run_inl H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    exact simBase_step_ext t s.2 a ha
  · have hz' : z ∈ support ((fun a : (signSpec S).Range q × SimState H =>
        ((a.1, (s.1.after q, a.2)) : (signSpec S).Range q × (SimTrack S × SimState H))) <$>
        (simSign H F coin q).run s.2) := by
      rw [← paper_run_inr H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    exact simSign_ext H F coin q s.2 a ha

/-- The relation of the two sides in the second stage: the forger's state is the simulator's,
the table of the game stands to it as `Cpl` says, and the key told is `k₀`. -/
def StepRel (k₀ : SimKey S) :
    SimTrack S × SimState H → SimState H × S.roSpec.QueryCache → Prop :=
  fun s p => p.1 = s.2 ∧ Cpl H s.2 p.2 ∧ s.2.key = some k₀

/-- **One query of the adversary on the two sides**, from related states: against the
simulator with the record of sessions, and against the forger with the oracle of the game. -/
theorem main_cpl (k₀ : SimKey S) (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (s' : SimState H × S.roSpec.QueryCache) (hR : StepRel H k₀ s s') :
    RelLe (StepRel H k₀) (fun s : SimTrack S × SimState H => s.2.failed = true)
      ((simRunImpl (paperSim H F coin) t).run s)
      ((runImpl H (fwdImpl H F coin) t).run s') := by
  obtain ⟨st', G⟩ := s'
  obtain ⟨e, hC, hk⟩ := hR
  dsimp only at e
  subst e
  rcases t with t | q
  · rw [paper_run_inl]
    change RelLe _ _ _ (fr H ((fwdBase H t).run s.2) G)
    refine RelLe.map_left _ (base_cpl t s.2 G hC) (fun _ h => h) fun a x1 y1 hm _ h1 _ => ?_
    exact ⟨h1.1, h1.2, (simBase_step_ext t s.2 (a, x1) hm).key.trans hk⟩
  · rw [paper_run_inr]
    change RelLe _ _ _ (fr H ((fwdSign H F coin q).run s.2) G)
    refine RelLe.map_left _ (sign_cpl H F coin q s.2 G hC) (fun _ h => h)
      fun a x1 y1 hm _ h1 _ => ?_
    exact ⟨h1.1, h1.2, (simSign_ext H F coin q s.2 (a, x1) hm).key.trans hk⟩

/-! ## The bad event, and the verification -/

/-- **The bad event of step A**, on a state of the simulator, for the pair of a forgery. Under
the key the simulator was told: the message-hash input of the pair is of the kind the
simulator writes; or the value of the message hash that the table holds for the pair is the
value it holds for the pair of a session. -/
def StepBad (msg : S.Msg) (ctx : S.Ctx) (st : SimState H) : Prop :=
  ∃ k, st.key = some k ∧ (Wk H st (H.muIn k.tr msg ctx) ∨
    ∃ sid msg' ctx' n ph a a', st.sess sid = some ⟨msg', ctx', n, ph⟩ ∧
      st.tab (H.muIn k.tr msg ctx) = some a ∧ st.tab (H.muIn k.tr msg' ctx') = some a' ∧
        H.muRead k.tr msg ctx a = H.muRead k.tr msg' ctx' a')

/-- The bad state of the verification: the flag is up, or `StepBad` holds. -/
def VerBad (msg : S.Msg) (ctx : S.Ctx) (st : SimState H) : Prop :=
  st.failed = true ∨ StepBad H msg ctx st

variable {H}

/-- The bad state of the verification stays in a later state. -/
theorem VerBad.ext {msg : S.Msg} {ctx : S.Ctx} {st st' : SimState H} (h : VerBad H msg ctx st)
    (he : Ext H st st') : VerBad H msg ctx st' := by
  by_cases hf : st'.failed = true
  · exact Or.inl hf
  · rcases h with h | ⟨k, hk, h⟩
    · exact absurd (he.flag h) hf
    · refine Or.inr ⟨k, he.key.trans hk, ?_⟩
      rcases h with h | ⟨sid, msg', ctx', n, ph, a, a', hs, ha, ha', e⟩
      · exact Or.inl (h.ext he hf)
      · obtain ⟨n', ph', hs'⟩ := he.sess sid msg' ctx' n ph hs
        exact Or.inr ⟨sid, msg', ctx', n', ph', a, a', hs', he.tab hf _ _ ha,
          he.tab hf _ _ ha', e⟩

variable (H)

/-- The challenge hash at one value of the message hash, on the simulator's table. -/
def chalSim (mu : H.Mu) : QueryImpl (chalSpec H) (StateT (SimState H) ProbComp) :=
  ⟨fun hi st => (fun r => (H.seedRead mu hi r.1, r.2)) <$> (simHash H (H.chalIn mu hi)).run st⟩

/-- The challenge hash at one value of the message hash, on the table of the game. -/
def chalRO (mu : H.Mu) : QueryImpl (chalSpec H) (StateT S.roSpec.QueryCache ProbComp) :=
  ⟨fun hi G => (fun r => (H.seedRead mu hi r.1, r.2)) <$>
    (S.roSpec.randomOracle (H.chalIn mu hi)).run G⟩

variable {H}

/-- A run of challenge-hash queries on the simulator's table: the state after comes after. -/
theorem chalSim_ext (mu : H.Mu) {α : Type} (c : OracleComp (chalSpec H) α) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (chalSim H mu) c).run st)) :
    Ext H st z.2 := by
  induction c using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [mem_pure_eq hz]
    exact Ext.refl st
  | query_bind hi k ih =>
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    change w ∈ support ((fun r => (H.seedRead mu hi r.1, r.2)) <$>
      (simHash H (H.chalIn mu hi)).run st) at hw
    rw [support_map] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact (simHash_ext _ st r hr).1.trans (ih _ _ hz)

/-- **A hash query on the simulator's table and on the table of the game**, from related
tables, at an input that is not held by the first alone. -/
theorem hash_ro (t : S.ιRO) (st : SimState H) (G : S.roSpec.QueryCache) (hC : Cpl H st G)
    (hnw : st.tab t ≠ none → G t = none → False) :
    RelLe (fun (s : SimState H) (g : S.roSpec.QueryCache) => Cpl H s g)
      (fun s : SimState H => s.failed = true) ((simHash H t).run st)
      ((S.roSpec.randomOracle t).run G) := by
  cases ht : st.tab t with
  | none =>
    rw [simHash_of_none H t st ht, ro_run_none t G (hC.none_none t ht)]
    refine RelLe.bind_same _ fun u _ => ?_
    exact RelLe.pure _ _ _ fun hb => hC.draw t ht u hb
  | some v =>
    cases hG : G t with
    | none => exact absurd hG fun h => hnw (by rw [ht]; exact fun h' => by cases h') h
    | some v' =>
      have e : v' = v := by
        have h := hC.sub t v' hG
        rw [ht] at h
        exact (Option.some.inj h).symm
      subst e
      rw [simHash_of_some H t st v' ht, QueryImpl.withCaching_run_some _ hG]
      exact RelLe.pure _ _ _ fun _ => hC

end Group101Proof
