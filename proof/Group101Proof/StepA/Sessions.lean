import Group101Proof.StepA.StepAMain

/-!
# A session has its pair on the list of signed pairs

`StepA/PlanRound2.md`, file 1 (the open goal G-a of `StepA/PlanRound1.md`). The bad event of
step A speaks of the sessions of the simulator, and the game of the record of signed pairs.
This file ties the two, for every scheme and with no hypothesis:

* `SessFrom`, `simSign_sessFrom`: after a signing query, a session has the pair that the
  session of its identifier had before, or the query is a `start` of that identifier with
  that pair and the identifier had no session;
* `r3After_shape`: what follows the check of a `round3` sets the session of the query and
  the flag, and nothing else;
* `Tracked`, `paper_run_tracked`: an identifier on the list of those used has a session, and
  a session has its pair on the list of signed pairs; every query of the second stage keeps
  the two;
* `simLast_sess_signed`: in every outcome of the simulated game with its last state, a
  session of the state has its pair on the list of signed pairs.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S} (F : RejShape S) (coin : ProbComp Bool)

/-! ## Where a session comes from -/

/-- **Where the sessions after a signing query come from**: a session has the pair that the
session of its identifier had, or the query is a `start` of that identifier with that pair
and the identifier had no session. -/
def SessFrom (q : SignQuery S) (s0 s1 : B32 → Option (SimSess S)) : Prop :=
  ∀ sid m c n ph, s1 sid = some ⟨m, c, n, ph⟩ →
    (∃ n' ph', s0 sid = some ⟨m, c, n', ph'⟩) ∨ (q = .start sid m c ∧ s0 sid = none)

theorem SessFrom.refl (q : SignQuery S) (s0 : B32 → Option (SimSess S)) : SessFrom q s0 s0 :=
  fun _ _ _ n ph h => Or.inl ⟨n, ph, h⟩

/-- The sessions after one session is set to the pair it had. -/
theorem SessFrom.of_eq {q : SignQuery S} {s0 s1 x : B32 → Option (SimSess S)} {sid0 : B32}
    {msg : S.Msg} {ctx : S.Ctx} {n0 : ℕ} {ph0 : SimPhase S}
    (h1 : s1 = Function.update x sid0 (some ⟨msg, ctx, n0, ph0⟩)) (hx : x = s0)
    (h0 : ∃ n' ph', s0 sid0 = some ⟨msg, ctx, n', ph'⟩) : SessFrom q s0 s1 := by
  subst hx
  subst h1
  intro sid m c n ph h
  rcases eq_or_ne sid sid0 with e | hne
  · rw [e, Function.update_self] at h
    cases h
    rw [e]
    exact Or.inl h0
  · rw [Function.update_of_ne hne] at h
    exact Or.inl ⟨n, ph, h⟩

/-- **What follows the check of a `round3`** sets the session of the query, keeps its pair,
may raise the flag, and changes nothing else. -/
theorem r3After_shape (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (found : Option (Party → Slot S → S.Rk)) (w' : Party → Slot S → S.Rk)
    (z0 : Slot S → Option S.Mask) (r : Bool × SimState H)
    (z : Option (Slot S → Option S.Resp) × SimState H)
    (hz : z ∈ support (r3After F sid msg ctx n found w' z0 r)) :
    (∃ ph, z.2.sess = Function.update r.2.sess sid (some ⟨msg, ctx, n, ph⟩) ∧
        (ph = .closed ∨ ∃ w zs, ph = .responded w zs)) ∧
      z.2.tab = r.2.tab ∧ z.2.asked = r.2.asked ∧ z.2.muSeen = r.2.muSeen ∧
      z.2.key = r.2.key ∧ (r.2.failed = true → z.2.failed = true) := by
  unfold r3After at hz
  split at hz
  · split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact ⟨⟨_, rfl, Or.inr ⟨_, _, rfl⟩⟩, rfl, rfl, rfl, rfl, id⟩
      · rw [mem_pure_eq hz]
        exact ⟨⟨_, rfl, Or.inl rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rw [mem_pure_eq hz]
      exact ⟨⟨_, rfl, Or.inl rfl⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [mem_pure_eq hz]
    exact ⟨⟨_, rfl, Or.inl rfl⟩, rfl, rfl, rfl, rfl, id⟩

/-- **Where the sessions after a signing query of the simulator come from.** -/
theorem simSign_sessFrom (q : SignQuery S) (st : SimState H)
    (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSign H F coin q).run st)) : SessFrom q st.sess z.2.sess := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) q).run st) at hz
  cases q with
  | start sid msg ctx =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
      obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      intro sid' m c' n ph h
      change Function.update st.sess sid (some ⟨msg, ctx, 1, .committed c⟩) sid' = _ at h
      rcases eq_or_ne sid' sid with e | hne
      · rw [e, Function.update_self] at h
        cases h
        rw [e]
        exact Or.inr ⟨rfl, hs⟩
      · rw [Function.update_of_ne hne] at h
        exact Or.inl ⟨n, ph, h⟩
    · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
      rw [mem_pure_eq hz]
      exact SessFrom.refl _ _
  | next sid =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_next_none F _ sid st hs] at hz
      rw [mem_pure_eq hz]
      exact SessFrom.refl _ _
    · obtain ⟨m0, c0, n0, ph0⟩ := v
      by_cases hlt : n0 < S.maxAttempts
      · rw [simSignD_next_some F _ sid st _ hs hlt] at hz
        obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact SessFrom.of_eq (n0 := n0 + 1) (ph0 := .committed c) rfl rfl ⟨n0, ph0, hs⟩
      · rw [simSignD_next_last F _ sid st _ hs hlt] at hz
        rw [mem_pure_eq hz]
        exact SessFrom.of_eq (n0 := n0) (ph0 := .closed) rfl rfl ⟨n0, ph0, hs⟩
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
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
        obtain ⟨g, u, ph0, -, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2
          (fun s => (d s).1) (ownOf H F k d) (fun s => (d s).2.1) r
        rw [e]
        refine SessFrom.of_eq rfl ?_ ⟨n, _, hs⟩
        rw [foldl_writeAt_sess, simHash_sess H _ _ r hr]
        rfl
      · rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf] at hz
        unfold round2Lost at hz
        obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact SessFrom.of_eq rfl rfl ⟨n, _, hs⟩
    · rw [simSignD_round2_none H F _ sid cmt st hc] at hz
      rw [mem_pure_eq hz]
      exact SessFrom.refl _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hs⟩ := hc
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨⟨ph, e, -⟩, -⟩ := r3After_shape F sid msg ctx n found _ z0 r z hz
      exact SessFrom.of_eq e (simBase_sess H _ st r hr) ⟨n, _, hs⟩
    · rw [simSignD_round3_none F _ sid w st hc] at hz
      rw [mem_pure_eq hz]
      exact SessFrom.refl _ _
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact SessFrom.of_eq rfl (simBase_sess H _ st r hr) ⟨n, _, hs⟩
    · rw [simSignD_finish_none F _ sid zz st hc] at hz
      rw [mem_pure_eq hz]
      exact SessFrom.refl _ _

/-- After a `start` the identifier of the query has a session. -/
theorem simSign_start_sess (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (st : SimState H)
    (z : Option B32 × SimState H)
    (hz : z ∈ support ((simSign H F coin (.start sid msg ctx)).run st)) :
    z.2.sess sid ≠ none := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) (.start sid msg ctx)).run st) at hz
  rcases hs : st.sess sid with _ | v
  · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
    obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change Function.update st.sess sid (some ⟨msg, ctx, 1, .committed c⟩) sid ≠ none
    rw [Function.update_self]
    exact fun h => by cases h
  · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
    rw [mem_pure_eq hz, hs]
    exact fun h => by cases h

/-! ## The record and the sessions -/

/-- **The record of the game against the sessions of the simulator**: an identifier on the
list of those used has a session, and a session has its pair on the list of signed pairs. -/
def Tracked (s : SimTrack S × SimState H) : Prop :=
  (∀ sid ∈ s.1.used, s.2.sess sid ≠ none) ∧
    ∀ sid m c n ph, s.2.sess sid = some ⟨m, c, n, ph⟩ → (m, c) ∈ s.1.signed

/-- The record after a query keeps the pairs it held. -/
theorem after_signed_mono (tr : SimTrack S) (q : SignQuery S) (p : S.Msg × S.Ctx)
    (hp : p ∈ tr.signed) : p ∈ (tr.after q).signed := by
  cases q with
  | start sid msg ctx =>
    change p ∈ (if sid ∈ tr.used then tr else ⟨sid :: tr.used, (msg, ctx) :: tr.signed⟩).signed
    split
    · exact hp
    · exact List.mem_cons_of_mem _ hp
  | next sid => exact hp
  | round2 sid cmt => exact hp
  | round3 sid w => exact hp
  | finish sid zz => exact hp

/-- An identifier on the list after a query was on the list, or the query is a `start` of
it. -/
theorem after_used_from (tr : SimTrack S) (q : SignQuery S) (sid : B32)
    (h : sid ∈ (tr.after q).used) : sid ∈ tr.used ∨ ∃ msg ctx, q = .start sid msg ctx := by
  cases q with
  | start sid0 msg ctx =>
    change sid ∈ (if sid0 ∈ tr.used then tr else
      ⟨sid0 :: tr.used, (msg, ctx) :: tr.signed⟩).used at h
    split at h
    · exact Or.inl h
    · rcases List.mem_cons.1 h with e | h'
      · exact Or.inr ⟨msg, ctx, by rw [e]⟩
      · exact Or.inl h'
  | next sid0 => exact Or.inl h
  | round2 sid0 cmt => exact Or.inl h
  | round3 sid0 w => exact Or.inl h
  | finish sid0 zz => exact Or.inl h

/-- The record after a `start` of an identifier that was not used holds the pair. -/
theorem after_start_signed (tr : SimTrack S) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (h : sid ∉ tr.used) : (msg, ctx) ∈ (tr.after (.start sid msg ctx)).signed := by
  change (msg, ctx) ∈ (if sid ∈ tr.used then tr else
    ⟨sid :: tr.used, (msg, ctx) :: tr.signed⟩).signed
  rw [ite_eq_right h]
  exact List.mem_cons_self

/-- One query on the simulator's oracles leaves the sessions as they are. -/
theorem simBase_step_sess (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (z : (unifSpec + S.roSpec).Range t × SimState H)
    (hz : z ∈ support ((simBase H t).run st)) : z.2.sess = st.sess := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    rfl
  · exact simHash_sess H t st z hz

/-- **Every query of the second stage keeps the record tied to the sessions.** -/
theorem paper_run_tracked (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (hs : Tracked s) (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (paperSim H F coin) t).run s)) : Tracked z.2 := by
  rcases t with t | q
  · have hz' : z ∈ support ((fun a : (unifSpec + S.roSpec).Range t × SimState H =>
        ((a.1, (s.1, a.2)) : (unifSpec + S.roSpec).Range t × (SimTrack S × SimState H))) <$>
        (simBase H t).run s.2) := by
      rw [← paper_run_inl H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    have e := simBase_step_sess t s.2 a ha
    refine ⟨fun sid h => ?_, fun sid m c n ph h => ?_⟩
    · change a.2.sess sid ≠ none
      rw [e]
      exact hs.1 sid h
    · change a.2.sess sid = _ at h
      rw [e] at h
      exact hs.2 sid m c n ph h
  · have hz' : z ∈ support ((fun a : (signSpec S).Range q × SimState H =>
        ((a.1, (s.1.after q, a.2)) : (signSpec S).Range q × (SimTrack S × SimState H))) <$>
        (simSign H F coin q).run s.2) := by
      rw [← paper_run_inr H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    have hext := simSign_ext H F coin q s.2 a ha
    refine ⟨fun sid h => ?_, fun sid m c n ph h => ?_⟩
    · change sid ∈ (s.1.after q).used at h
      change a.2.sess sid ≠ none
      rcases after_used_from s.1 q sid h with h' | ⟨msg, ctx, rfl⟩
      · have h0 := hs.1 sid h'
        rcases hv : s.2.sess sid with _ | ⟨m0, c0, n0, ph0⟩
        · exact absurd hv h0
        · obtain ⟨n', ph', e⟩ := hext.sess sid m0 c0 n0 ph0 hv
          rw [e]
          exact fun h => by cases h
      · exact simSign_start_sess F coin sid msg ctx s.2 a ha
    · change a.2.sess sid = _ at h
      change (m, c) ∈ (s.1.after q).signed
      rcases simSign_sessFrom F coin q s.2 a ha sid m c n ph h with ⟨n', ph', h0⟩ | ⟨rfl, h0⟩
      · exact after_signed_mono s.1 q _ (hs.2 sid m c n' ph' h0)
      · exact after_start_signed s.1 sid m c fun hu => hs.1 sid hu h0

/-! ## The end of the simulated game -/

variable (H)

/-- **In every outcome of the simulated game with its last state, a session of the state has
its pair on the list of signed pairs** (the open goal G-a of `StepA/PlanRound1.md`). No
hypothesis. -/
theorem simLast_sess_signed (A : IdealAdversary S) (rho : B32) (t : S.Rk)
    (w : Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H))
    (hw : w ∈ support (simLast H F coin A rho t)) :
    ∀ sid m c n ph, w.2.2.sess sid = some ⟨m, c, n, ph⟩ → (m, c) ∈ w.2.1.2.signed := by
  unfold simLast at hw
  obtain ⟨z, hz, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have h0 : Tracked ((⟨[], []⟩ : SimTrack S),
      ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H)) := by
    refine ⟨fun sid h => absurd h List.not_mem_nil, fun sid m c n ph h => ?_⟩
    change z.2.sess sid = _ at h
    rw [simBase_sess H _ _ z hz] at h
    cases h
  have hy' := OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (paperSim H F coin)) (Tracked (H := H))
    (fun q s hs z hz => paper_run_tracked F coin q s hs z hz) _ h0 y hy
  intro sid m c n ph h
  change v.2.sess sid = _ at h
  rw [simBase_sess H _ _ v hv] at h
  exact hy'.2 sid m c n ph h

end Group101Proof
