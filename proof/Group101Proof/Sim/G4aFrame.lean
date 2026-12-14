import Group101Proof.Sim.G4MarkSum

/-!
# What every step of the game G4a leaves: the key, and the table on its list

`Sim/Plan.md`, section 5, game G4, goals (m3) and (m4). Two facts about a state of the game
G4a are needed where a run is stopped: the key that the signer was told is the key it was
told at the start, and every input of the table is on the list of the inputs asked. Both
are kept by every step:

* `KL`, `KL.refl`, `KL.trans`: a state and a later state with the same key, in which the
  table is on its list if it was;
* `hash4a_kl`, `base4a_kl`, `base4a_run_kl`: a hash query and a public operation of the
  scheme on the oracles of G4a;
* `sign3_open_kl`, `round2A_kl`, `round3B_kl`, `finishB_kl`, `sign4a_kl`: the signing
  queries;
* `sim4a_kl`, `implM_mem_proj`, `implM_kl`: a query of the adversary, against the signer of
  G4a and against the handler with marks.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **A state and a later state**: the key the signer was told is the same, and every input
of the table is on the list of the inputs asked if it was so before. -/
def KL (y z : G3St H) : Prop :=
  z.g.st.key = y.g.st.key ∧ (Listed H y.g.st → Listed H z.g.st)

variable {H}

theorem KL.refl (y : G3St H) : KL H y y := ⟨rfl, id⟩

theorem KL.trans {x y z : G3St H} (h1 : KL H x y) (h2 : KL H y z) : KL H x z :=
  ⟨h2.1.trans h1.1, fun h => h2.2 (h1.2 h)⟩

variable (H)

/-- A hash query of G4a. -/
theorem hash4a_kl (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : KL H y z.2 := by
  rcases hash4a_cases H t y z hz with h | ⟨-, -, e⟩
  · have b := hash3_base3 H t y z h
    exact ⟨b.key, b.listed⟩
  · rw [e]
    obtain ⟨g1, -, -, -, -, -, -, g8⟩ := fresh3_frame H (y.dropP t) t z.1
    refine ⟨g1, fun hL t' ht' => ?_⟩
    rw [g8]
    rcases eq_or_ne t' t with e' | hne
    · rw [e']
      exact List.mem_cons_self
    · rw [fresh3_tab_ne H (y.dropP t) hne z.1] at ht'
      exact List.mem_cons_of_mem _ (hL t' ht')

/-- One query on the oracles of G4a. -/
theorem base4a_kl (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base4a H t).run y)) :
    KL H y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact KL.refl y
  · exact hash4a_kl H t y z hz

/-- A public operation of the scheme on the oracles of G4a. -/
theorem base4a_run_kl {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) : KL H y z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base4a H) (fun y' => KL H y y') (fun t s hs w hw => hs.trans (base4a_kl H t s w hw))
    oa (KL.refl y) z hz

/-- A `start` or a `next` of G3. -/
theorem sign3_open_kl (p : S.Piece) (q : SignQuery S) (hq : q.startsAttempt = true)
    (y : G3St H) (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H true p q y)) :
    KL H y z.2 := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, fun hL => hL⟩
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, fun hL => hL⟩
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, fun hL => hL⟩
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, fun hL => hL⟩
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, fun hL => hL⟩
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid zz => cases hq

/-- A `round2` of G4a. -/
theorem round2A_kl (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (z : Option (Slot S → S.Rk) × G3St H) (hz : z ∈ support (round2A H true p sid cmt y)) :
    KL H y z.2 := by
  change z ∈ support (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>=
    fun seed => core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) at hz
  obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  unfold core2 at hw
  obtain ⟨r0, hr0, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [mem_pure_eq hw] at hr
  have h0 : KL H y r0.2 := by
    by_cases hcs : ∃ k msg ctx n0 c0, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n0, .committed c0⟩
    · obtain ⟨k, msg, ctx, n0, c0, hk, hs⟩ := hcs
      rw [sign3_r2_some H p sid cmt y k msg ctx n0 c0 hk hs] at hr0
      obtain ⟨hd, -, hr0⟩ := (mem_support_bind_iff _ _ _).mp hr0
      rw [mem_pure_eq hr0]
      exact ⟨rfl, fun hL => (writeAt_listed H _ _ y.g.st hL).1⟩
    · rw [sign3_r2_none H p sid cmt y hcs] at hr0
      rw [mem_pure_eq hr0]
      exact ⟨rfl, fun hL => hL⟩
  have e1 := dropWritten_st H r0.1 r0.2
  have e2 := (sideStepV_loose H seed sid r0.1 (dropWritten H r0.1 r0.2) r hr).1
  refine ⟨?_, fun hL => ?_⟩
  · change r.2.g.st.key = y.g.st.key
    rw [e2, e1]
    exact h0.1
  · change Listed H r.2.g.st
    rw [e2, e1]
    exact h0.2 hL

/-- A `round3` of G4a. -/
theorem round3B_kl (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) : KL H y z.2 := by
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hc
    rw [round3B_some H p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkept] at hz
    unfold r3Form at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_kl H _ y r hr
    unfold r3Rest at hz
    split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact ⟨s1.1, fun hL => s1.2 hL⟩
      · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have s2 := base4a_run_kl H _ _ z1 hz1
        rw [mem_pure_eq hz]
        exact ⟨s2.1.trans s1.1, fun hL => s2.2 (s1.2 hL)⟩
    · rw [mem_pure_eq hz]
      exact ⟨s1.1, fun hL => s1.2 hL⟩
  · rw [round3B_else H p sid w y hc] at hz
    rw [mem_pure_eq hz]
    exact ⟨rfl, fun hL => hL⟩

/-- A `finish` of G4a. -/
theorem finishB_kl (sid : B32) (zz : Party → Slot S → Option S.Resp) (y : G3St H)
    (z : Option S.Sig × G3St H) (hz : z ∈ support (finishB (base4a H) sid zz y)) :
    KL H y z.2 := by
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid zz y k msg ctx n w zOwn hk hs] at hz
    unfold finForm at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_kl H _ y r hr
    rw [mem_pure_eq hz]
    exact ⟨s1.1, fun hL => s1.2 hL⟩
  · rw [finishB_else H sid zz y hc] at hz
    rw [mem_pure_eq hz]
    exact ⟨rfl, fun hL => hL⟩

/-- **A signing query of G4a.** -/
theorem sign4a_kl (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4a H true p q y)) :
    KL H y z.2 := by
  cases q with
  | start sid msg ctx => exact sign3_open_kl H p _ rfl y z hz
  | next sid => exact sign3_open_kl H p _ rfl y z hz
  | round2 sid cmt => exact round2A_kl H p sid cmt y z hz
  | round3 sid w => exact round3B_kl H p sid w y z hz
  | finish sid zz => exact finishB_kl H sid zz y z hz

/-- **A query of the adversary against the signer of G4a.** -/
theorem sim4a_kl (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4a H true p) t).run s)) : KL H s.2 w.2.2 := by
  rcases t with t | q
  · rw [sim4a_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact base4a_kl H t s.2 a ha
  · rw [sim4a_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign4a_kl H p q s.2 a ha

/-- A step of the handler with marks, seen without the marks, is a step of the signer of
G4a. -/
theorem implM_mem_proj (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) :
    (w.1, w.2.1) ∈ support ((simRunImpl (sim4a H true p) t).run s.1) := by
  rw [← implM_proj H p t s, support_map]
  exact ⟨w, hw, rfl⟩

/-- **A query of the adversary against the handler with marks.** -/
theorem implM_kl (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) : KL H s.1.2 w.2.1.2 :=
  sim4a_kl H p t s.1 (w.1, w.2.1) (implM_mem_proj H p t s w hw)

end Group101Proof
