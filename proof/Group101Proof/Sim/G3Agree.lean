import Group101Proof.Sim.G3Steps

/-!
# The game G3 and the game that still answers agree until the flag

`Sim/Plan.md`, section 5, game G3. The game `g3Run` refuses at `round3` where the three
hashes open with vectors that are not the vectors found; the game `g3xRun` still answers
there. Both raise the flag `late` at that step, so they are one program until the flag of G3
is raised. This file proves it:

* `FlagLe`: no flag of the first state is lost in the second; `FlagLe.see`, `FlagLe.reveal`,
  `FlagLe.keep`, `sign3_flagLe`, `sim3_mono`: every step keeps a raised flag raised;
* `sign3_agree`, `sim3_agree`, `sim3_run_agree`: a signing query, a query of the adversary
  and the second stage, from a state with the flag down;
* `g3x_g3_agree`: every event of the outcome and of the last state has the same probability
  in the two games, jointly with a last state in which the flag is down;
* `g3x_good_eq_g3`, `g3x_flag_eq_g3`: the two games are won with the flag down equally
  often, and the flag is raised equally often in both.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- **The bad state of the games on the state `G3St`**: the flag of G3 is raised. -/
def Bad3 (y : G3St H) : Prop := y.flag = true

/-- No flag of `y` is lost in `y'`. -/
def FlagLe (y y' : G3St H) : Prop :=
  (y.g.bad = true → y'.g.bad = true) ∧ (y.hit = true → y'.hit = true) ∧
    (y.late = true → y'.late = true)

/-- A raised flag of G3 stays raised where no flag is lost. -/
theorem FlagLe.bad {y y' : G3St H} (h : FlagLe y y') (hy : Bad3 y) : Bad3 y' := by
  unfold Bad3 G3St.flag at hy ⊢
  rcases hb : y.g.bad with _ | _
  · rcases hh : y.hit with _ | _
    · rcases hl : y.late with _ | _
      · rw [hb, hh, hl] at hy
        cases hy
      · rw [h.2.2 hl]
        exact Bool.or_true _
    · rw [h.2.1 hh, Bool.or_true]
      rfl
  · rw [h.1 hb]
    rfl

/-- A hash query and a public operation of the scheme lose no flag. -/
theorem Base3.flagLe {y y' : G3St H} (h : Base3 y y') : FlagLe y y' :=
  ⟨fun hb => h.bad.trans hb, h.hit, fun hl => h.late.trans hl⟩

/-- A value noted loses no flag, when the state of G2 after the step loses none. -/
theorem FlagLe.see (y : G3St H) (o : Option B32) (g' : G2St H)
    (hb : y.g.bad = true → g'.bad = true) : FlagLe y (y.see o g') := by
  rcases o with _ | v
  · exact ⟨hb, id, id⟩
  · refine ⟨hb, fun hh => ?_, id⟩
    change (y.hit || decide (v ∈ y.seen)) = true
    rw [hh]
    rfl

/-- What is noted at a `round2` loses no flag. -/
theorem FlagLe.reveal (y : G3St H) (sid : B32) (cmt : Party → B32) (o : Option (Slot S → S.Rk))
    (g' : G2St H) (hb : y.g.bad = true → g'.bad = true) : FlagLe y (y.reveal sid cmt o g') := by
  unfold G3St.reveal
  split <;> exact ⟨hb, id, id⟩

/-- A state with the flag of G2 of `y` kept loses no flag of `y`, when it loses neither of the
two others. -/
theorem FlagLe.keep (y x : G3St H) (hh : y.hit = true → x.hit = true)
    (hl : y.late = true → x.late = true) : FlagLe y (y.keep x) := by
  refine ⟨fun hb => ?_, hh, hl⟩
  change (y.g.bad || x.g.bad) = true
  rw [hb]
  rfl

/-- What a step of G2 with something noted beside gives: what the step gives, with the
note. -/
theorem mem_map_note {α : Type} (m : ProbComp (α × G2St H)) (f : α × G2St H → G3St H)
    (z : α × G3St H) (hz : z ∈ support ((fun r : α × G2St H => (r.1, f r)) <$> m)) :
    ∃ r ∈ support m, z = (r.1, f r) := by
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, rfl⟩

variable (H)

/-- What a signing query of G2 gives: a state with the flag of G2 of the state before kept. -/
theorem signG_bad (p : S.Piece) (q : SignQuery S) (x : G2St H)
    (r : (signSpec S).Range q × G2St H) (hr : r ∈ support (signG H p q x)) :
    x.bad = true → r.2.bad = true := fun hb => keepBad_mono _ x hb r hr

/-- **A signing query of G3, and of the game that still answers, loses no flag.** -/
theorem sign3_flagLe (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    FlagLe y z.2 := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact FlagLe.see y r.1 r.2 (signG_bad H p _ y.g r hr)
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact FlagLe.see y r.1 r.2 (signG_bad H p _ y.g r hr)
  | round2 sid cmt =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    exact FlagLe.reveal y sid cmt r.1 r.2 (signG_bad H p _ y.g r hr)
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact FlagLe.keep y _ b1.hit fun hl => by
            change (r.2.late || !false) = true
            exact Bool.or_true _
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_base3 H _ _ z1 hz1
          rw [mem_pure_eq hz]
          refine FlagLe.keep y _ (fun hh => b2.hit (b1.hit hh)) fun hl => ?_
          refine b2.late.trans ?_
          change (r.2.late || _) = true
          rw [b1.late, hl]
          rfl
      · rw [mem_pure_eq hz]
        exact FlagLe.keep y _ b1.hit fun hl => b1.late.trans hl
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact FlagLe.keep y y id id
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      rw [mem_pure_eq hz]
      exact FlagLe.keep y _ b1.hit fun hl => b1.late.trans hl
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact FlagLe.keep y y id id

/-- A public operation of the scheme on the oracles of G3 keeps a raised flag raised. -/
theorem base3_run_mono {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hy : Bad3 y) (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    Bad3 z.2 :=
  (base3_run_base3 H oa y z hz).flagLe.bad hy

/-- **One query of the adversary against either signer keeps a raised flag raised.** -/
theorem sim3_mono (strict : Bool) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G3St H) (hs : Bad3 s.2)
    (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim3 H strict p) t).run s)) : Bad3 z.2.2 := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact (base3_base3 H t s.2 a ha).flagLe.bad hs
  · rw [sim3_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact (sign3_flagLe H strict p q s.2 a ha).bad hs

/-- **A signing query of the game that still answers and of G3**, from any state: the two
give every event the same probability jointly with a state in which the flag is down. -/
theorem sign3_agree (p : S.Piece) (q : SignQuery S) (y : G3St H) :
    AgreeG (fun z : (signSpec S).Range q × G3St H => Bad3 z.2) (sign3 H false p q y)
      (sign3 H true p q y) := by
  cases q with
  | start sid msg ctx => exact AgreeG.refl _ _
  | next sid => exact AgreeG.refl _ _
  | round2 sid cmt => exact AgreeG.refl _ _
  | finish sid zz => exact AgreeG.refl _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H false p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp,
        sign3_round3_some H true p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp]
      refine AgreeG.bind_pre _ _ fun r => ?_
      rcases r with ⟨ok, y1⟩
      cases ok
      · exact AgreeG.refl _ _
      · rcases ha : agrees (y.found sid) (Function.update w k.h r1.w) with _ | _
        · refine AgreeG.of_bad _ (fun z hz => ?_) (fun z hz => ?_)
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz
            obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
            have b2 := base3_run_base3 H _ _ z1 hz1
            rw [mem_pure_eq hz]
            change (_ || _ || z1.2.late) = true
            rw [b2.late]
            change (_ || _ || (y1.late || !false)) = true
            simp only [Bool.not_false, Bool.or_true]
          · simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hz
            rw [mem_pure_eq hz]
            change (_ || _ || (y1.late || !false)) = true
            simp only [Bool.not_false, Bool.or_true]
        · have e1 : useVec false (y.found sid) (Function.update w k.h r1.w) =
              Function.update w k.h r1.w := rfl
          have e2 : useVec true (y.found sid) (Function.update w k.h r1.w) =
              Function.update w k.h r1.w := useVec_eq true _ _ (by rw [ha]; rfl)
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, e1, e2]
          exact AgreeG.refl _ _
    · rw [sign3_round3_none H false p sid w y hc, sign3_round3_none H true p sid w y hc]
      exact AgreeG.refl _ _

/-- **One query of the adversary against the two signers**, from any state. -/
theorem sim3_agree (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H) :
    AgreeG (fun z : (IdealSpec S).Range t × (SimTrack S × G3St H) => Bad3 z.2.2)
      ((simRunImpl (sim3 H false p) t).run s) ((simRunImpl (sim3 H true p) t).run s) := by
  rcases t with t | q
  · rw [sim3_run_inl, sim3_run_inl]
    exact AgreeG.refl _ _
  · rw [sim3_run_inr, sim3_run_inr]
    exact AgreeG.map _ (fun _ => Iff.rfl) (sign3_agree H p q s.2)

/-- **The second stage against the two signers**, from any state. -/
theorem sim3_run_agree (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) :
    AgreeG (fun z : α × (SimTrack S × G3St H) => Bad3 z.2.2)
      ((simulateQ (simRunImpl (sim3 H false p)) oa).run s)
      ((simulateQ (simRunImpl (sim3 H true p)) oa).run s) :=
  OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq
    (simRunImpl (sim3 H false p)) (simRunImpl (sim3 H true p))
    (fun s : SimTrack S × G3St H => Bad3 s.2)
    (fun t s _ => sim3_agree H p t s)
    (fun t s hs z hz => sim3_mono H false p t s hs z hz)
    (fun t s hs z hz => sim3_mono H true p t s hs z hz) oa s

/-- **The game G3 that still answers and the game G3 agree until the flag** (`Sim/Plan.md`,
G3): every event of the outcome and of the last state has the same probability in both,
jointly with a last state in which the flag of G3 is down. -/
theorem g3x_g3_agree (A : IdealAdversary S) :
    AgreeG (fun z : Bool × G3St H => Bad3 z.2) (g3xRun H A) (g3Run H A) := by
  unfold g3xRun g3Run
  rw [game3_eq, game3_eq]
  refine AgreeG.bind_pre _ _ fun rho => ?_
  refine AgreeG.bind_pre _ _ fun z => ?_
  unfold tail3
  refine AgreeG.bind_pre _ _ fun piece => ?_
  refine AgreeG.bind (bad := fun y : _ × (SimTrack S × G3St H) => Bad3 y.2.2)
    (sim3_run_agree H piece _ _) (fun y _ => AgreeG.refl _ _) (fun y hy w hw => ?_)
    (fun y hy w hw => ?_)
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    exact base3_run_mono H _ _ hy v hv
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    exact base3_run_mono H _ _ hy v hv

/-- **The two games are won with the flag down equally often.** -/
theorem g3x_good_eq_g3 (A : IdealAdversary S) :
    Pr{let z ← g3xRun H A}[z.1 = true ∧ ¬z.2.flag = true] =
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] :=
  g3x_g3_agree H A fun z => z.1 = true

/-- **The flag of G3 is raised equally often in the two games.** -/
theorem g3x_flag_eq_g3 (A : IdealAdversary S) :
    Pr{let z ← g3xRun H A}[z.2.flag = true] = Pr{let z ← g3Run H A}[z.2.flag = true] :=
  AgreeG.bad_eq (g3x_g3_agree H A)

end Group101Proof
