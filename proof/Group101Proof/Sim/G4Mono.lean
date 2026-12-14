import Group101Proof.Sim.G4Terms

/-!
# Every step of the game G4 keeps a raised flag raised

`Sim/Plan.md`, section 5, game G4. The flag of the game G4 is the flag of G3, or the flag
`seedBad` of a seed written at an input the table held. A comparison of G4 with another game
up to its flag needs that no step lowers it. This file proves it:

* `Bad4`: the bad state of G4: its flag is raised;
* `Flag4Le`, `Flag4Le.refl`, `Flag4Le.trans`, `Flag4Le.bad`: no flag of the first state is
  lost in the second;
* `G3St.see_seedBad`, `G3St.reveal_seedBad`, `hash3_seedBad`, `base3_seedBad`,
  `base3_run_seedBad`, `sign3_seedBad`: no step of G3 changes the flag `seedBad`. So in the
  games G3 the flag `seedBad` is down in every state (`sim3_run_seedBad`);
* `sign4_flag4Le`, `base3_run_mono4`, `sim4_mono`, `sim4_run_mono`: a signing query of G4, a
  public operation of the scheme, a query of the adversary and the second stage keep a
  raised flag of G4 raised.

No hypothesis is used. Nothing here compares two games.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- **The bad state of the game G4**: its flag is raised. -/
def Bad4 (y : G3St H) : Prop := y.flag4 = true

/-- No flag of `y`, the flag `seedBad` included, is lost in `y'`. -/
def Flag4Le (y y' : G3St H) : Prop :=
  FlagLe y y' ∧ (y.seedBad = true → y'.seedBad = true)

theorem Flag4Le.refl (y : G3St H) : Flag4Le y y := ⟨⟨id, id, id⟩, id⟩

theorem Flag4Le.trans {x y z : G3St H} (h1 : Flag4Le x y) (h2 : Flag4Le y z) : Flag4Le x z :=
  ⟨⟨fun h => h2.1.1 (h1.1.1 h), fun h => h2.1.2.1 (h1.1.2.1 h), fun h => h2.1.2.2 (h1.1.2.2 h)⟩,
    fun h => h2.2 (h1.2 h)⟩

/-- A raised flag of G4 stays raised where no flag is lost. -/
theorem Flag4Le.bad {y y' : G3St H} (h : Flag4Le y y') (hy : Bad4 y) : Bad4 y' := by
  unfold Bad4 G3St.flag4 at hy ⊢
  rcases hf : y.flag with _ | _
  · rw [hf, Bool.false_or] at hy
    rw [h.2 hy]
    exact Bool.or_true _
  · rw [show y'.flag = true from h.1.bad hf]
    rfl

/-- A value noted leaves the flag `seedBad`. -/
theorem G3St.see_seedBad (y : G3St H) (o : Option B32) (g' : G2St H) :
    (y.see o g').seedBad = y.seedBad := by
  cases o <;> rfl

/-- What is noted at a `round2` leaves the flag `seedBad`. -/
theorem G3St.reveal_seedBad (y : G3St H) (sid : B32) (cmt : Party → B32)
    (o : Option (Slot S → S.Rk)) (g' : G2St H) : (y.reveal sid cmt o g').seedBad = y.seedBad := by
  unfold G3St.reveal
  split <;> rfl

variable (H)

/-- A hash query of G3 leaves the flag `seedBad`. -/
theorem hash3_seedBad (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash3 H t).run y)) : z.2.seedBad = y.seedBad := by
  rcases hash3_cases H t y z hz with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]
    rfl
  · rw [e]
    unfold fresh3
    exact G3St.see_seedBad _ _ _

/-- One query on the oracles of G3 leaves the flag `seedBad`. -/
theorem base3_seedBad (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    z.2.seedBad = y.seedBad := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    rfl
  · exact hash3_seedBad H t y z hz

/-- **A public operation of the scheme on the oracles of G3 leaves the flag `seedBad`.** -/
theorem base3_run_seedBad {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    z.2.seedBad = y.seedBad :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base3 H) (fun y' => y'.seedBad = y.seedBad)
    (fun t s hs w hw => (base3_seedBad H t s w hw).trans hs) oa rfl z hz

/-- **A signing query of G3, and of the game that still answers, leaves the flag
`seedBad`.** -/
theorem sign3_seedBad (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    z.2.seedBad = y.seedBad := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact y.see_seedBad _ _
  | next sid =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact y.see_seedBad _ _
  | round2 sid cmt =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    exact y.reveal_seedBad _ _ _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_seedBad H _ y r hr
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact b1
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_seedBad H _ _ z1 hz1
          rw [mem_pure_eq hz]
          exact b2.trans b1
      · rw [mem_pure_eq hz]
        exact b1
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      rfl
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact base3_run_seedBad H _ y r hr
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      rfl

/-- One query of the adversary against a signer of G3 leaves the flag `seedBad`. -/
theorem sim3_seedBad (strict : Bool) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G3St H) (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim3 H strict p) t).run s)) :
    z.2.2.seedBad = s.2.seedBad := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact base3_seedBad H t s.2 a ha
  · rw [sim3_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact sign3_seedBad H strict p q s.2 a ha

/-- **The second stage against a signer of G3 leaves the flag `seedBad`**: no step of the
games G3 raises it. -/
theorem sim3_run_seedBad (strict : Bool) (p : S.Piece) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × G3St H)
    (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim3 H strict p)) oa).run s)) :
    z.2.2.seedBad = s.2.seedBad :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim3 H strict p)) (fun y => y.2.seedBad = s.2.seedBad)
    (fun t s' hs w hw => (sim3_seedBad H strict p t s' w hw).trans hs) oa rfl z hz

/-- **A signing query of G4 loses no flag.** -/
theorem sign4_flag4Le (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4 H p q y)) : Flag4Le y z.2 := by
  have h3 : ∀ (q : SignQuery S) (z : (signSpec S).Range q × G3St H),
      z ∈ support (sign3 H true p q y) → Flag4Le y z.2 := fun q z hz =>
    ⟨sign3_flagLe H true p q y z hz, fun h => (sign3_seedBad H true p q y z hz).trans h⟩
  cases q with
  | start sid msg ctx => exact h3 _ z hz
  | next sid => exact h3 _ z hz
  | round3 sid w => exact h3 _ z hz
  | finish sid zz => exact h3 _ z hz
  | round2 sid cmt =>
    rw [sign4_round2] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    obtain ⟨-, -, f3, -, -, -, f7, f8, f9, -, -⟩ := seedStep_frame H seed sid r.1 r.2 y' hy'
    exact (h3 _ r hr).trans ⟨⟨fun h => f3.trans h, f8, fun h => f7.trans h⟩, f9⟩

/-- A public operation of the scheme on the oracles of G3 keeps a raised flag of G4
raised. -/
theorem base3_run_mono4 {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hy : Bad4 y) (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    Bad4 z.2 :=
  Flag4Le.bad ⟨(base3_run_base3 H oa y z hz).flagLe,
    fun h => (base3_run_seedBad H oa y z hz).trans h⟩ hy

/-- **One query of the adversary against the signer of G4 keeps a raised flag raised.** -/
theorem sim4_mono (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (hs : Bad4 s.2) (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim4 H p) t).run s)) : Bad4 z.2.2 := by
  rcases t with t | q
  · rw [sim4_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Flag4Le.bad ⟨(base3_base3 H t s.2 a ha).flagLe,
      fun h => (base3_seedBad H t s.2 a ha).trans h⟩ hs
  · rw [sim4_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact (sign4_flag4Le H p q s.2 a ha).bad hs

/-- **The second stage against the signer of G4 keeps a raised flag raised.** -/
theorem sim4_run_mono (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (hs : Bad4 s.2) (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim4 H p)) oa).run s)) : Bad4 z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim4 H p)) (fun y => Bad4 y.2)
    (fun t s' hs' w hw => sim4_mono H p t s' hs' w hw) oa hs z hz

end Group101Proof
