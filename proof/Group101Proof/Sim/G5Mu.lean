import Group101Proof.Sim.G4CountRun

/-!
# Two answers read as one value of the message hash: the event and its bound

`Sim/PlanG5.md`, sections 1 (a) and 2 (the paper's Appendix G, Game 5). The hash query of the
game G4 is the hash query of the simulator on the state of the simulator inside `G3St`, so a
fresh answer that reads as a value of the message hash is put on the list `muSeen` of that
state. No flag of G4 reads the list. The game `g5Run` is lost when a fresh value was on it.
This file gives that event as a property of a state of G4 and bounds it along the game G4:

* `MuClash`: the list `muSeen` holds a value twice; `Bad5`: the flag of G4 or `MuClash`,
  which is the flag that `g5Run` reads;
* `MuLe`, `MuSame`: what a step does to the list `muSeen` and to the list of the inputs
  asked; `hash3_muLe`, `base3_run_muLe`, `sign3_muLe`, `seedStep_muLe`, `sign4_muLe`,
  `sim4_muLe`, `sim4_run_muLe`, `g4_muLe`: every step of G4;
* `prEvent_muVal_mem_le`: a uniform answer is read as a value of a list with probability at
  most the length of the list over `2^512`, under `EntropyLaw`;
* `potM`, `DeadM`, `hash3_badM`, `base3_run_badM`, `sign3_badM`, `seedStep_badM`,
  `sign4_badM`, `sim4_run_badM`, `g4_badM`: the potential and the cost of every step;
* `g4_mu_cut`: in a run of G4 whose two lists end with at most `L` entries the event has
  probability at most `L · L / 2^512`;
* `g4_mu_le`: with the flag of G4 down the event has probability at most
  `qROs · qROs / 2^512`; `mu_term_eq`, `mu_term_le_signHashLoss`: that is the fifth term of
  `signHashLoss` at `qROs`;
* `g4_le_bad5`: the game G4 is won with its flag down at most as often as it is won with
  the flag `Bad5` down, plus that term.

The potential is counted by the list of the inputs asked and not by the list `muSeen`: an
answer at an input that is no input of the message hash may or may not read as a value, so a
fresh answer always moves the first list and not always the second.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- **The event of the paper's Game 5, on a state of G4**: the list of the values of the
message hash read off fresh answers holds a value twice. -/
def MuClash (y : G3St H) : Prop := ¬y.g.st.muSeen.Nodup

/-- **The bad state of the hop G5**: the flag of G4 is raised, or two fresh answers were read
as one value of the message hash. It is what the flag of the simulator says in `g5Run`. -/
def Bad5 (y : G3St H) : Prop := y.flag4 = true ∨ MuClash y

/-- **What a step does to the two lists.** The list `muSeen` only grows at its head, the list
of the inputs asked does not get shorter, and the first grows by no more than the second. -/
structure MuLe (y y' : G3St H) : Prop where
  mu : y.g.st.muSeen <:+ y'.g.st.muSeen
  asked : y.g.st.asked.length ≤ y'.g.st.asked.length
  cnt : y'.g.st.muSeen.length + y.g.st.asked.length ≤
    y.g.st.muSeen.length + y'.g.st.asked.length

/-- A step that puts nothing on the list `muSeen` and does not shorten the other list. -/
def MuSame (y y' : G3St H) : Prop :=
  y'.g.st.muSeen = y.g.st.muSeen ∧ y.g.st.asked.length ≤ y'.g.st.asked.length

theorem MuLe.refl (y : G3St H) : MuLe y y := ⟨List.suffix_refl _, le_refl _, le_refl _⟩

theorem MuLe.trans {x y z : G3St H} (h1 : MuLe x y) (h2 : MuLe y z) : MuLe x z :=
  ⟨h1.mu.trans h2.mu, h1.asked.trans h2.asked, by
    have a := h1.cnt
    have b := h2.cnt
    omega⟩

theorem MuSame.muLe {y y' : G3St H} (h : MuSame y y') : MuLe y y' :=
  ⟨by rw [h.1], h.2, by rw [h.1]; exact Nat.add_le_add_left h.2 _⟩

theorem MuSame.refl (y : G3St H) : MuSame y y := ⟨rfl, le_refl _⟩

/-- The event stays once it holds. -/
theorem MuLe.clash {y y' : G3St H} (h : MuLe y y') (hy : MuClash y) : MuClash y' :=
  fun hn => hy (hn.sublist h.mu.sublist)

variable (H)

/-! ## The two lists along the steps of G4 -/

/-- The state of the simulator inside the state after a fresh answer. -/
theorem fresh3_st (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (fresh3 H y t u).g.st = freshSt H y.g.st t u := by
  unfold fresh3
  rw [G3St.see_g]
  rfl

/-- **A hash query of G3.** -/
theorem hash3_muLe (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash3 H t).run y)) : MuLe y z.2 := by
  rcases hash3_cases H t y z hz with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]
    exact ⟨List.suffix_refl _, le_refl _, le_refl _⟩
  · rw [e]
    have hst := fresh3_st H y t z.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hst]
      change y.g.st.muSeen <:+ (match H.muVal t z.1 with
        | some m => m :: y.g.st.muSeen
        | none => y.g.st.muSeen)
      rcases H.muVal t z.1 with _ | m
      · exact List.suffix_refl _
      · exact List.suffix_cons _ _
    · rw [hst]
      exact Nat.le_succ _
    · rw [hst]
      change (match H.muVal t z.1 with
        | some m => m :: y.g.st.muSeen
        | none => y.g.st.muSeen).length + y.g.st.asked.length ≤
          y.g.st.muSeen.length + (t :: y.g.st.asked).length
      rcases H.muVal t z.1 with _ | m
      · dsimp only
        rw [List.length_cons]
        omega
      · dsimp only
        rw [List.length_cons, List.length_cons]
        omega

/-- One query on the oracles of G3. -/
theorem base3_muLe (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    MuLe y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact MuLe.refl y
  · exact hash3_muLe H t y z hz

/-- **A public operation of the scheme on the oracles of G3.** -/
theorem base3_run_muLe {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) : MuLe y z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base3 H) (fun y' => MuLe y y') (fun t s hs w hw => hs.trans (base3_muLe H t s w hw)) oa
    (MuLe.refl y) z hz

/-- **A `start`, a `next` and a `round2` of G3 put nothing on the list `muSeen`.** -/
theorem sign3_open_muSame (strict : Bool) (p : S.Piece) (q : SignQuery S)
    (hq : (∀ sid w, q ≠ .round3 sid w) ∧ ∀ sid zz, q ≠ .finish sid zz) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    MuSame y z.2 := by
  cases q with
  | round3 sid w => exact absurd rfl (hq.1 sid w)
  | finish sid zz => exact absurd rfl (hq.2 sid zz)
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    refine (fun (g' : G2St H) (e : g' = r.2)
      (h : r.2.st.muSeen = y.g.st.muSeen ∧ y.g.st.asked.length ≤ r.2.st.asked.length) =>
        (by rw [e]; exact h : g'.st.muSeen = y.g.st.muSeen ∧
          y.g.st.asked.length ≤ g'.st.asked.length)) _ (G3St.see_g y _ _) ?_
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, le_refl _⟩
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, le_refl _⟩
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    refine (fun (g' : G2St H) (e : g' = r.2)
      (h : r.2.st.muSeen = y.g.st.muSeen ∧ y.g.st.asked.length ≤ r.2.st.asked.length) =>
        (by rw [e]; exact h : g'.st.muSeen = y.g.st.muSeen ∧
          y.g.st.asked.length ≤ g'.st.asked.length)) _ (G3St.see_g y _ _) ?_
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, le_refl _⟩
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, le_refl _⟩
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, le_refl _⟩
  | round2 sid cmt =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    refine (fun (g' : G2St H) (e : g' = r.2)
      (h : r.2.st.muSeen = y.g.st.muSeen ∧ y.g.st.asked.length ≤ r.2.st.asked.length) =>
        (by rw [e]; exact h : g'.st.muSeen = y.g.st.muSeen ∧
          y.g.st.asked.length ≤ g'.st.asked.length)) _ (G3St.reveal_g y _ _ _ _) ?_
    by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs] at hr
      obtain ⟨hd, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, Nat.le_succ _⟩
    · rw [signG_round2_none H p sid cmt y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, le_refl _⟩

/-- **A signing query of G3, and of the game that still answers.** -/
theorem sign3_muLe (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    MuLe y z.2 := by
  cases q with
  | start sid msg ctx =>
    exact (sign3_open_muSame H strict p _ ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      y z hz).muLe
  | next sid =>
    exact (sign3_open_muSame H strict p _ ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      y z hz).muLe
  | round2 sid cmt =>
    exact (sign3_open_muSame H strict p _ ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      y z hz).muLe
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_muLe H _ y r hr
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact ⟨b1.mu, b1.asked, b1.cnt⟩
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := base3_run_muLe H _ _ z1 hz1
          rw [mem_pure_eq hz]
          have b3 : MuLe y z1.2 := b1.trans ⟨b2.mu, b2.asked, b2.cnt⟩
          exact ⟨b3.mu, b3.asked, b3.cnt⟩
      · rw [mem_pure_eq hz]
        exact ⟨b1.mu, b1.asked, b1.cnt⟩
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact ⟨List.suffix_refl _, le_refl _, le_refl _⟩
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_muLe H _ y r hr
      rw [mem_pure_eq hz]
      exact ⟨b1.mu, b1.asked, b1.cnt⟩
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact ⟨List.suffix_refl _, le_refl _, le_refl _⟩

/-- A seed written puts nothing on the list `muSeen`. -/
theorem writeSeeds_muSame (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) : MuSame y (writeSeeds H mu ws seed y) := by
  unfold writeSeeds
  have key : ∀ (l : List (Slot S)) (y : G3St H), MuSame y (l.foldl (fun acc s =>
      acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
        (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y) := by
    intro l
    induction l with
    | nil => exact fun y => MuSame.refl y
    | cons s l ih =>
      intro y
      rw [List.foldl_cons]
      obtain ⟨a1, a2⟩ := ih (y.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
        (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s)))
      exact ⟨a1, le_trans (Nat.le_succ _) a2⟩
  exact key _ y

/-- **What G4 adds at a `round2`.** -/
theorem seedStep_muLe (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y y' : G3St H) (hy : y' ∈ support (seedStep H seed sid o y)) : MuLe y y' := by
  unfold seedStep at hy
  split at hy
  · obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [mem_pure_eq hy]
    exact (hash3_muLe H _ y a ha).trans (writeSeeds_muSame H _ _ seed a.2).muLe
  · rw [mem_pure_eq hy]
    exact MuLe.refl y

/-- **A signing query of G4.** -/
theorem sign4_muLe (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4 H p q y)) : MuLe y z.2 := by
  cases q with
  | start sid msg ctx => exact sign3_muLe H true p _ y z hz
  | next sid => exact sign3_muLe H true p _ y z hz
  | round3 sid w => exact sign3_muLe H true p _ y z hz
  | finish sid zz => exact sign3_muLe H true p _ y z hz
  | round2 sid cmt =>
    rw [sign4_round2] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact (sign3_muLe H true p _ y r hr).trans (seedStep_muLe H seed sid r.1 r.2 y' hy')

/-- One query of the adversary against the signer of G4. -/
theorem sim4_muLe (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim4 H p) t).run s)) : MuLe s.2 z.2.2 := by
  rcases t with t | q
  · rw [sim4_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact base3_muLe H t s.2 a ha
  · rw [sim4_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact sign4_muLe H p q s.2 a ha

/-- The second stage against the signer of G4. -/
theorem sim4_run_muLe (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim4 H p)) oa).run s)) : MuLe s.2 z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim4 H p)) (fun y => MuLe s.2 y.2)
    (fun t s' hs w hw => hs.trans (sim4_muLe H p t s' w hw)) oa (MuLe.refl _) z hz

/-- What follows the first stage in the game G4. -/
theorem tail4_muLe (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × G3St H)
    (w : Bool × G3St H) (hw : w ∈ support (tail4 H A rho z)) : MuLe z.2 w.2 := by
  unfold tail4 at hw
  obtain ⟨piece, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [mem_pure_eq hw]
  have b1 := sim4_run_muLe H piece _ _ y hy
  have b2 := base3_run_muLe H _ _ v hv
  have b3 : MuLe z.2 y.2.2 := ⟨b1.mu, b1.asked, b1.cnt⟩
  exact b3.trans b2

/-- **The two lists at the end of the game G4**: the list `muSeen` is no longer than the list
of the inputs asked. No hypothesis. -/
theorem g4_muLe (A : IdealAdversary S) (z : Bool × G3St H) (hz : z ∈ support (g4Run H A)) :
    z.2.g.st.muSeen.length ≤ z.2.g.st.asked.length := by
  unfold g4Run at hz
  rw [game4_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have b1 := base3_run_muLe H _ _ z1 hz1
  have b2 := tail4_muLe H A rho z1 z hz
  have b3 := (b1.trans b2).cnt
  change z.2.g.st.muSeen.length + 0 ≤ 0 + z.2.g.st.asked.length at b3
  omega

/-! ## The chance of one fresh answer -/

/-- **A uniform answer is read as a value of a list with probability at most the length of
the list over `2^512`**, at any input, under `EntropyLaw`. -/
theorem prEvent_muVal_mem_le (hE : EntropyLaw H) (t : S.ιRO) (l : List H.Mu) :
    Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[
        ∃ m ∈ l, H.muVal t u = some m] ≤ (l.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  induction l with
  | nil =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
    obtain ⟨m, hm, -⟩ := hu
    exact List.not_mem_nil hm
  | cons a l ih =>
    have h1 : Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[
          ∃ m ∈ a :: l, H.muVal t u = some m] ≤
        Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[H.muVal t u = some a] +
          Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[
            ∃ m ∈ l, H.muVal t u = some m] :=
      le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => by
        obtain ⟨m, hm, e⟩ := hu
        rcases List.mem_cons.1 hm with rfl | hm'
        · exact Or.inl e
        · exact Or.inr ⟨m, hm', e⟩) (prEvent_or_le _ _ _)
    refine h1.trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (add_comm _ _).le.trans (add_le_add ih (hE.mu_guess t a))

/-! ## The potential -/

/-- **The potential**: what the fresh answers still to come may cost, when the list of the
inputs asked is to hold at most `L` inputs in all. -/
noncomputable def potM (L : ℕ) (y : G3St H) : ℝ≥0∞ :=
  ((L - y.g.st.asked.length : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)

/-- A state that is out of the count: one of the two lists is longer than `L`. -/
def DeadM (L : ℕ) (y : G3St H) : Prop :=
  L < y.g.st.asked.length ∨ L < y.g.st.muSeen.length

variable {H}

/-- A longer list of the inputs asked has a smaller potential. -/
theorem potM_mono (L : ℕ) {y y' : G3St H} (h : y.g.st.asked.length ≤ y'.g.st.asked.length) :
    potM H L y' ≤ potM H L y :=
  mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left h L)) le_rfl

/-- A state that is out of the count stays out. -/
theorem MuLe.dead {L : ℕ} {y y' : G3St H} (h : MuLe y y') (hd : DeadM H L y) : DeadM H L y' := by
  rcases hd with hd | hd
  · exact Or.inl (lt_of_lt_of_le hd h.asked)
  · exact Or.inr (lt_of_lt_of_le hd h.mu.length_le)

variable (H)

/-- **A program that puts nothing on the list `muSeen` costs nothing.** -/
theorem badM_of_same (L : ℕ) {α : Type} (y : G3St H) (hy : ¬MuClash y)
    (mx : ProbComp (α × G3St H)) (h : ∀ z ∈ support mx, MuSame y z.2) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) mx (potM H L y) :=
  BadLe.of_safe _ _ fun z hz => Or.inr ⟨fun hc => hy (by
    unfold MuClash at hc ⊢
    rwa [(h z hz).1] at hc), potM_mono L (h z hz).2⟩

/-- **A hash query of G3 costs at most the potential**, under `EntropyLaw`. -/
theorem hash3_badM (hE : EntropyLaw H) (L : ℕ) (t : S.ιRO) (y : G3St H) (hy : ¬MuClash y)
    (hd : ¬DeadM H L y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) ((hash3 H t).run y) (potM H L y) := by
  rcases h : y.g.st.tab t with _ | u
  · rw [hash3_run_none H t y h]
    have hmu : y.g.st.muSeen.length ≤ L := Nat.le_of_not_lt fun hl => hd (Or.inr hl)
    by_cases hlt : y.g.st.asked.length < L
    · refine BadLe.draw _ (fun u => (u, fresh3 H y t u))
        (fun u => ∃ m ∈ y.g.st.muSeen, H.muVal t u = some m)
        ((y.g.st.muSeen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)
        (((L - (y.g.st.asked.length + 1) : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) _
        (prEvent_muVal_mem_le H hE t y.g.st.muSeen) (fun u _ hnp => Or.inr ⟨?_, ?_⟩) ?_
      · unfold MuClash
        rw [fresh3_st]
        change ¬¬(match H.muVal t u with
          | some m => m :: y.g.st.muSeen
          | none => y.g.st.muSeen).Nodup
        refine not_not.2 ?_
        rcases hm : H.muVal t u with _ | m
        · exact not_not.1 hy
        · exact List.nodup_cons.2 ⟨fun hmem => hnp ⟨m, hmem, hm⟩, not_not.1 hy⟩
      · unfold potM
        rw [fresh3_st]
        exact le_of_eq rfl
      · unfold potM
        have e : L - y.g.st.asked.length = (L - (y.g.st.asked.length + 1)) + 1 := by omega
        rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        exact add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 hmu) le_rfl)
    · refine BadLe.of_safe _ _ fun z hz => Or.inl (Or.inl ?_)
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      change L < (fresh3 H y t u).g.st.asked.length
      rw [fresh3_st]
      change L < (t :: y.g.st.asked).length
      rw [List.length_cons]
      omega
  · rw [hash3_run_some H t y u h]
    exact badM_of_same H L y hy _ fun z hz => by
      rw [mem_pure_eq hz]
      exact ⟨rfl, le_refl _⟩

/-- One query on the oracles of G3 costs at most the potential. -/
theorem base3_badM (hE : EntropyLaw H) (L : ℕ) (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (hy : ¬MuClash y) (hd : ¬DeadM H L y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) ((base3 H t).run y) (potM H L y) := by
  rcases t with n | t
  · refine badM_of_same H L y hy _ fun z hz => ?_
    change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact MuSame.refl y
  · exact hash3_badM H hE L t y hy hd

/-- **A public operation of the scheme on the oracles of G3 costs at most the potential.** -/
theorem base3_run_badM (hE : EntropyLaw H) (L : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H) (hy : ¬MuClash y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) ((simulateQ (base3 H) oa).run y)
      (potM H L y) :=
  BadLe.simulateQ_run (base3 H) (fun t s hs hd => base3_badM H hE L t s hs hd)
    (fun t s hd z hz => (base3_muLe H t s z hz).dead hd) oa y hy

/-- A last step that changes neither list costs nothing more. -/
theorem badM_pure (L : ℕ) {α : Type} (a : α) (y y' : G3St H) (hy : ¬MuClash y)
    (h1 : y'.g.st.muSeen = y.g.st.muSeen) (h2 : y'.g.st.asked = y.g.st.asked) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) (pure (a, y')) (potM H L y) :=
  badM_of_same H L y hy _ fun z hz => by
    rw [mem_pure_eq hz]
    exact ⟨h1, le_of_eq (by rw [h2])⟩

/-- **A signing query of G3 costs at most the potential**, from a state in which the event
does not hold. -/
theorem sign3_badM (hE : EntropyLaw H) (L : ℕ) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (hy : ¬MuClash y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) (sign3 H true p q y) (potM H L y) := by
  cases q with
  | start sid msg ctx =>
    exact badM_of_same H L y hy _ fun z hz => sign3_open_muSame H true p _
      ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩ y z hz
  | next sid =>
    exact badM_of_same H L y hy _ fun z hz => sign3_open_muSame H true p _
      ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩ y z hz
  | round2 sid cmt =>
    exact badM_of_same H L y hy _ fun z hz => sign3_open_muSame H true p _
      ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩ y z hz
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H true p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp]
      refine BadLe.bind (base3_run_badM H hE L _ y hy) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · split
        · split
          · exact badM_pure H L _ r.2 _ hb rfl rfl
          · refine BadLe.bind (base3_run_badM H hE L _ (r.2.mark _) hb) (fun z1 _ hb1 => ?_)
              (fun z1 hd w' hw' => ?_)
            · exact badM_pure H L _ z1.2 _ hb1 rfl rfl
            · rw [mem_pure_eq hw']
              exact hd
        · exact badM_pure H L _ r.2 _ hb rfl rfl
      · split at hw'
        · split at hw'
          · rw [mem_pure_eq hw']
            exact hd
          · obtain ⟨z1, hz1, hw'⟩ := (mem_support_bind_iff _ _ _).mp hw'
            rw [mem_pure_eq hw']
            exact (base3_run_muLe H _ _ z1 hz1).dead hd
        · rw [mem_pure_eq hw']
          exact hd
    · rw [sign3_round3_none H true p sid w y hc]
      exact badM_pure H L _ y _ hy rfl rfl
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H true p sid zz y k msg ctx n w zOwn hk hs]
      refine BadLe.bind (base3_run_badM H hE L _ y hy) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · exact badM_pure H L _ r.2 _ hb rfl rfl
      · rw [mem_pure_eq hw']
        exact hd
    · rw [sign3_finish_none H true p sid zz y hc]
      exact badM_pure H L _ y _ hy rfl rfl

/-- **What G4 adds at a `round2` costs at most the potential.** -/
theorem seedStep_badM (hE : EntropyLaw H) (L : ℕ) {α : Type} (a : α) (seed : Slot S → H.Seed)
    (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) (hy : ¬MuClash y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L)
      (seedStep H seed sid o y >>= fun y' => pure (a, y')) (potM H L y) := by
  by_cases hd : DeadM H L y
  · refine BadLe.of_safe _ _ fun z hz => Or.inl ?_
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact (seedStep_muLe H seed sid o y y' hy').dead hd
  unfold seedStep
  split
  · rw [bind_assoc]
    refine BadLe.bind (hash3_badM H hE L _ y hy hd) (fun r _ hb => ?_) (fun r hdr w' hw' => ?_)
    · rw [pure_bind]
      exact badM_of_same H L r.2 hb _ fun z hz => by
        rw [mem_pure_eq hz]
        exact writeSeeds_muSame H _ _ seed r.2
    · rw [pure_bind] at hw'
      rw [mem_pure_eq hw']
      exact (writeSeeds_muSame H _ _ seed r.2).muLe.dead hdr
  · rw [pure_bind]
    exact badM_pure H L _ y _ hy rfl rfl

/-- **A signing query of G4 costs at most the potential.** -/
theorem sign4_badM (hE : EntropyLaw H) (L : ℕ) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (hy : ¬MuClash y) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) (sign4 H p q y) (potM H L y) := by
  cases q with
  | start sid msg ctx => exact sign3_badM H hE L p _ y hy
  | next sid => exact sign3_badM H hE L p _ y hy
  | round3 sid w => exact sign3_badM H hE L p _ y hy
  | finish sid zz => exact sign3_badM H hE L p _ y hy
  | round2 sid cmt =>
    rw [sign4_round2]
    refine BadLe.bind_pre _ fun seed _ => ?_
    refine BadLe.bind (sign3_badM H hE L p _ y hy) (fun r _ hb => ?_) (fun r hd w' hw' => ?_)
    · exact seedStep_badM H hE L r.1 seed sid r.1 r.2 hb
    · obtain ⟨y', hy', hw'⟩ := (mem_support_bind_iff _ _ _).mp hw'
      rw [mem_pure_eq hw']
      exact (seedStep_muLe H seed sid r.1 r.2 y' hy').dead hd

/-- One query of the adversary against the signer of G4 costs at most the potential. -/
theorem sim4_badM (hE : EntropyLaw H) (L : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G3St H) (hs : ¬MuClash s.2) (hd : ¬DeadM H L s.2) :
    BadLe (fun s : SimTrack S × G3St H => potM H L s.2)
      (fun s : SimTrack S × G3St H => MuClash s.2)
      (fun s : SimTrack S × G3St H => DeadM H L s.2)
      ((simRunImpl (sim4 H p) t).run s) (potM H L s.2) := by
  rcases t with t | q
  · rw [sim4_run_inl]
    exact (base3_badM H hE L t s.2 hs hd).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)
  · rw [sim4_run_inr]
    exact (sign4_badM H hE L p q s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)

/-- **The second stage against the signer of G4 costs at most the potential.** -/
theorem sim4_run_badM (hE : EntropyLaw H) (L : ℕ) (p : S.Piece) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × G3St H) (hs : ¬MuClash s.2) :
    BadLe (fun s : SimTrack S × G3St H => potM H L s.2)
      (fun s : SimTrack S × G3St H => MuClash s.2)
      (fun s : SimTrack S × G3St H => DeadM H L s.2)
      ((simulateQ (simRunImpl (sim4 H p)) oa).run s) (potM H L s.2) :=
  BadLe.simulateQ_run (simRunImpl (sim4 H p)) (fun t s hs hd => sim4_badM H hE L p t s hs hd)
    (fun t s hd z hz => (sim4_muLe H p t s z hz).dead hd) oa s hs

/-- **The game G4 costs at most the potential of its first state.** -/
theorem g4_badM (hE : EntropyLaw H) (L : ℕ) (A : IdealAdversary S) :
    BadLe (potM H L) (MuClash (H := H)) (DeadM H L) (g4Run H A) (potM H L (G3St.init H)) := by
  unfold g4Run
  rw [game4_eq]
  refine BadLe.bind_pre _ fun rho _ => ?_
  refine BadLe.bind (base3_run_badM H hE L _ (G3St.init H) (not_not.2 List.nodup_nil))
    (fun z1 _ hb1 => ?_) (fun z1 hd w hw => (tail4_muLe H A rho z1 w hw).dead hd)
  unfold tail4
  refine BadLe.bind_pre _ fun piece _ => ?_
  refine BadLe.bind (sim4_run_badM H hE L piece _ _ hb1) (fun y _ hby => ?_)
    (fun y hd w hw => ?_)
  · refine BadLe.bind (base3_run_badM H hE L _ y.2.2 hby) (fun v _ hbv => ?_)
      (fun v hd w hw => ?_)
    · exact badM_pure H L _ v.2 _ hbv rfl rfl
    · rw [mem_pure_eq hw]
      exact hd
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    exact (base3_run_muLe H _ _ v hv).dead hd

/-- **The event in a run whose lists have at most `L` entries** (`Sim/PlanG5.md`, 1 (a)): in
the game G4, two fresh answers are read as one value of the message hash, in a run that ends
with at most `L` inputs asked and at most `L` values read, with probability at most
`L · L / 2^512`. Under `EntropyLaw` and no other hypothesis. -/
theorem g4_mu_cut (hE : EntropyLaw H) (L : ℕ) (A : IdealAdversary S) :
    Pr{let z ← g4Run H A}[MuClash z.2 ∧ z.2.g.st.asked.length ≤ L ∧
        z.2.g.st.muSeen.length ≤ L] ≤
      (L : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
  have h := g4_badM H hE L A
    (fun z => (pure (MuClash z.2 ∧ z.2.g.st.asked.length ≤ L ∧ z.2.g.st.muSeen.length ≤ L) :
      ProbComp Prop))
    (fun z hd => prEvent_pure_false fun hp => by
      rcases hd with hd | hd
      · exact absurd hp.2.1 (not_le.2 hd)
      · exact absurd hp.2.2 (not_le.2 hd))
    (fun z _ hb => le_of_eq_of_le (prEvent_pure_false fun hp => hb hp.1) zero_le)
  rw [map_eq_bind_pure_comp]
  exact h

/-- **The event of the paper's Game 5 along the game G4** (`Sim/PlanG5.md`, 1 (a) and 2).
Under `EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary
that starts at most `qS` attempts and asks the hash functions at most `qRO` times: in the game
G4, with its flag down, two fresh answers are read as one value of the message hash with
probability at most `qROs · qROs / 2^512`. -/
theorem g4_mu_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4Run H A}[¬z.2.flag4 = true ∧ MuClash z.2] ≤
      (qROs : ℝ≥0∞) * ((qROs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hh => ?_) (g4_mu_cut H hE qROs A)
  obtain ⟨hf, hm⟩ := hh
  have hml := g4_muLe H A z hz
  have hfl : z.2.g.bad = false ∧ z.2.seedBad = false := by
    have e : z.2.flag4 = false := Bool.eq_false_iff.mpr hf
    unfold G3St.flag4 G3St.flag at e
    rcases hb1 : z.2.g.bad with _ | _
    · rcases hb2 : z.2.seedBad with _ | _
      · exact ⟨rfl, rfl⟩
      · rw [hb2, Bool.or_true] at e
        cases e
    · rw [hb1] at e
      cases e
  rcases g4_count H hK hc hb A hA z hz with h | h | h
  · rw [hfl.1] at h
    cases h
  · rw [hfl.2] at h
    cases h
  · exact ⟨hm, h.1, le_trans hml h.1⟩

/-- The term of the hop G5, written as the fifth term of `signHashLoss` writes it. -/
theorem mu_term_eq (qROs : ℕ) :
    (qROs : ℝ≥0∞) * ((qROs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) = (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
  rw [div_eq_mul_inv, pow_two, mul_assoc]

/-- **The term of the hop G5 is the fifth term of `signHashLoss`** at `qROs`, for every
number of signing calls, and so it is within `signHashLoss`. No hypothesis: it compares
numbers. -/
theorem mu_term_le_signHashLoss (Q qROs : ℕ) :
    (qROs : ℝ≥0∞) * ((qROs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤ signHashLoss Q qROs := by
  rw [mu_term_eq]
  unfold signHashLoss
  exact le_add_self

/-- **The game G4 with the flag of the hop G5** (`Sim/PlanG5.md`, 2). Under `EntropyLaw`,
`HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary bounded as the
lemma asks: the game G4 is won with its flag down at most as often as it is won with the flag
`Bad5` down, plus `qROs² / 2^512`, the fifth term of `signHashLoss`. -/
theorem g4_le_bad5 (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬Bad5 z.2] + (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
  rw [← mu_term_eq]
  refine le_trans ?_ (add_le_add le_rfl (g4_mu_le H hE hK hc hb A hA))
  refine le_trans (prEvent_mono_of_support _ _ _ fun z _ hh => ?_) (prEvent_or_le _ _ _)
  by_cases hm : MuClash z.2
  · exact Or.inr ⟨hh.2, hm⟩
  · exact Or.inl ⟨hh.1, fun hb5 => hb5.elim hh.2 hm⟩

end Group101Proof
