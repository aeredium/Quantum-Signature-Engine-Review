import Group101Proof.Sim.G3Pot

/-!
# A fresh 32-byte value repeats one already seen: the bound

`Sim/Plan.md`, section 5, game G3 (the paper's Game 4). In the game `g3xRun` the flag `hit`
is raised when a fresh 32-byte value, read off a fresh answer of the oracle or drawn as the
first message of an attempt, is on the list `seen`. Such a value is uniform, so it is on the
list with probability at most the length of the list over `2^256`; and every such value is
put on the list. So with a list of at most `L` values at the end of the game, the flag is
raised with probability at most `L · L / 2^256`. This file proves it with the potential
`(L - seen.length) · L / 2^256` (`potU`), and counts the list:

* `potU`, `potU_mono`, `potU_step`: the potential;
* `hash3_badLe`, `base3_badLe`, `base3_run_badLe`: a hash query and a public operation of the
  scheme cost at most the potential;
* `sign3_seen`, `sign3_badLe`, `sim3_badLe`, `sim3_run_badLe`: so does a signing query, a
  query of the adversary and the second stage;
* `g3x_badLe`, `g3x_hit_cut`: so does the game: the flag `hit` is raised in a run whose list
  has at most `L` values with probability at most `L · L / 2^256`;
* `sign3_count`, `sim3_count`, `g3x_seen_le`: the list `seen` and the sessions that wait are
  together at most the list of the inputs asked and twice the attempts started; under
  `HashCostBound` and `SimBudget`, for an adversary bounded as the lemma asks, the list
  `seen` has at most `qROs + 2 · qS` values at the end of the game;
* `g3x_hit_le`: so the flag `hit` is raised with probability at most
  `(qROs + 2·qS) · (qROs + 2·qS) / 2^256`.

No law of `HashShape` is used but those behind `cmtRead_guess`, with `cmtIn_of_cmtOf`,
`cmtVal_cmtIn` and `cmtVal_isSome`. `EntropyLaw` is not used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The potential**: what the values still to come may cost, when the list `seen` is to
hold at most `L` values in all. -/
noncomputable def potU (L : ℕ) (y : G3St H) : ℝ≥0∞ :=
  ((L - y.seen.length : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)

/-- A longer list has a smaller potential. -/
theorem potU_mono (L : ℕ) {y y' : G3St H} (h : y.seen.length ≤ y'.seen.length) :
    potU H L y' ≤ potU H L y :=
  mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left h L)) le_rfl

/-- **One value more.** The chance that a uniform value is on the list, and the potential
with one value more, are together at most the potential. -/
theorem potU_step (L : ℕ) (y : G3St H) (hlt : y.seen.length < L) :
    (y.seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
        ((L - (y.seen.length + 1) : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ≤
      potU H L y := by
  unfold potU
  have e : L - y.seen.length = (L - (y.seen.length + 1)) + 1 := by omega
  rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  exact add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 hlt.le) le_rfl)

/-- A uniform 32-byte value is on a list with probability at most its length over
`2^256`. -/
theorem b32_mem_le (l : List B32) :
    Pr{let c ← ($ᵗ B32 : ProbComp B32)}[c ∈ l] ≤ (l.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
  prEvent_mem_list_le ($ᵗ B32 : ProbComp B32) (fun c => c) _ (fun v => le_of_eq (by
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast])) l

/-! ## A hash query and a public operation of the scheme -/

/-- **A hash query of G3 costs at most the potential**, from a state with the flag `hit`
down. -/
theorem hash3_badLe (L : ℕ) (t : S.ιRO) (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      ((hash3 H t).run y) (potU H L y) := by
  rcases h : y.g.st.tab t with _ | u
  · rw [hash3_run_none H t y h]
    rcases hc : H.cmtOf t with _ | x
    · have hv : ∀ u, H.cmtVal t u = none := fun u => by
        rcases e : H.cmtVal t u with _ | v
        · rfl
        · have h1 := H.cmtVal_isSome t u (by rw [e]; rfl)
          rw [hc] at h1
          cases h1
      refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      change ¬(fresh3 H y t u).hit = true ∧ potU H L (fresh3 H y t u) ≤ potU H L y
      rw [fresh3_none H y t u (hv u)]
      exact ⟨hy, le_refl _⟩
    · have ht := H.cmtIn_of_cmtOf t x hc
      subst ht
      have hv : ∀ u, H.cmtVal (H.cmtIn x.1 x.2.1 x.2.2) u =
          some (H.cmtRead x.1 x.2.1 x.2.2 u) := fun u => H.cmtVal_cmtIn _ _ _ u
      by_cases hlt : y.seen.length < L
      · refine BadLe.draw _ (fun u => (u, fresh3 H y _ u))
          (fun u => H.cmtRead x.1 x.2.1 x.2.2 u ∈ y.seen)
          ((y.seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)
          (((L - (y.seen.length + 1) : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)) _
          (prEvent_mem_list_le _ _ _ (fun v => cmtRead_guess H x.1 x.2.1 x.2.2 v) y.seen)
          (fun u _ hnp => Or.inr ?_) (potU_step H L y hlt)
        change ¬(fresh3 H y _ u).hit = true ∧ potU H L (fresh3 H y _ u) ≤ _
        rw [fresh3_some H y _ u _ (hv u)]
        refine ⟨?_, le_of_eq rfl⟩
        change ¬(y.hit || decide (H.cmtRead x.1 x.2.1 x.2.2 u ∈ y.seen)) = true
        rw [decide_eq_false hnp, Bool.or_false]
        exact hy
      · refine BadLe.of_safe _ _ fun z hz => Or.inl ?_
        obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        change L < (fresh3 H y _ u).seen.length
        rw [fresh3_some H y _ u _ (hv u)]
        change L < (H.cmtRead x.1 x.2.1 x.2.2 u :: y.seen).length
        rw [List.length_cons]
        omega
  · rw [hash3_run_some H t y u h]
    refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
    rw [mem_pure_eq hz]
    exact ⟨hy, le_refl _⟩

/-- One query on the oracles of G3 costs at most the potential. -/
theorem base3_badLe (L : ℕ) (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (hy : ¬y.hit = true) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      ((base3 H t).run y) (potU H L y) := by
  rcases t with n | t
  · refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
    change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact ⟨hy, le_refl _⟩
  · exact hash3_badLe H L t y hy

/-- **A public operation of the scheme on the oracles of G3 costs at most the potential.** -/
theorem base3_run_badLe (L : ℕ) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      ((simulateQ (base3 H) oa).run y) (potU H L y) :=
  BadLe.simulateQ_run (base3 H) (fun t s hs _ => base3_badLe H L t s hs)
    (fun t s hd z hz => lt_of_lt_of_le hd (base3_base3 H t s z hz).seen.length_le) oa y hy

/-! ## The signing queries -/

variable {H}

theorem G3St.reveal_hit (y : G3St H) (sid : B32) (cmt : Party → B32)
    (o : Option (Slot S → S.Rk)) (g' : G2St H) : (y.reveal sid cmt o g').hit = y.hit := by
  unfold G3St.reveal
  split <;> rfl

theorem G3St.reveal_seen (y : G3St H) (sid : B32) (cmt : Party → B32)
    (o : Option (Slot S → S.Rk)) (g' : G2St H) :
    y.seen.length ≤ (y.reveal sid cmt o g').seen.length := by
  unfold G3St.reveal
  split
  · exact Nat.le_add_right _ 2
  · exact le_refl _

theorem G3St.see_seen (y : G3St H) (o : Option B32) (g' : G2St H) :
    y.seen.length ≤ (y.see o g').seen.length := by
  rcases o with _ | v
  · exact le_refl _
  · exact Nat.le_succ _

variable (H)

/-- **A signing query never shortens the list `seen`.** -/
theorem sign3_seen (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    y.seen.length ≤ z.2.seen.length := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact y.see_seen _ _
  | next sid =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    exact y.see_seen _ _
  | round2 sid cmt =>
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    exact y.reveal_seen _ _ _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := (base3_run_base3 H _ y r hr).seen.length_le
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact b1
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := (base3_run_base3 H _ _ z1 hz1).seen.length_le
          rw [mem_pure_eq hz]
          exact b1.trans b2
      · rw [mem_pure_eq hz]
        exact b1
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact le_refl _
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact (base3_run_base3 H _ y r hr).seen.length_le
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact le_refl _

/-- The first message of an attempt costs at most the potential: a uniform 32-byte value is
noted, and the flag `hit` is raised when it was on the list. -/
theorem open3_badLe (L : ℕ) {α : Type} (y : G3St H) (hy : ¬y.hit = true) (ans : B32 → α)
    (g : B32 → G2St H) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      (($ᵗ B32 : ProbComp B32) >>= fun c => pure (ans c, y.see (some c) (g c)))
      (potU H L y) := by
  by_cases hlt : y.seen.length < L
  · refine BadLe.draw _ (fun c => (ans c, y.see (some c) (g c))) (fun c => c ∈ y.seen)
      ((y.seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)
      (((L - (y.seen.length + 1) : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹)) _
      (b32_mem_le y.seen) (fun c _ hnp => Or.inr ⟨?_, le_of_eq rfl⟩) (potU_step H L y hlt)
    change ¬(y.hit || decide (c ∈ y.seen)) = true
    rw [decide_eq_false hnp, Bool.or_false]
    exact hy
  · refine BadLe.of_safe _ _ fun z hz => Or.inl ?_
    obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change L < (c :: y.seen).length
    rw [List.length_cons]
    omega

/-- **A signing query of the game G3 that still answers costs at most the potential**, from
a state with the flag `hit` down. -/
theorem sign3_badLe (L : ℕ) (p : S.Piece) (q : SignQuery S) (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      (sign3 H false p q y) (potU H L y) := by
  have hsafe : ∀ {α : Type} (a : α) (y' : G3St H), y'.hit = y.hit → y'.seen = y.seen →
      BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
        (pure (a, y')) (potU H L y) := fun a y' h1 h2 =>
    BadLe.of_safe _ _ fun z hz => Or.inr (by
      rw [mem_pure_eq hz]
      exact ⟨by change ¬y'.hit = true; rw [h1]; exact hy, potU_mono H L (le_of_eq (by rw [h2]))⟩)
  cases q with
  | start sid msg ctx =>
    change BadLe _ _ _ ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) y.g) _
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs, map_bind]
      simp only [map_pure]
      exact open3_badLe H L y hy _ _
    · rw [signG_start_none H p sid msg ctx y.g hc, map_pure]
      exact hsafe _ _ rfl rfl
  | next sid =>
    change BadLe _ _ _ ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.next sid) y.g) _
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt, map_bind]
        simp only [map_pure]
        exact open3_badLe H L y hy _ _
      · rw [signG_next_last H p sid y.g k ss hk hs hlt, map_pure]
        exact hsafe _ _ rfl rfl
    · rw [signG_next_none H p sid y.g hc, map_pure]
      exact hsafe _ _ rfl rfl
  | round2 sid cmt =>
    refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    refine ⟨fun hr => hy ?_, potU_mono H L (y.reveal_seen _ _ _ _)⟩
    exact (y.reveal_hit sid cmt r.1 r.2).symm.trans hr
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H false p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp]
      refine BadLe.bind (base3_run_badLe H L _ y hy) (fun r _ hb => ?_) (fun r hd w' hw' => ?_)
      · rcases r with ⟨ok, y1⟩
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
          rw [mem_pure_eq hz]
          exact ⟨hb, le_refl _⟩
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          refine BadLe.bind (base3_run_badLe H L _ (y1.mark _) hb) (fun z1 _ hb1 => ?_)
            (fun z1 hd w' hw' => ?_)
          · refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
            rw [mem_pure_eq hz]
            exact ⟨hb1, le_refl _⟩
          · rw [mem_pure_eq hw']
            exact hd
      · split at hw'
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hw'
          obtain ⟨z1, hz1, hw'⟩ := (mem_support_bind_iff _ _ _).mp hw'
          rw [mem_pure_eq hw']
          exact lt_of_lt_of_le hd (base3_run_base3 H _ _ z1 hz1).seen.length_le
        · rw [mem_pure_eq hw']
          exact hd
    · rw [sign3_round3_none H false p sid w y hc]
      exact hsafe _ _ rfl rfl
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H false p sid zz y k msg ctx n w zOwn hk hs]
      refine BadLe.bind (base3_run_badLe H L _ y hy) (fun r _ hb => ?_) (fun r hd w' hw' => ?_)
      · refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
        rw [mem_pure_eq hz]
        exact ⟨hb, le_refl _⟩
      · rw [mem_pure_eq hw']
        exact hd
    · rw [sign3_finish_none H false p sid zz y hc]
      exact hsafe _ _ rfl rfl

/-! ## The game -/

/-- **One query of the adversary against the signer that still answers costs at most the
potential.** -/
theorem sim3_badLe (L : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (hs : ¬s.2.hit = true) :
    BadLe (fun s : SimTrack S × G3St H => potU H L s.2)
      (fun s : SimTrack S × G3St H => s.2.hit = true)
      (fun s : SimTrack S × G3St H => L < s.2.seen.length)
      ((simRunImpl (sim3 H false p) t).run s) (potU H L s.2) := by
  rcases t with t | q
  · rw [sim3_run_inl]
    exact (base3_badLe H L t s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _) (fun _ h => h)
  · rw [sim3_run_inr]
    exact (sign3_badLe H L p q s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _) (fun _ h => h)

/-- One query of the adversary never shortens the list `seen`. -/
theorem sim3_seen (strict : Bool) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G3St H) (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim3 H strict p) t).run s)) :
    s.2.seen.length ≤ z.2.2.seen.length := by
  rcases t with t | q
  · rw [sim3_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact (base3_base3 H t s.2 a ha).seen.length_le
  · rw [sim3_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact sign3_seen H strict p q s.2 a ha

/-- The second stage never shortens the list `seen`. -/
theorem sim3_run_seen (strict : Bool) (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim3 H strict p)) oa).run s)) :
    s.2.seen.length ≤ z.2.2.seen.length :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim3 H strict p)) (fun y => s.2.seen.length ≤ y.2.seen.length)
    (fun t s' hs w hw => hs.trans (sim3_seen H strict p t s' w hw)) oa (le_refl _) z hz

/-- **The second stage costs at most the potential.** -/
theorem sim3_run_badLe (L : ℕ) (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (hs : ¬s.2.hit = true) :
    BadLe (fun s : SimTrack S × G3St H => potU H L s.2)
      (fun s : SimTrack S × G3St H => s.2.hit = true)
      (fun s : SimTrack S × G3St H => L < s.2.seen.length)
      ((simulateQ (simRunImpl (sim3 H false p)) oa).run s) (potU H L s.2) :=
  BadLe.simulateQ_run (simRunImpl (sim3 H false p)) (fun t s hs _ => sim3_badLe H L p t s hs)
    (fun t s hd z hz => lt_of_lt_of_le hd (sim3_seen H false p t s z hz)) oa s hs

/-- What follows the first stage never shortens the list `seen`. -/
theorem tail3_seen (strict : Bool) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × G3St H) (w : Bool × G3St H)
    (hw : w ∈ support (tail3 H strict A rho z)) : z.2.seen.length ≤ w.2.seen.length := by
  unfold tail3 at hw
  obtain ⟨piece, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [mem_pure_eq hw]
  exact le_trans (sim3_run_seen H strict piece _ _ y hy)
    (base3_run_base3 H _ _ v hv).seen.length_le

/-- **The game G3 that still answers costs at most the potential of its first state.** -/
theorem g3x_badLe (L : ℕ) (A : IdealAdversary S) :
    BadLe (potU H L) (fun y : G3St H => y.hit = true) (fun y : G3St H => L < y.seen.length)
      (g3xRun H A) (potU H L (G3St.init H)) := by
  unfold g3xRun
  rw [game3_eq]
  refine BadLe.bind_pre _ fun rho _ => ?_
  refine BadLe.bind (base3_run_badLe H L _ (G3St.init H) Bool.false_ne_true)
    (fun z1 _ hb1 => ?_) (fun z1 hd w hw => lt_of_lt_of_le hd (tail3_seen H false A rho z1 w hw))
  unfold tail3
  refine BadLe.bind_pre _ fun piece _ => ?_
  refine BadLe.bind (sim3_run_badLe H L piece _ _ hb1) (fun y _ hby => ?_)
    (fun y hd w hw => ?_)
  · refine BadLe.bind (base3_run_badLe H L _ y.2.2 hby) (fun v _ hbv => ?_)
      (fun v hd w hw => ?_)
    · refine BadLe.of_safe _ _ fun w hw => Or.inr ?_
      rw [mem_pure_eq hw]
      exact ⟨hbv, le_refl _⟩
    · rw [mem_pure_eq hw]
      exact hd
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    exact lt_of_lt_of_le hd (base3_run_base3 H _ _ v hv).seen.length_le

/-- **The flag `hit` in a run whose list has at most `L` values** (`Sim/Plan.md`, G3): in the
game G3 that still answers, a fresh 32-byte value repeats one already seen, in a run that
ends with at most `L` values on the list `seen`, with probability at most `L · L / 2^256`.
No hypothesis. -/
theorem g3x_hit_cut (L : ℕ) (A : IdealAdversary S) :
    Pr{let z ← g3xRun H A}[z.2.hit = true ∧ z.2.seen.length ≤ L] ≤
      (L : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
  have h := g3x_badLe H L A
    (fun z => (pure (z.2.hit = true ∧ z.2.seen.length ≤ L) : ProbComp Prop))
    (fun z hd => prEvent_pure_false fun hp => absurd hp.2 (not_le.2 hd))
    (fun z _ hb => le_of_eq_of_le (prEvent_pure_false fun hp => hb hp.1) zero_le)
  rw [map_eq_bind_pure_comp]
  exact h

/-! ## The length of the list `seen` -/

/-- **What a signing query adds to the list `seen` and the sessions that wait together**: at
most what it adds to the list of the inputs asked, and 2 more if it starts an attempt. A
`round2` that is answered puts two values on the list `seen` and one input on the list of
the inputs asked, and its session stops waiting. -/
theorem sign3_count (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H false p q y)) :
    z.2.seen.length + waiting z.2.g.st.sess + y.g.st.asked.length ≤
      y.seen.length + waiting y.g.st.sess + z.2.g.st.asked.length +
        (if q.startsAttempt = true then 2 else 0) := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      have hw := waiting_update_le y.g.st.sess sid (some ⟨msg, ctx, 1, .committed c⟩)
      change (c :: y.seen).length + waiting (Function.update y.g.st.sess sid _) +
        y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess + y.g.st.asked.length + 2
      rw [List.length_cons]
      omega
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact Nat.le_add_right _ _
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        have hw := waiting_update_le y.g.st.sess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed c })
        change (c :: y.seen).length + waiting (Function.update y.g.st.sess sid _) +
          y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess + y.g.st.asked.length + 2
        rw [List.length_cons]
        omega
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        have hw := waiting_update_of_not y.g.st.sess sid
          (some { ss with phase := .closed }) rfl
        change y.seen.length + waiting (Function.update y.g.st.sess sid _) +
          y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess + y.g.st.asked.length + 2
        omega
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact Nat.le_add_right _ _
  | round2 sid cmt =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs] at hr
      obtain ⟨hd, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      change (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
          (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd))).seen.length +
        waiting (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
          (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd))).g.st.sess + _ ≤
        _ + _ + (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
          (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd))).g.st.asked.length + 0
      rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
      have hw := waiting_update_lt y.g.st.sess sid
        (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h c) none
          (fun s => S.commit k.rho (hd.1 s)) (fun _ => none)⟩) (by rw [hs]; rfl) rfl
      change (_ :: _ :: y.seen).length + waiting (Function.update y.g.st.sess sid _) +
        y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess +
          (_ :: y.g.st.asked).length + 0
      rw [List.length_cons, List.length_cons, List.length_cons]
      omega
    · rw [signG_round2_none H p sid cmt y.g hc] at hr
      rw [mem_pure_eq hr]
      exact Nat.le_add_right _ _
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H false p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := base3_run_base3 H _ y r hr
      have c1 := b1.count
      split at hz
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz
        obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have b2 := base3_run_base3 H _ _ z1 hz1
        have c2 : z1.2.seen.length + r.2.g.st.asked.length ≤
            r.2.seen.length + z1.2.g.st.asked.length := b2.count
        have hs2 : z1.2.g.st.sess = y.g.st.sess := b2.sess.trans b1.sess
        rw [mem_pure_eq hz]
        have hw := waiting_update_of_not z1.2.g.st.sess sid
          (some ⟨msg, ctx, n, .responded (useVec false (y.found sid)
            (Function.update w k.h r1.w)) z1.1⟩) rfl
        rw [hs2] at hw
        change z1.2.seen.length + waiting (Function.update z1.2.g.st.sess sid _) +
          y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess +
            z1.2.g.st.asked.length + 0
        rw [hs2]
        omega
      · rw [mem_pure_eq hz]
        have hw := waiting_update_of_not r.2.g.st.sess sid (some ⟨msg, ctx, n, .closed⟩) rfl
        rw [b1.sess] at hw
        change r.2.seen.length + waiting (Function.update r.2.g.st.sess sid _) +
          y.g.st.asked.length ≤ y.seen.length + waiting y.g.st.sess + r.2.g.st.asked.length + 0
        rw [b1.sess]
        omega
    · rw [sign3_round3_none H false p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H false p sid zz y k msg ctx n w zOwn hk hs] at hz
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
    · rw [sign3_finish_none H false p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact Nat.le_add_right _ _

/-- **What a query of the adversary adds to the list `seen` and the sessions that wait
together**: at most what it adds to the list of the inputs asked, and 2 more if it starts an
attempt. -/
theorem sim3_count (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim3 H false p) t).run s)) :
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
    exact sign3_count H p q s.2 a ha

/-- **The list `seen` at the end of the game G3 that still answers** (`Sim/Plan.md`, G3):
under `HashCostBound` and `SimBudget`, for an adversary that starts at most `qS` attempts and
asks the hash functions at most `qRO` times, it holds at most `qROs + 2 · qS` values. The
list of the inputs asked holds at most `qROs` inputs, as in G2; a value is put on the list
`seen` with an input put on the other list, but for the first message of an attempt and one
of the two hashes given at its `round2`. -/
theorem g3x_seen_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g3xRun H A)) : z.2.seen.length ≤ qROs + 2 * qS := by
  have hask : z.2.g.st.asked.length ≤ qROs := by
    have hm : (z.1, z.2.g) ∈ support (g2Run H A) := by
      rw [← g3x_proj H A, support_map]
      exact ⟨z, hz, rfl⟩
    have h := g2_asked_le H hc hb A hA (z.1, z.2.g) hm
    exact le_trans (Nat.le_add_right _ _) h
  unfold g3xRun at hz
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
  have e2 := run_count2 (simRunImpl (sim3 H false piece))
    (fun s : SimTrack S × G3St H => s.2.seen.length + waiting s.2.g.st.sess)
    (fun s : SimTrack S × G3St H => s.2.g.st.asked.length)
    (fun t => isIdealAttemptStart S t = true) 2
    (fun t s w hw => sim3_count H piece t s w hw) _ (hA.1 _ _ _) _ y hy
  change (y.2.2.seen.length + waiting y.2.2.g.st.sess) + z1.2.g.st.asked.length ≤
    (z1.2.seen.length + waiting z1.2.g.st.sess) + y.2.2.g.st.asked.length + 2 * qS at e2
  have b3 := base3_run_base3 H _ y.2.2 v hv
  have c3 := b3.count
  change v.2.g.st.asked.length ≤ qROs at hask
  change v.2.seen.length ≤ qROs + 2 * qS
  omega

/-- **The flag `hit` is raised with probability at most `(qROs + 2·qS)² / 2^256`**
(`Sim/Plan.md`, G3), in the game G3 that still answers, under `HashCostBound` and
`SimBudget`, for an adversary that starts at most `qS` attempts and asks the hash functions
at most `qRO` times. -/
theorem g3x_hit_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g3xRun H A}[z.2.hit = true] ≤
      ((qROs + 2 * qS : ℕ) : ℝ≥0∞) *
        (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) :=
  le_trans (prEvent_mono_of_support _ _ _ fun z hz hh =>
    ⟨hh, g3x_seen_le H hc hb A hA z hz⟩) (g3x_hit_cut H _ A)

end Group101Proof
