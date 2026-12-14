import Group101Proof.Sim.G4Facts

/-!
# The bound of a repeated value by a count of the pairs: the hop G3 at half its term

`Sim/Plan.md`, section 5, games G3 and G4 (the paper's Appendix G, Game 4). The bound of the
flag `hit` of `Sim/G3Hit.lean` charges every fresh 32-byte value against the whole list at the
end of the game, which gives `L · L / 2^256` for a list of `L` values. A fresh value can only
repeat a value that is on the list when it is drawn, so the sum over a run is a count of the
pairs of values: at most `L · (L - 1) / 2` over `2^256`. This file proves that sharper bound,
with the same tool (`BadLe`) and another potential:

* `SeenPot`: what the proof asks of a potential that is a function of the length of the list
  `seen`: a longer list has a smaller potential, and the chance that a uniform value is on
  the list, with the potential of one value more, is at most the potential;
* `hash3_badLe_pot`, `base3_run_badLe_pot`, `sign3_badLe_pot`, `sim3_run_badLe_pot`,
  `g3x_badLe_pot`, `g3x_hit_cut_pot`: the steps of `Sim/G3Hit.lean` for every such potential;
* `pairPot`, `pairPot_seenPot`: the potential of the pairs,
  `(C(L, 2) - C(n, 2)) / 2^256` for a list of `n` values;
* `g3x_hit_cut_pairs`, `g3x_hit_le_pairs`, `g3x_hit_le_half`: the flag `hit` is raised with
  probability at most `C(qROs + 2·qS, 2) / 2^256`, which is at most half of
  `(qROs + 2·qS)² / 2^256`;
* `g2_le_g3_pairs`, `g2_le_g3_half`: the hop G3 with that term;
* `g3half_g4_count`, `g3half_g4_terms_le_fourth`: the half term of G3 and a term
  `qS · (qROs + 2·qS) / 2^256` are together within the fourth term of `signHashLoss`, for
  every number of slots that is not zero. This compares numbers; the second of the two terms
  is the one that the game after G3 is to cost for the values of the message hash drawn at
  round 2, and nothing here proves that it costs that.

The theorems of `Sim/G3Hit.lean` and `Sim/G3Bound.lean` stay as they are. The hypotheses are
those of the hop G3: `HashCostBound`, `SimBudget`, and an adversary bounded as the lemma asks.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **What is asked of a potential of the length of the list `seen`**, for a list that is to
hold at most `L` values: a longer list has a smaller potential; and for a list of `n < L`
values, the chance that a uniform 32-byte value is on it, with the potential of a list of one
value more, is at most its potential. -/
structure SeenPot (L : ℕ) (f : ℕ → ℝ≥0∞) : Prop where
  mono : ∀ a b : ℕ, a ≤ b → f b ≤ f a
  step : ∀ n : ℕ, n < L → (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + f (n + 1) ≤ f n

variable {S : Scheme} (H : HashShape S)

/-! ## The steps, for every potential of the length of the list -/

/-- **A hash query of G3 costs at most the potential**, from a state with the flag `hit`
down. -/
theorem hash3_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (t : S.ιRO) (y : G3St H)
    (hy : ¬y.hit = true) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length) ((hash3 H t).run y) (f y.seen.length) := by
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
      change ¬(fresh3 H y t u).hit = true ∧ f (fresh3 H y t u).seen.length ≤ f y.seen.length
      rw [fresh3_none H y t u (hv u)]
      exact ⟨hy, le_refl _⟩
    · have ht := H.cmtIn_of_cmtOf t x hc
      subst ht
      have hv : ∀ u, H.cmtVal (H.cmtIn x.1 x.2.1 x.2.2) u =
          some (H.cmtRead x.1 x.2.1 x.2.2 u) := fun u => H.cmtVal_cmtIn _ _ _ u
      by_cases hlt : y.seen.length < L
      · refine BadLe.draw _ (fun u => (u, fresh3 H y _ u))
          (fun u => H.cmtRead x.1 x.2.1 x.2.2 u ∈ y.seen)
          ((y.seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) (f (y.seen.length + 1)) _
          (prEvent_mem_list_le _ _ _ (fun v => cmtRead_guess H x.1 x.2.1 x.2.2 v) y.seen)
          (fun u _ hnp => Or.inr ?_) (hf.step _ hlt)
        change ¬(fresh3 H y _ u).hit = true ∧ f (fresh3 H y _ u).seen.length ≤ _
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
theorem base3_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f)
    (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length) ((base3 H t).run y) (f y.seen.length) := by
  rcases t with n | t
  · refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
    change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact ⟨hy, le_refl _⟩
  · exact hash3_badLe_pot H hf t y hy

/-- **A public operation of the scheme on the oracles of G3 costs at most the potential.** -/
theorem base3_run_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length) ((simulateQ (base3 H) oa).run y)
      (f y.seen.length) :=
  BadLe.simulateQ_run (base3 H) (fun t s hs _ => base3_badLe_pot H hf t s hs)
    (fun t s hd z hz => lt_of_lt_of_le hd (base3_base3 H t s z hz).seen.length_le) oa y hy

/-- The first message of an attempt costs at most the potential. -/
theorem open3_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) {α : Type} (y : G3St H)
    (hy : ¬y.hit = true) (ans : B32 → α) (g : B32 → G2St H) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length)
      (($ᵗ B32 : ProbComp B32) >>= fun c => pure (ans c, y.see (some c) (g c)))
      (f y.seen.length) := by
  by_cases hlt : y.seen.length < L
  · refine BadLe.draw _ (fun c => (ans c, y.see (some c) (g c))) (fun c => c ∈ y.seen)
      ((y.seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) (f (y.seen.length + 1)) _
      (b32_mem_le y.seen) (fun c _ hnp => Or.inr ⟨?_, le_of_eq rfl⟩) (hf.step _ hlt)
    change ¬(y.hit || decide (c ∈ y.seen)) = true
    rw [decide_eq_false hnp, Bool.or_false]
    exact hy
  · refine BadLe.of_safe _ _ fun z hz => Or.inl ?_
    obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change L < (c :: y.seen).length
    rw [List.length_cons]
    omega

/-- **A signing query of the game G3 that still answers costs at most the potential**, from a
state with the flag `hit` down. -/
theorem sign3_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (p : S.Piece)
    (q : SignQuery S) (y : G3St H) (hy : ¬y.hit = true) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length) (sign3 H false p q y) (f y.seen.length) := by
  have hsafe : ∀ {α : Type} (a : α) (y' : G3St H), y'.hit = y.hit → y'.seen = y.seen →
      BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
        (fun y : G3St H => L < y.seen.length) (pure (a, y')) (f y.seen.length) :=
    fun a y' h1 h2 => BadLe.of_safe _ _ fun z hz => Or.inr (by
      rw [mem_pure_eq hz]
      exact ⟨by change ¬y'.hit = true; rw [h1]; exact hy,
        hf.mono _ _ (le_of_eq (by rw [h2]))⟩)
  cases q with
  | start sid msg ctx =>
    change BadLe _ _ _ ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) y.g) _
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs, map_bind]
      simp only [map_pure]
      exact open3_badLe_pot H hf y hy _ _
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
        exact open3_badLe_pot H hf y hy _ _
      · rw [signG_next_last H p sid y.g k ss hk hs hlt, map_pure]
        exact hsafe _ _ rfl rfl
    · rw [signG_next_none H p sid y.g hc, map_pure]
      exact hsafe _ _ rfl rfl
  | round2 sid cmt =>
    refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
    obtain ⟨r, -, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
      (fun r => y.reveal sid cmt r.1 r.2) z hz
    refine ⟨fun hr => hy ?_, hf.mono _ _ (y.reveal_seen _ _ _ _)⟩
    exact (y.reveal_hit sid cmt r.1 r.2).symm.trans hr
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H false p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp]
      refine BadLe.bind (base3_run_badLe_pot H hf _ y hy) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · rcases r with ⟨ok, y1⟩
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
          rw [mem_pure_eq hz]
          exact ⟨hb, le_refl _⟩
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          refine BadLe.bind (base3_run_badLe_pot H hf _ (y1.mark _) hb) (fun z1 _ hb1 => ?_)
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
      refine BadLe.bind (base3_run_badLe_pot H hf _ y hy) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · refine BadLe.of_safe _ _ fun z hz => Or.inr ?_
        rw [mem_pure_eq hz]
        exact ⟨hb, le_refl _⟩
      · rw [mem_pure_eq hw']
        exact hd
    · rw [sign3_finish_none H false p sid zz y hc]
      exact hsafe _ _ rfl rfl

/-- One query of the adversary against the signer that still answers costs at most the
potential. -/
theorem sim3_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H) (hs : ¬s.2.hit = true) :
    BadLe (fun s : SimTrack S × G3St H => f s.2.seen.length)
      (fun s : SimTrack S × G3St H => s.2.hit = true)
      (fun s : SimTrack S × G3St H => L < s.2.seen.length)
      ((simRunImpl (sim3 H false p) t).run s) (f s.2.seen.length) := by
  rcases t with t | q
  · rw [sim3_run_inl]
    exact (base3_badLe_pot H hf t s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)
  · rw [sim3_run_inr]
    exact (sign3_badLe_pot H hf p q s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)

/-- **The second stage costs at most the potential.** -/
theorem sim3_run_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (p : S.Piece) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × G3St H) (hs : ¬s.2.hit = true) :
    BadLe (fun s : SimTrack S × G3St H => f s.2.seen.length)
      (fun s : SimTrack S × G3St H => s.2.hit = true)
      (fun s : SimTrack S × G3St H => L < s.2.seen.length)
      ((simulateQ (simRunImpl (sim3 H false p)) oa).run s) (f s.2.seen.length) :=
  BadLe.simulateQ_run (simRunImpl (sim3 H false p))
    (fun t s hs _ => sim3_badLe_pot H hf p t s hs)
    (fun t s hd z hz => lt_of_lt_of_le hd (sim3_seen H false p t s z hz)) oa s hs

/-- **The game G3 that still answers costs at most the potential of an empty list.** -/
theorem g3x_badLe_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (A : IdealAdversary S) :
    BadLe (fun y : G3St H => f y.seen.length) (fun y : G3St H => y.hit = true)
      (fun y : G3St H => L < y.seen.length) (g3xRun H A) (f 0) := by
  unfold g3xRun
  rw [game3_eq]
  refine BadLe.bind_pre _ fun rho _ => ?_
  refine BadLe.bind (base3_run_badLe_pot H hf _ (G3St.init H) Bool.false_ne_true)
    (fun z1 _ hb1 => ?_) (fun z1 hd w hw => lt_of_lt_of_le hd (tail3_seen H false A rho z1 w hw))
  unfold tail3
  refine BadLe.bind_pre _ fun piece _ => ?_
  refine BadLe.bind (sim3_run_badLe_pot H hf piece _ _ hb1) (fun y _ hby => ?_)
    (fun y hd w hw => ?_)
  · refine BadLe.bind (base3_run_badLe_pot H hf _ y.2.2 hby) (fun v _ hbv => ?_)
      (fun v hd w hw => ?_)
    · refine BadLe.of_safe _ _ fun w hw => Or.inr ?_
      rw [mem_pure_eq hw]
      exact ⟨hbv, le_refl _⟩
    · rw [mem_pure_eq hw]
      exact hd
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    exact lt_of_lt_of_le hd (base3_run_base3 H _ _ v hv).seen.length_le

/-- **The flag `hit` in a run whose list has at most `L` values, for every potential**: it is
raised with probability at most the potential of an empty list. -/
theorem g3x_hit_cut_pot {L : ℕ} {f : ℕ → ℝ≥0∞} (hf : SeenPot L f) (A : IdealAdversary S) :
    Pr{let z ← g3xRun H A}[z.2.hit = true ∧ z.2.seen.length ≤ L] ≤ f 0 := by
  have h := g3x_badLe_pot H hf A
    (fun z => (pure (z.2.hit = true ∧ z.2.seen.length ≤ L) : ProbComp Prop))
    (fun z hd => prEvent_pure_false fun hp => absurd hp.2 (not_le.2 hd))
    (fun z _ hb => le_of_eq_of_le (prEvent_pure_false fun hp => hb hp.1) zero_le)
  rw [map_eq_bind_pure_comp]
  exact h

/-! ## The potential of the pairs -/

/-- **The potential of the pairs**: the pairs that a list of `L` values has and a list of `n`
values does not have yet, over `2^256`. -/
noncomputable def pairPot (L n : ℕ) : ℝ≥0∞ :=
  ((L.choose 2 - n.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹

/-- The potential of the pairs is a potential of the length of the list. -/
theorem pairPot_seenPot (L : ℕ) : SeenPot L (pairPot L) := by
  refine ⟨fun a b hab => ?_, fun n hn => ?_⟩
  · exact mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left (Nat.choose_le_choose 2 hab) _)) le_rfl
  · unfold pairPot
    have e1 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    have e2 : (n + 1).choose 2 ≤ L.choose 2 := Nat.choose_le_choose 2 hn
    have e3 : L.choose 2 - n.choose 2 = n + (L.choose 2 - (n + 1).choose 2) := by omega
    rw [e3, Nat.cast_add, add_mul]

/-- The pairs of `L` values are at most half of `L · L`. -/
theorem choose_two_le_half (L : ℕ) :
    ((L.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤
      (L : ℝ≥0∞) * ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 := by
  have hn : L.choose 2 * 2 ≤ L * L := by
    rw [Nat.choose_two_right]
    exact le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    mul_right_comm]
  refine mul_le_mul' ?_ le_rfl
  have h := (Nat.cast_le (α := ℝ≥0∞)).2 hn
  push_cast at h
  exact h

/-! ## The flag `hit`, and the hop G3 -/

/-- **The flag `hit` in a run whose list has at most `L` values, by the pairs**: it is raised
with probability at most the number of pairs of `L` values over `2^256`. No hypothesis. -/
theorem g3x_hit_cut_pairs (L : ℕ) (A : IdealAdversary S) :
    Pr{let z ← g3xRun H A}[z.2.hit = true ∧ z.2.seen.length ≤ L] ≤
      ((L.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  refine (g3x_hit_cut_pot H (pairPot_seenPot L) A).trans (le_of_eq ?_)
  unfold pairPot
  rw [Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2), Nat.sub_zero]

/-- **The flag `hit` is raised with probability at most the number of pairs of
`qROs + 2·qS` values over `2^256`**, in the game G3 that still answers, under `HashCostBound`
and `SimBudget`, for an adversary bounded as the lemma asks. -/
theorem g3x_hit_le_pairs {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g3xRun H A}[z.2.hit = true] ≤
      (((qROs + 2 * qS).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
  le_trans (prEvent_mono_of_support _ _ _ fun z hz hh =>
    ⟨hh, g3x_seen_le H hc hb A hA z hz⟩) (g3x_hit_cut_pairs H _ A)

/-- **The flag `hit` is raised with probability at most half of `(qROs + 2·qS)² / 2^256`**,
under the same hypotheses. -/
theorem g3x_hit_le_half {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g3xRun H A}[z.2.hit = true] ≤
      ((qROs + 2 * qS : ℕ) : ℝ≥0∞) *
        (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 :=
  (g3x_hit_le_pairs H hc hb A hA).trans (choose_two_le_half _)

/-- **The hop G3, by the pairs** (`Sim/Plan.md`, G3; the paper's Game 4). Under
`HashCostBound` and `SimBudget`, for an adversary that starts at most `qS` attempts and asks
the hash functions at most `qRO` times: the game G2 is won with its flag down at most as
often as the game G3 is won with its flag down, plus the number of pairs of `qROs + 2·qS`
values over `2^256`. -/
theorem g2_le_g3_pairs {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        (((qROs + 2 * qS).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
  (g2_le_g3_add_hit H A).trans (add_le_add le_rfl (g3x_hit_le_pairs H hc hb A hA))

/-- **The hop G3 at half its term** (`Sim/Plan.md`, G3 and G4, choice (a)). Under the same
hypotheses: the game G2 is won with its flag down at most as often as the game G3 is won with
its flag down, plus `(qROs + 2·qS) · (qROs + 2·qS) / 2^256`, halved. -/
theorem g2_le_g3_half {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] ≤
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] +
        ((qROs + 2 * qS : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 :=
  (g2_le_g3_add_hit H A).trans (add_le_add le_rfl (g3x_hit_le_half H hc hb A hA))

/-! ## The two terms against the fourth term of the statement -/

/-- The half term of G3 and the term of the early values, doubled, against the fourth term
of the statement doubled, in the extended non-negative numbers. -/
theorem g3half_g4_count (qS Q qROs : ℕ) (h1 : qS ≤ Q) (h2 : 4 * qS ≤ qROs) :
    ((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((qROs + 2 * qS : ℕ) : ℝ≥0∞) +
        2 * ((qS : ℝ≥0∞) * ((qROs + 2 * qS : ℕ) : ℝ≥0∞)) ≤
      2 * (3 * (Q : ℝ≥0∞) * qROs + ((qROs : ℝ≥0∞) + Q) ^ 2) := by
  have h := (Nat.cast_le (α := ℝ≥0∞)).2 (g4_count_fits_half qS Q qROs h1 h2)
  push_cast at h
  push_cast
  exact h

include H in
/-- **The half term of the hop G3 and a term `qS · (qROs + 2·qS) / 2^256` are together
within the fourth term of `signHashLoss`**, at `Q = slotSessions S qS` and `qROs`, under
`HashCostBound` and `SimBudget`, in a scheme with a slot: for every number of slots that is
not zero. -/
theorem g3half_g4_terms_le_fourth (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) :
    ((qROs + 2 * qS : ℕ) : ℝ≥0∞) *
          (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 +
        (qS : ℝ≥0∞) * (((qROs + 2 * qS : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ≤
      (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
        ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) / 2 ^ cmtHashBits := by
  have hn := g3half_g4_count qS (slotSessions S qS) qROs (Nat.le_mul_of_pos_left _ hK)
    (budget_four_le H hc hb)
  generalize ((qROs + 2 * qS : ℕ) : ℝ≥0∞) = Lr at hn ⊢
  generalize (3 * ((slotSessions S qS : ℕ) : ℝ≥0∞) * qROs +
    ((qROs : ℝ≥0∞) + ((slotSessions S qS : ℕ) : ℝ≥0∞)) ^ 2) = Fr at hn ⊢
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hinv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel h2 h2t
  have e : Lr * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 + (qS : ℝ≥0∞) * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹) =
      (Lr * Lr + 2 * ((qS : ℝ≥0∞) * Lr)) * ((2 : ℝ≥0∞) ^ 256)⁻¹ / 2 := by
    calc Lr * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹) / 2 + (qS : ℝ≥0∞) * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹)
        = Lr * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹) * 2⁻¹ +
            (qS : ℝ≥0∞) * (Lr * ((2 : ℝ≥0∞) ^ 256)⁻¹) * (2 * 2⁻¹) := by
          rw [hinv, mul_one, div_eq_mul_inv]
      _ = (Lr * Lr + 2 * ((qS : ℝ≥0∞) * Lr)) * ((2 : ℝ≥0∞) ^ 256)⁻¹ / 2 := by
          rw [div_eq_mul_inv]
          ring
  rw [e, ENNReal.div_le_iff h2 h2t, div_eq_mul_inv]
  change _ ≤ Fr * ((2 : ℝ≥0∞) ^ 256)⁻¹ * 2
  rw [mul_right_comm, mul_comm Fr 2]
  exact mul_le_mul' hn le_rfl

end Group101Proof
