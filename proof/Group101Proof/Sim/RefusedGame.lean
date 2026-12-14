import Group101Proof.Sim.Refused

/-!
# The vector of a refused slot becomes uniform: the hop G8

`Sim/Plan.md`, section 5, hop G8 (the paper's Appendix G, Game 9, and its Lemma G.2). The hop
for the games, with the two distinguishers as programs.

* `hopGame`: the game with a drawn place, whose slot at that place is filled by a given draw;
* `hopDist`: the same game from a given matrix seed and a given vector. It is the program of
  the two distinguishers;
* `hopGame_lazy`: a vector drawn in the slot may be drawn right after the matrix seed and
  handed in. This is where a Module-LWE game, which draws its vector first, meets a game that
  uses the vector at one slot of one attempt;
* `g7_g8_two_sided`: the hop with its differences written by their two sides, so that it can
  be added to other hops that use the same Module-LWE game before a distance is taken;
* `maskDist8`, `respDist8`: the distinguishers, and `maskMLWE_true`, `maskMLWE_false`,
  `respMLWE_true`, `respMLWE_false`: what each plays in each world of its game;
* `g7_le_g8`: the hop. The game G7 is won at most as often as the game before the factor
  (`g8Run`), plus `qS * K` times the sum of the Module-LWE advantage of `maskDist8`, `M⁻¹`
  times the Module-LWE advantage of `respDist8`, and `ε * M⁻¹`.

The bound is finer than the paper's, which pays `M / (M - 1)` on all three terms.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- Sums of three weighted terms on each side, for events after a common draw, with the
inequality asked on the possible outputs of the draw. -/
theorem prEvent_bind_six_w {P : Type} (pre : ProbComp P) (c₁ c₂ e : ℝ≥0∞)
    (a u x b r v : P → ProbComp Prop)
    (h : ∀ p ∈ support pre, prEvent (a p) + c₁ * prEvent (u p) + c₂ * prEvent (x p) ≤
      prEvent (b p) + c₁ * prEvent (r p) + c₂ * prEvent (v p) + e) :
    prEvent (pre >>= a) + c₁ * prEvent (pre >>= u) + c₂ * prEvent (pre >>= x) ≤
      prEvent (pre >>= b) + c₁ * prEvent (pre >>= r) + c₂ * prEvent (pre >>= v) + e := by
  let : MeasurableSpace P := ⊤
  have he : e = ∫⁻ _, e ∂𝒟[pre] := by
    rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  simp only [prEvent_bind_eq_lintegral']
  rw [he, ← lintegral_const_mul c₁ Measurable.of_discrete,
    ← lintegral_const_mul c₂ Measurable.of_discrete,
    ← lintegral_const_mul c₁ Measurable.of_discrete,
    ← lintegral_const_mul c₂ Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono_ae
    (evalDist.ae_of_forall_mem_support pre _ MeasurableSet.of_discrete h)

/-- **The game of the hop with a drawn place**: the game in which a place `i` below
`qS * K` is drawn; the slots before it are drawn as in the game before the factor, the slots
after it as in G7, and the slot at the place `i` by `X`. -/
noncomputable def hopGame (short : S.Chal → S.Piece → Prop)
    (X : B32 → S.Piece → ProbComp (H.Seed × Option S.Mask × S.Rk)) (A : IdealAdversary S)
    (qS : ℕ) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  let i ← unifIdx (qS * S.slots - 1)
  hybTail H F (hybD H (realDraw H F coin short piece) (draw7 H F coin short rho piece)
    (X rho piece) i.val) A rho z piece

/-- **The same game from a given matrix seed and a given vector**: the slot at the drawn
place is `giv rho piece v`. It is the program of a distinguisher of a Module-LWE game: it is
handed `rho` and `v`, draws the place and the piece itself, and plays the rest of the game. -/
noncomputable def hopDist (short : S.Chal → S.Piece → Prop)
    (giv : B32 → S.Piece → S.Rk → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) (qS : ℕ) (rho : B32) (v : S.Rk) : ProbComp Bool := do
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  let i ← unifIdx (qS * S.slots - 1)
  hybTail H F (hybD H (realDraw H F coin short piece) (draw7 H F coin short rho piece)
    (giv rho piece v) i.val) A rho z piece

/-- **A vector drawn in the slot may be handed in from outside.** The game whose slot at the
drawn place first draws a vector by `src rho` and then is `giv rho piece` of it, is won as
often as the game in which the vector is drawn right after the matrix seed and handed to
`hopDist`. -/
theorem hopGame_lazy (short : S.Chal → S.Piece → Prop) (src : B32 → ProbComp S.Rk)
    (giv : B32 → S.Piece → S.Rk → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) (qS : ℕ) :
    Pr{let b ← hopGame H F coin short (fun rho p => src rho >>= giv rho p) A qS}[b = true] =
      Pr{let b ← (do
        let rho ← ($ᵗ B32 : ProbComp B32)
        let v ← src rho
        hopDist H F coin short giv A qS rho v)}[b = true] := by
  unfold hopGame hopDist
  simp only [map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap (src rho)]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap (src rho)]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap (src rho)]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun i _ => ?_
  exact (hybWin_aff H F _ _ i.val A rho z piece).lazy (src rho) (giv rho piece)
    (fun v => (fun b => b = true) <$> hybTail H F (hybD H (realDraw H F coin short piece)
      (draw7 H F coin short rho piece) (giv rho piece v) i.val) A rho z piece) (fun _ => rfl)

/-- The hybrids at the places below `Q`, summed, are `Q` times the hybrid at a drawn place. -/
theorem sum_hybWin (new old X : ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H)
    (piece : S.Piece) (Q : ℕ) :
    ∑ i ∈ Finset.range Q, hybWin H F new old X i A rho z piece =
      (Q : ℝ≥0∞) * prEvent (unifIdx (Q - 1) >>= fun i =>
        (fun b => b = true) <$> hybTail H F (hybD H new old X i.val) A rho z piece) := by
  cases Q with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact (prEvent_unifIdx_bind n (fun i =>
      (fun b => b = true) <$> hybTail H F (hybD H new old X i) A rho z piece)).symm

/-- **The hop G8 for the games, with its differences written by their two sides**
(`Sim/Plan.md`, G8; the paper's Game 9). Under the law of the response and for terms in
range, for an adversary that starts at most `qS` attempts, with `Q = qS * K`: the game G7,
`Q` times the game of the hop with a refused slot of uniform vector, and `M⁻¹ * Q` times the
game of the hop with a refused slot whose vector is computed back from a draw of the target,
weigh at most as much as the game before the factor, `Q` times the game of the hop with a
refused slot whose vector is the commitment of a fresh mask, `M⁻¹ * Q` times the game of the
hop with a refused slot whose vector is uniform less the challenge times the honest partial
public key, and `Q * (ε * M⁻¹)`. Nothing is subtracted. -/
theorem g7_g8_two_sided {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g7Run H F coin short A}[b = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          Pr{let b ← hopGame H F coin short (fun _ p => fillU H coin short p) A qS}[b = true] +
        (T.M⁻¹ * ((qS * S.slots : ℕ) : ℝ≥0∞)) *
          Pr{let b ← hopGame H F coin short (fun rho p => fillC H F coin short rho p) A qS}[b = true] ≤
      Pr{let b ← g8Run H F coin short A}[b = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          Pr{let b ← hopGame H F coin short (fun rho p => fillR H coin short rho p) A qS}[b = true] +
        (T.M⁻¹ * ((qS * S.slots : ℕ) : ℝ≥0∞)) *
          Pr{let b ← hopGame H F coin short (fun rho p => fillV H F coin short rho p) A qS}[b = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) * (T.eps * T.M⁻¹) := by
  rw [g8Run_eq]
  unfold g7Run drawRun hopGame
  simp only [map_bind]
  refine prEvent_bind_six_w _ _ _ _ _ _ _ _ _ _ fun rho _ =>
    prEvent_bind_six_w _ _ _ _ _ _ _ _ _ _ fun z hz =>
    prEvent_bind_six_w _ _ _ _ _ _ _ _ _ _ fun piece _ => ?_
  have h0 : waiting z.2.sess = 0 := by
    rw [simBase_sess H _ _ z hz]
    exact waiting_none
  have hs := hyb_sum H F coin L hT A rho z piece (qS * S.slots)
  rw [hybWin_last H F _ _ _ A hA rho z h0 piece, sum_hybWin, sum_hybWin, sum_hybWin, sum_hybWin,
    ← mul_assoc, ← mul_assoc] at hs
  exact hs

/-! ## The two distinguishers -/

/-- **The distinguisher of the hop G8 for the Module-LWE game of the secret randomness**
(the paper's Game 9). Given a matrix seed and a vector, it plays the game of the hop from
that seed: it runs the first stage of the adversary, draws the piece and a place below
`qS * K`, and answers the signing queries as the game before the factor does before the
place and as G7 does after it; at the place, where the challenge is short with the piece, the
slot is refused and its vector is the vector given. It says whether the adversary won. It
only samples: every hash query is answered on the table of the game, so the program makes no
query to the hash functions of the scheme. Its work is that of one run of the game. -/
noncomputable def maskDist8 (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    B32 → S.Rk → SchemeComp S Bool :=
  fun rho v => liftM (hopDist H F coin short
    (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS rho v)

/-- **The distinguisher of the hop G8 for the Module-LWE game of the response distribution**
(the paper's Game 9). As `maskDist8`, but the vector of the refused slot at the drawn place
is the vector given less the challenge of the slot times the honest partial public key. -/
noncomputable def respDist8 (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    B32 → S.Rk → SchemeComp S Bool :=
  fun rho v => liftM (hopDist H F coin short
    (fun rho p v => givenDraw H coin short p (shiftOf H F rho p v)) A qS rho v)

/-- In the world of the masks, `maskDist8` plays the game of the hop with a refused slot
whose vector is the commitment of a fresh mask. -/
theorem maskMLWE_true (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist8 H F coin short A qS) true) {true} =
      Pr{let b ← hopGame H F coin short (fun rho p => fillR H coin short rho p) A qS}[b = true] := by
  have hX : (fun (rho : B32) (p : S.Piece) => fillR H coin short rho p) =
      fun rho p => (S.commit rho <$> S.sampleMask) >>= fun v =>
        givenDraw H coin short p (fun _ => v) := by
    funext rho p
    unfold fillR
    rw [bind_map_left]
  rw [hX, hopGame_lazy H F coin short (fun rho => S.commit rho <$> S.sampleMask)
    (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist8
  simp only [↓reduceIte, run'_lift_bind, run'_lift]

/-- In the uniform world, `maskDist8` plays the game of the hop with a refused slot of
uniform vector. -/
theorem maskMLWE_false (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist8 H F coin short A qS) false) {true} =
      Pr{let b ← hopGame H F coin short (fun _ p => fillU H coin short p) A qS}[b = true] := by
  have hX : (fun (_ : B32) (p : S.Piece) => fillU H coin short p) =
      fun _ p => ($ᵗ S.Rk : ProbComp S.Rk) >>= fun v =>
        givenDraw H coin short p (fun _ => v) := rfl
  rw [hX, hopGame_lazy H F coin short (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))
    (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist8
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]

/-- In the world of the target, `respDist8` plays the game of the hop with a refused slot
whose vector is computed back from a draw of the target. -/
theorem respMLWE_true (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (respMLWEGame S (respDist8 H F coin short A qS) true) {true} =
      Pr{let b ← hopGame H F coin short (fun rho p => fillC H F coin short rho p) A qS}[b = true] := by
  have hX : (fun (rho : B32) (p : S.Piece) => fillC H F coin short rho p) =
      fun rho p => (S.commit rho <$> S.sampleTarget) >>= fun v =>
        givenDraw H coin short p (shiftOf H F rho p v) := by
    funext rho p
    unfold fillC
    rw [bind_map_left]
  rw [hX, hopGame_lazy H F coin short (fun rho => S.commit rho <$> S.sampleTarget)
    (fun rho p v => givenDraw H coin short p (shiftOf H F rho p v)) A qS,
    schemeRuntime_evalDist_true]
  unfold respMLWEGame respDist8
  simp only [↓reduceIte, run'_lift_bind, run'_lift]

/-- In the uniform world, `respDist8` plays the game of the hop with a refused slot whose
vector is uniform less the challenge times the honest partial public key. -/
theorem respMLWE_false (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (respMLWEGame S (respDist8 H F coin short A qS) false) {true} =
      Pr{let b ← hopGame H F coin short (fun rho p => fillV H F coin short rho p) A qS}[b = true] := by
  have hX : (fun (rho : B32) (p : S.Piece) => fillV H F coin short rho p) =
      fun rho p => ($ᵗ S.Rk : ProbComp S.Rk) >>= fun v =>
        givenDraw H coin short p (shiftOf H F rho p v) := rfl
  rw [hX, hopGame_lazy H F coin short (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))
    (fun rho p v => givenDraw H coin short p (shiftOf H F rho p v)) A qS,
    schemeRuntime_evalDist_true]
  unfold respMLWEGame respDist8
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]

/-- **The hop G8** (`Sim/Plan.md`, G8; the paper's Game 9). Under the law of the response and
for terms in range, for an adversary that starts at most `qS` attempts: the game G7 is won at
most as often as the game before the factor, plus `qS * K` times the sum of the Module-LWE
advantage of `maskDist8` for the secret randomness, `M⁻¹` times the Module-LWE advantage of
`respDist8` for the response distribution, and `ε * M⁻¹`. -/
theorem g7_le_g8 {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g7Run H F coin short A}[b = true] ≤
      Pr{let b ← g8Run H F coin short A}[b = true] +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (maskMLWEAdvantage S (maskDist8 H F coin short A qS) +
            T.M⁻¹ * respMLWEAdvantage S (respDist8 H F coin short A qS) + T.eps * T.M⁻¹) := by
  have h2 := g7_g8_two_sided H F coin L hT A hA
  rw [← maskMLWE_false, ← maskMLWE_true, ← respMLWE_true, ← respMLWE_false] at h2
  have hm := le_add_distinguishAdvantage S (maskMLWEGame S (maskDist8 H F coin short A qS))
  have hr := le_add_distinguishAdvantage' S (respMLWEGame S (respDist8 H F coin short A qS))
  have hMinv : T.M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans hT.one_lt_M).ne'
  unfold maskMLWEAdvantage respMLWEAdvantage
  generalize distinguishAdvantage S (maskMLWEGame S (maskDist8 H F coin short A qS)) = am
    at hm ⊢
  generalize distinguishAdvantage S (respMLWEGame S (respDist8 H F coin short A qS)) = ar
    at hr ⊢
  have hmt : (schemeRuntime S).evalDist
      (maskMLWEGame S (maskDist8 H F coin short A qS) false) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hrt : (schemeRuntime S).evalDist
      (respMLWEGame S (respDist8 H F coin short A qS) true) {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  generalize (schemeRuntime S).evalDist
    (maskMLWEGame S (maskDist8 H F coin short A qS) true) {true} = mt at h2 hm
  generalize (schemeRuntime S).evalDist
    (maskMLWEGame S (maskDist8 H F coin short A qS) false) {true} = mf at h2 hm hmt
  generalize (schemeRuntime S).evalDist
    (respMLWEGame S (respDist8 H F coin short A qS) true) {true} = rt at h2 hr hrt
  generalize (schemeRuntime S).evalDist
    (respMLWEGame S (respDist8 H F coin short A qS) false) {true} = rf at h2 hr
  generalize Pr{let b ← g7Run H F coin short A}[b = true] = w7 at h2 ⊢
  generalize Pr{let b ← g8Run H F coin short A}[b = true] = w8 at h2 ⊢
  have hQ : ((qS * S.slots : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  generalize ((qS * S.slots : ℕ) : ℝ≥0∞) = Q at h2 hQ ⊢
  have hfin : Q * mf + T.M⁻¹ * Q * rt ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hQ hmt,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hMinv hQ) hrt⟩
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc w7 + (Q * mf + T.M⁻¹ * Q * rt)
      = w7 + Q * mf + T.M⁻¹ * Q * rt := by ring
    _ ≤ w8 + Q * mt + T.M⁻¹ * Q * rf + Q * (T.eps * T.M⁻¹) := h2
    _ ≤ w8 + Q * (mf + am) + T.M⁻¹ * Q * (rt + ar) + Q * (T.eps * T.M⁻¹) :=
        add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hm))
          (mul_le_mul' le_rfl hr)) le_rfl
    _ = w8 + Q * (am + T.M⁻¹ * ar + T.eps * T.M⁻¹) + (Q * mf + T.M⁻¹ * Q * rt) := by ring

end Group101Proof
