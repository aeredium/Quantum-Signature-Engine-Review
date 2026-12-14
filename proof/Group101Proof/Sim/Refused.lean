import Group101Proof.Sim.Count
import Group101Proof.Sim.Hybrid

/-!
# The vector of a refused slot becomes uniform: one slot, and the hybrid from the piece on

`Sim/Plan.md`, section 5, hop G8 (the paper's Appendix G, Game 9). The game G7 draws a slot
whose challenge is short with the piece with the piece, and gives the vector computed back
from the full response whether or not the slot is answered. The game before the factor gives
a uniform vector in a refused slot. This file proves the hop for one slot of the game and
sums it over the places of a run, for a given matrix seed, first stage and piece.

* `givenDraw`, `shiftOf`, `fillU`, `fillC`, `fillR`, `fillV`: a refused slot with a given
  vector, and the four of them that the hop needs: a uniform vector, the vector computed back
  from a draw of the target, the commitment of a fresh mask, and a uniform vector less the
  challenge times the honest partial public key;
* `slot_six`: the hop for one slot, whatever follows, from `rejected_branch_bound` and the law
  of the response. A uniform vector less a fixed one is uniform, which is why the last filling
  stands where the hop has a uniform vector;
* `hybTail`, `hybWin`, `hybWin_aff`, `hybWin_zero`, `hybWin_last`: the hybrids of a game from
  the draw of the piece on, and their two ends;
* `hyb_sum`: the hop over the first `m` places, by induction on `m`. Nothing is subtracted:
  the differences are written by their two sides.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

open Classical in
/-- **A slot that is refused, with a given vector**: a seed; where its challenge is `short`
with the piece, no full response and the vector `v seed`; where it is not, the slot as the
simulator draws it. -/
noncomputable def givenDraw (short : S.Chal → S.Piece → Prop) (p : S.Piece)
    (v : H.Seed → S.Rk) : ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  ($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
    if short (H.ball seed) p then pure (seed, none, v seed) else simSlot H coin seed

/-- A vector less the challenge of a seed times the honest partial public key. -/
def shiftOf (rho : B32) (p : S.Piece) (v : S.Rk) : H.Seed → S.Rk :=
  fun seed => v - F.mulc (H.ball seed) (S.partialKey rho p)

open Classical in
/-- A refused slot with a vector that is drawn first: the event of what follows, with the
seed drawn first. -/
theorem prEvent_given_bind {V : Type} (src : ProbComp V) (short : S.Chal → S.Piece → Prop)
    (p : S.Piece) (v : V → H.Seed → S.Rk)
    (K : H.Seed × Option S.Mask × S.Rk → ProbComp Prop) :
    prEvent ((src >>= fun x => givenDraw H coin short p (v x)) >>= K) =
      prEvent (($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
        if short (H.ball seed) p then src >>= fun x => K (seed, none, v x seed)
        else simSlot H coin seed >>= K) := by
  classical
  unfold givenDraw
  simp only [bind_assoc]
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun seed _ => ?_
  by_cases h : short (H.ball seed) p
  · simp only [if_pos h, pure_bind]
  · simp only [if_neg h]
    exact OracleComp.prEvent_bind_const _ _

/-- **The hop of a refused slot, for one slot of the game** (`Sim/Plan.md`, G8; the paper's
Game 9 for one slot). Whatever follows and reads the slot through `normOut`: the slot of G7,
the refused slot with a uniform vector, and `M⁻¹` times the refused slot with the vector
computed back from a draw of the target, weigh at most as much as the slot of the game
before the factor, the refused slot with the commitment of a fresh mask, `M⁻¹` times the
refused slot with a uniform vector less the challenge times the honest partial public key,
and `ε * M⁻¹`. From `rejected_branch_bound` and the law of the response. -/
theorem slot_six {T : Terms} {short : S.Chal → S.Piece → Prop} (L : RejLaw F T short coin)
    (hT : TermsSane T) (rho : B32) (p : S.Piece)
    (K : H.Seed × Option S.Mask × S.Rk → ProbComp Prop) :
    prEvent (draw7 H F coin short rho p >>= fun a => K (normOut H a)) +
        prEvent ((($ᵗ S.Rk : ProbComp S.Rk) >>= fun u =>
          givenDraw H coin short p (fun _ => u)) >>= fun a => K (normOut H a)) +
        T.M⁻¹ * prEvent ((S.sampleTarget >>= fun z =>
          givenDraw H coin short p (shiftOf H F rho p (S.commit rho z))) >>=
            fun a => K (normOut H a)) ≤
      prEvent (realDraw H F coin short p >>= fun a => K (normOut H a)) +
        prEvent ((S.sampleMask >>= fun m =>
          givenDraw H coin short p (fun _ => S.commit rho m)) >>= fun a => K (normOut H a)) +
        T.M⁻¹ * prEvent ((($ᵗ S.Rk : ProbComp S.Rk) >>= fun u =>
          givenDraw H coin short p (shiftOf H F rho p u)) >>= fun a => K (normOut H a)) +
        T.eps * T.M⁻¹ := by
  classical
  have hM0 : T.M ≠ 0 := (zero_lt_one.trans hT.one_lt_M).ne'
  have hA : (draw7 H F coin short rho p >>= fun a => K (normOut H a)) =
      ($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
        if short (H.ball seed) p then shortSlot H F rho p seed >>= fun a => K (normOut H a)
        else simSlot H coin seed >>= fun a => K (normOut H a) := by
    unfold draw7
    rw [bind_assoc]
    refine bind_congr fun seed => ?_
    by_cases h : short (H.ball seed) p
    · simp only [if_pos h]
    · simp only [if_neg h]
  have hB : (realDraw H F coin short p >>= fun a => K (normOut H a)) =
      ($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
        if short (H.ball seed) p then
          realRej (F.zOf (H.ball seed) p <$> S.sampleMask) F.acc >>= fun zz =>
            ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => K (normOut H (seed, zz, u))
        else simSlot H coin seed >>= fun a => K (normOut H a) := by
    unfold realDraw simSlot
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun seed => ?_
    by_cases h : short (H.ball seed) p
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [hA, hB, prEvent_given_bind, prEvent_given_bind, prEvent_given_bind, prEvent_given_bind]
  refine Aff.prEvent_bind_six _ _ _ _ _ _ _ _ _ fun seed => ?_
  by_cases h : short (H.ball seed) p
  · simp only [if_pos h]
    have key := rejected_branch_bound S.sampleMask (F.zOf (H.ball seed) p) F.acc
      (fun z => S.commit rho z - F.mulc (H.ball seed) (S.partialKey rho p)) S.sampleTarget
      ($ᵗ S.Rk : ProbComp S.Rk) T.M T.eps hM0 hT.eps_lt.le (L.ratio _ _ h) (L.accept _ _ h)
      (fun r => K (seed, some (F.zOf (H.ball seed) p r), 0)) (fun v => K (seed, none, v))
    have e1 : (shortSlot H F rho p seed >>= fun a => K (normOut H a)) =
        S.sampleMask >>= fun r =>
          if F.acc (F.zOf (H.ball seed) p r) then K (seed, some (F.zOf (H.ball seed) p r), 0)
          else K (seed, none,
            S.commit rho (F.zOf (H.ball seed) p r) - F.mulc (H.ball seed) (S.partialKey rho p)) := by
      unfold shortSlot
      rw [bind_assoc]
      refine bind_congr fun m => ?_
      rw [pure_bind]
      by_cases ha : F.acc (F.zOf (H.ball seed) p m) = true
      · simp only [ha, ↓reduceIte]
        rfl
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rfl
    have e4 : prEvent (realRej (F.zOf (H.ball seed) p <$> S.sampleMask) F.acc >>= fun zz =>
          ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => K (normOut H (seed, zz, u))) =
        prEvent (S.sampleMask >>= fun r =>
          if F.acc (F.zOf (H.ball seed) p r) then K (seed, some (F.zOf (H.ball seed) p r), 0)
          else ($ᵗ S.Rk : ProbComp S.Rk) >>= fun v => K (seed, none, v)) := by
      unfold realRej
      rw [bind_map_left, bind_map_left]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun m _ => ?_
      by_cases ha : F.acc (F.zOf (H.ball seed) p m) = true
      · simp only [ha, ↓reduceIte]
        exact OracleComp.prEvent_bind_const ($ᵗ S.Rk : ProbComp S.Rk)
          (K (seed, some (F.zOf (H.ball seed) p m), 0))
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        rfl
    have e5 : (S.sampleMask >>= fun m => K (normOut H (seed, none, S.commit rho m))) =
        S.sampleMask >>= fun r => K (seed, none,
          S.commit rho (F.zOf (H.ball seed) p r) - F.mulc (H.ball seed) (S.partialKey rho p)) :=
      bind_congr fun m => by
        rw [F.commit_zOf, add_sub_cancel_right]
        rfl
    have e6 : prEvent (($ᵗ S.Rk : ProbComp S.Rk) >>= fun u =>
          K (normOut H (seed, none, shiftOf H F rho p u seed))) =
        prEvent (($ᵗ S.Rk : ProbComp S.Rk) >>= fun v => K (seed, none, v)) := by
      have h6 := prEvent_uniform_add (S := S) (-(F.mulc (H.ball seed) (S.partialKey rho p)))
        (fun v => K (seed, none, v)) (fun x => x)
      simp only [id_map'] at h6
      change prEvent (($ᵗ S.Rk : ProbComp S.Rk) >>= fun u =>
        K (seed, none, u - F.mulc (H.ball seed) (S.partialKey rho p))) = _
      simp only [sub_eq_add_neg]
      exact h6
    rw [e1, e4, e5, e6]
    exact key
  · simp only [if_neg h]
    exact le_self_add

/-! ## The hybrid for a game -/

/-- What follows the draw of the piece in a game whose slot draw depends on the count: the
second stage against the handler that counts, the verification, and the test of the win. -/
def hybTail (D : ℕ → Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (A : IdealAdversary S)
    (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H) (piece : S.Piece) :
    ProbComp Bool := do
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (cntImpl H F D) (A.main z.1.2 th pk)).run
    ((⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ }), 0)
  let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed) && !v.2.failed)

/-- When the draw does not depend on the count, this is the game with that slot draw. -/
theorem hybTail_const (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H)
    (piece : S.Piece) :
    hybTail H F (fun _ => D) A rho z piece = drawTail H F D A rho z piece := by
  have h := cnt_const H F D (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    ((⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }), 0)
  unfold hybTail drawTail
  dsimp only at h ⊢
  erw [← h, bind_map_left]

/-- The probability of a win in the hybrid with the open place `i` filled by `X`, from the
draw of the piece on. -/
noncomputable def hybWin (new old X : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ)
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H)
    (piece : S.Piece) : ℝ≥0∞ :=
  prEvent ((fun b => b = true) <$> hybTail H F (hybD H new old X i) A rho z piece)

/-- The probability of a win in a hybrid depends on its filling in the one way. -/
theorem hybWin_aff (new old : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ)
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H)
    (piece : S.Piece) :
    Aff (normOut H) (fun X => hybWin H F new old X i A rho z piece) := by
  refine (cnt_aff H F new old i (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }) 0
    (fun y => (fun b => b = true) <$>
      ((simulateQ (simBase H) (S.mldsa.verify
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed) && !v.2.failed)))).congr
    fun X => ?_
  unfold hybWin hybTail
  dsimp only
  rw [map_bind]

/-- The hybrid whose open place is the first, filled by `old`, is the game with the draw
`old`. -/
theorem hybWin_zero (new old : ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H)
    (piece : S.Piece) :
    hybWin H F new old old 0 A rho z piece =
      Pr{let b ← drawTail H F (fun _ => old) A rho z piece}[b = true] := by
  unfold hybWin
  rw [hybD_zero, hybTail_const]

/-- **The hybrid whose open place is beyond every slot of the run is the game with the draw
`new`**, for an adversary that starts at most `qS` attempts, from a state in which no session
waits. -/
theorem hybWin_last (new old X : ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × SimState H) (h0 : waiting z.2.sess = 0) (piece : S.Piece) :
    hybWin H F new old X (qS * S.slots) A rho z piece =
      Pr{let b ← drawTail H F (fun _ => new) A rho z piece}[b = true] := by
  rw [← hybTail_const]
  unfold hybWin hybTail
  dsimp only
  rw [cnt_reach H F new old X qS (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))) (hA.1 _ _ _)
    (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }) 0
    (by
      change 0 + waiting z.2.sess + qS ≤ qS
      rw [h0]
      omega)]

/-- The four fillings of the hop that are not a slot of a game: the refused slot with a
uniform vector. -/
noncomputable def fillU (short : S.Chal → S.Piece → Prop) (p : S.Piece) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => givenDraw H coin short p (fun _ => u)

/-- The refused slot with the vector computed back from a draw of the target. -/
noncomputable def fillC (short : S.Chal → S.Piece → Prop) (rho : B32) (p : S.Piece) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  S.sampleTarget >>= fun z => givenDraw H coin short p (shiftOf H F rho p (S.commit rho z))

/-- The refused slot with the commitment of a fresh mask. -/
noncomputable def fillR (short : S.Chal → S.Piece → Prop) (rho : B32) (p : S.Piece) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  S.sampleMask >>= fun m => givenDraw H coin short p (fun _ => S.commit rho m)

/-- The refused slot with a uniform vector less the challenge times the honest partial public
key. -/
noncomputable def fillV (short : S.Chal → S.Piece → Prop) (rho : B32) (p : S.Piece) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  ($ᵗ S.Rk : ProbComp S.Rk) >>= fun u => givenDraw H coin short p (shiftOf H F rho p u)

/-- **The hybrid over the first `m` places**, from the draw of the piece on. The game G7,
and for each place below `m` the hybrid filled by `fillU` and `M⁻¹` times the hybrid filled
by `fillC`, weigh at most as much as the hybrid with the open place `m` filled by the draw of
G7, and for each place below `m` the hybrid filled by `fillR`, `M⁻¹` times the hybrid filled
by `fillV`, and `ε * M⁻¹`. -/
theorem hyb_sum {T : Terms} {short : S.Chal → S.Piece → Prop} (L : RejLaw F T short coin)
    (hT : TermsSane T) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × SimState H) (piece : S.Piece) (m : ℕ) :
    Pr{let b ← drawTail H F (fun _ => draw7 H F coin short rho piece) A rho z piece}[b = true] +
        ∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
          (draw7 H F coin short rho piece) (fillU H coin short piece) i A rho z piece +
        T.M⁻¹ * ∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
          (draw7 H F coin short rho piece) (fillC H F coin short rho piece) i A rho z piece ≤
      hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
          (draw7 H F coin short rho piece) m A rho z piece +
        ∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
          (draw7 H F coin short rho piece) (fillR H coin short rho piece) i A rho z piece +
        T.M⁻¹ * ∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
          (draw7 H F coin short rho piece) (fillV H F coin short rho piece) i A rho z piece +
        (m : ℝ≥0∞) * (T.eps * T.M⁻¹) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, Nat.cast_zero, zero_mul]
    exact (hybWin_zero H F _ _ A rho z piece).ge
  | succ m ih =>
    have h6 := (hybWin_aff H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      m A rho z piece).six T.M⁻¹ (T.eps * T.M⁻¹) (draw7 H F coin short rho piece)
      (fillU H coin short piece) (fillC H F coin short rho piece)
      (realDraw H F coin short piece) (fillR H coin short rho piece)
      (fillV H F coin short rho piece) (fun K => slot_six H F coin L hT rho piece K)
    have hnew : hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
        (realDraw H F coin short piece) m A rho z piece =
        hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
          (draw7 H F coin short rho piece) (m + 1) A rho z piece := by
      unfold hybWin
      rw [hybD_new]
    rw [hnew] at h6
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (draw7 H F coin short rho piece) m A rho z piece = fm at ih h6
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (draw7 H F coin short rho piece) (m + 1) A rho z piece = fm1 at h6 ⊢
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (fillU H coin short piece) m A rho z piece = um at h6 ⊢
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (fillC H F coin short rho piece) m A rho z piece = cm at h6 ⊢
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (fillR H coin short rho piece) m A rho z piece = rm at h6 ⊢
    generalize hybWin H F (realDraw H F coin short piece) (draw7 H F coin short rho piece)
      (fillV H F coin short rho piece) m A rho z piece = vm at h6 ⊢
    generalize (∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
      (draw7 H F coin short rho piece) (fillU H coin short piece) i A rho z piece) = sU at ih ⊢
    generalize (∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
      (draw7 H F coin short rho piece) (fillC H F coin short rho piece) i A rho z piece) = sC
      at ih ⊢
    generalize (∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
      (draw7 H F coin short rho piece) (fillR H coin short rho piece) i A rho z piece) = sR
      at ih ⊢
    generalize (∑ i ∈ Finset.range m, hybWin H F (realDraw H F coin short piece)
      (draw7 H F coin short rho piece) (fillV H F coin short rho piece) i A rho z piece) = sV
      at ih ⊢
    generalize prEvent ((fun b => b = true) <$>
      drawTail H F (fun _ => draw7 H F coin short rho piece) A rho z piece) = w7 at ih ⊢
    calc w7 + (sU + um) + T.M⁻¹ * (sC + cm)
        = (w7 + sU + T.M⁻¹ * sC) + (um + T.M⁻¹ * cm) := by ring
      _ ≤ (fm + sR + T.M⁻¹ * sV + (m : ℝ≥0∞) * (T.eps * T.M⁻¹)) + (um + T.M⁻¹ * cm) :=
          add_le_add ih le_rfl
      _ = (fm + um + T.M⁻¹ * cm) + (sR + T.M⁻¹ * sV + (m : ℝ≥0∞) * (T.eps * T.M⁻¹)) := by ring
      _ ≤ (fm1 + rm + T.M⁻¹ * vm + T.eps * T.M⁻¹) +
            (sR + T.M⁻¹ * sV + (m : ℝ≥0∞) * (T.eps * T.M⁻¹)) := add_le_add h6 le_rfl
      _ = fm1 + (sR + rm) + T.M⁻¹ * (sV + vm) + ((m : ℝ≥0∞) + 1) * (T.eps * T.M⁻¹) := by ring

end Group101Proof
