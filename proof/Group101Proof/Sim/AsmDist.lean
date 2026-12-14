import Group101Proof.Sim.Chain
import Group101Proof.Sim.G2Uniform
import Group101Proof.Sim.G4Hop
import Group101Proof.Sim.G5Hop

/-!
# One distinguisher for the three hops that use the Module-LWE game of the secret randomness

`Sim/PlanAssembly.md`, sections 1 and 2 (`Sim/Plan.md`, section 8, goal 6). The statement has
one program `Reductions.toMLWEMask` for the Module-LWE game of the secret randomness, and the
hops G2, G4 and G8 use that game with three distinguishers (`maskDist2`, `maskDist4`,
`maskDist8`), `qS`, `qS * K` and `qS * K` times. Here is the one program that plays one of
the three, drawn with the weights of those numbers:

* `prEvent_mix3`, `prEvent_mix3_two`: a program that draws a number below `n₁ + n₂ + n₃` and
  plays the first, the second or the third of three programs says `true` with the weighted
  mean of their three probabilities, as an identity with the sum;
* `asmDistRun`, `asmMaskDist`: the distinguisher;
* `asmMask_world`: in each world of its game, `qS + qS * K + qS * K` times its probability of
  `true` is `qS` times that of `maskDist2`, `qS * K` times that of `maskDist4` and `qS * K`
  times that of `maskDist8`. It is an identity: nothing is lost;
* `asm_uses_le`: `qS + qS * K + qS * K ≤ 3 * slotSessions S qS` when there is a slot.

An advantage is a distance, so no bound of the advantage of one of the three by the advantage
of the mixture holds in general; the identity of the worlds is what the assembly uses, with
the hops in their two-sided forms.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A weighted choice among three programs.** A program that, after a common draw, draws a
number below `n₁ + n₂ + n₃` and plays the first program when the number is below `n₁`, the
second when it is below `n₁ + n₂` and the third otherwise: `n₁ + n₂ + n₃` times its
probability of `true` is `n₁` times that of the first, `n₂` times that of the second and
`n₃` times that of the third, each after the same draw. -/
theorem prEvent_mix3 {α : Type} (X : ProbComp α) (n₁ n₂ n₃ : ℕ) (d₁ d₂ d₃ : α → ProbComp Bool) :
    ((n₁ + n₂ + n₃ : ℕ) : ℝ≥0∞) *
        Pr{let b ← X >>= fun x => unifIdx (n₁ + n₂ + n₃ - 1) >>= fun j =>
          if j.val < n₁ then d₁ x else if j.val < n₁ + n₂ then d₂ x else d₃ x}[b = true] =
      (n₁ : ℝ≥0∞) * Pr{let b ← X >>= d₁}[b = true] +
        (n₂ : ℝ≥0∞) * Pr{let b ← X >>= d₂}[b = true] +
        (n₃ : ℝ≥0∞) * Pr{let b ← X >>= d₃}[b = true] := by
  have key : Pr{let b ← X >>= fun x => unifIdx (n₁ + n₂ + n₃ - 1) >>= fun j =>
        if j.val < n₁ then d₁ x else if j.val < n₁ + n₂ then d₂ x else d₃ x}[b = true] =
      prEvent (unifIdx (n₁ + n₂ + n₃ - 1) >>= fun j =>
        (fun i : ℕ => X >>= fun x => (fun b => b = true) <$>
          (if i < n₁ then d₁ x else if i < n₁ + n₂ then d₂ x else d₃ x)) j.val) := by
    simp only [map_bind]
    exact OracleComp.prEvent_bind_bind_swap _ _ _
  rw [key]
  refine (unifIdx_sum (n₁ + n₂ + n₃) (fun i : ℕ => X >>= fun x => (fun b => b = true) <$>
    (if i < n₁ then d₁ x else if i < n₁ + n₂ then d₂ x else d₃ x))).trans ?_
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range n₁, prEvent (X >>= fun x => (fun b => b = true) <$>
        (if i < n₁ then d₁ x else if i < n₁ + n₂ then d₂ x else d₃ x)) =
      (n₁ : ℝ≥0∞) * Pr{let b ← X >>= d₁}[b = true] := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show (fun x => (fun b => b = true) <$>
          (if i < n₁ then d₁ x else if i < n₁ + n₂ then d₂ x else d₃ x)) =
        fun x => (fun b => b = true) <$> d₁ x from
          funext fun x => by rw [if_pos (Finset.mem_range.mp hi)]]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_bind]
  have h2 : ∑ i ∈ Finset.range n₂, prEvent (X >>= fun x => (fun b => b = true) <$>
        (if n₁ + i < n₁ then d₁ x else if n₁ + i < n₁ + n₂ then d₂ x else d₃ x)) =
      (n₂ : ℝ≥0∞) * Pr{let b ← X >>= d₂}[b = true] := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show (fun x => (fun b => b = true) <$>
          (if n₁ + i < n₁ then d₁ x else if n₁ + i < n₁ + n₂ then d₂ x else d₃ x)) =
        fun x => (fun b => b = true) <$> d₂ x from
          funext fun x => by
            rw [if_neg (by omega), if_pos (by have := Finset.mem_range.mp hi; omega)]]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_bind]
  have h3 : ∑ i ∈ Finset.range n₃, prEvent (X >>= fun x => (fun b => b = true) <$>
        (if n₁ + n₂ + i < n₁ then d₁ x else
          if n₁ + n₂ + i < n₁ + n₂ then d₂ x else d₃ x)) =
      (n₃ : ℝ≥0∞) * Pr{let b ← X >>= d₃}[b = true] := by
    rw [Finset.sum_congr rfl fun i _ => by
      rw [show (fun x => (fun b => b = true) <$>
          (if n₁ + n₂ + i < n₁ then d₁ x else
            if n₁ + n₂ + i < n₁ + n₂ then d₂ x else d₃ x)) =
        fun x => (fun b => b = true) <$> d₃ x from
          funext fun x => by rw [if_neg (by omega), if_neg (by omega)]]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_bind]
  rw [h1, h2, h3]

/-- **The same after two draws**, the second of which may read the first: the form of a
Module-LWE game, which draws the matrix seed and then the vector. -/
theorem prEvent_mix3_two {α β : Type} (X : ProbComp α) (Y : α → ProbComp β) (n₁ n₂ n₃ : ℕ)
    (d₁ d₂ d₃ : α → β → ProbComp Bool) :
    ((n₁ + n₂ + n₃ : ℕ) : ℝ≥0∞) *
        Pr{let b ← X >>= fun x => Y x >>= fun y => unifIdx (n₁ + n₂ + n₃ - 1) >>= fun j =>
          if j.val < n₁ then d₁ x y else if j.val < n₁ + n₂ then d₂ x y else d₃ x y}[b = true] =
      (n₁ : ℝ≥0∞) * Pr{let b ← X >>= fun x => Y x >>= fun y => d₁ x y}[b = true] +
        (n₂ : ℝ≥0∞) * Pr{let b ← X >>= fun x => Y x >>= fun y => d₂ x y}[b = true] +
        (n₃ : ℝ≥0∞) * Pr{let b ← X >>= fun x => Y x >>= fun y => d₃ x y}[b = true] := by
  have h := prEvent_mix3 (X >>= fun x => Y x >>= fun y => pure (x, y)) n₁ n₂ n₃
    (fun p => d₁ p.1 p.2) (fun p => d₂ p.1 p.2) (fun p => d₃ p.1 p.2)
  simp only [bind_assoc, pure_bind] at h
  exact h

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

/-- **What the one distinguisher runs**, from the matrix seed and the vector it is handed: it
draws a number below `qS + qS * K + qS * K`, and plays the program of the distinguisher of
the hop G2 when the number is below `qS`, that of the hop G4 when it is below `qS + qS * K`,
and that of the hop G8 otherwise, each on the seed and the vector it was handed. -/
noncomputable def asmDistRun (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ)
    (rho : B32) (v : S.Rk) : ProbComp Bool :=
  unifIdx (qS + qS * S.slots + qS * S.slots - 1) >>= fun j =>
    if j.val < qS then distRun H A qS rho v
    else if j.val < qS + qS * S.slots then dist4Run H A qS rho v
    else hopDist H F coin short (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS rho v

/-- **The one distinguisher for the Module-LWE game of the secret randomness**
(`Sim/PlanAssembly.md`, section 2; the paper's Games 2, 3 and 9). It is a program that only
samples: it makes no query to the hash functions of the scheme. Its work is one uniform draw
and one run of one of the three distinguishers `maskDist2`, `maskDist4`, `maskDist8`. The
weights of the draw are the numbers of times the three hops use the game: `qS`, `qS * K`
and `qS * K`. -/
noncomputable def asmMaskDist (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S)
    (qS : ℕ) : B32 → S.Rk → SchemeComp S Bool :=
  fun rho v => liftM (asmDistRun H F coin short A qS rho v)

/-- **The two worlds of the one distinguisher** (`Sim/PlanAssembly.md`, section 2, (mix)).
In each world of the Module-LWE game of the secret randomness, `qS + qS * K + qS * K` times
the probability that `asmMaskDist` says `true` is `qS` times that of `maskDist2`, `qS * K`
times that of `maskDist4` and `qS * K` times that of `maskDist8`. An identity, for every
scheme, adversary and number of attempts; no hypothesis. -/
theorem asmMask_world (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) (qS : ℕ)
    (b : Bool) :
    ((qS + qS * S.slots + qS * S.slots : ℕ) : ℝ≥0∞) *
        (schemeRuntime S).evalDist
          (maskMLWEGame S (asmMaskDist H F coin short A qS) b) {true} =
      (qS : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) b) {true} +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist4 H A qS) b) {true} +
        ((qS * S.slots : ℕ) : ℝ≥0∞) *
          (schemeRuntime S).evalDist
            (maskMLWEGame S (maskDist8 H F coin short A qS) b) {true} := by
  simp only [schemeRuntime_evalDist_true]
  unfold maskMLWEGame asmMaskDist maskDist2 maskDist4 maskDist8
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]
    exact prEvent_mix3_two ($ᵗ B32 : ProbComp B32) (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))
      qS (qS * S.slots) (qS * S.slots) (distRun H A qS) (dist4Run H A qS)
      (hopDist H F coin short (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS)
  · simp only [↓reduceIte, run'_lift_bind, run'_lift]
    exact prEvent_mix3_two ($ᵗ B32 : ProbComp B32) (fun rho => S.commit rho <$> S.sampleMask)
      qS (qS * S.slots) (qS * S.slots) (distRun H A qS) (dist4Run H A qS)
      (hopDist H F coin short (fun _ p v => givenDraw H coin short p (fun _ => v)) A qS)

/-- **The uses of the game are within three times the number of slot sessions**, in a scheme
with a slot: `qS + qS * K + qS * K ≤ 3 * slotSessions S qS`. -/
theorem asm_uses_le (hK : 0 < S.slots) (qS : ℕ) :
    qS + qS * S.slots + qS * S.slots ≤ 3 * slotSessions S qS := by
  unfold slotSessions
  have h : qS ≤ qS * S.slots := Nat.le_mul_of_pos_right qS hK
  have e : S.slots * qS = qS * S.slots := Nat.mul_comm _ _
  omega

end Group101Proof
