import Group101Proof.Engine.Stretch

/-!
# The points with integer coordinates of a weighted ball, counted without real numbers

`Engine/PlanRound2.md`, sections 2 to 4. For a finite index type `ι`, weights `w : ι → ℕ` and
`x : ι → ℤ`, `qf w x` is the weighted sum of the squares and `ballZ w T` the finite set of the
`x` with `qf w x ≤ T`.

* `card_stretch`: a ball whose threshold is `(1 + 1/K)²` times larger holds one point for each
  point of the smaller ball, and one more for each coordinate of such a point that is a nonzero
  multiple of `K`.
* `card_long`, `card_short`: for each coordinate, all but a small part of the points of a ball
  can be moved along that coordinate to a nonzero multiple of `K`, at most `P` of them to one.
* `ballZ_step`: with 2,816 coordinates and weights between 1 and 36, a ball whose threshold is
  `(1 + 1/K)²` times larger has at least `5049/5000` times the points.
* `ballZ_chain`: the same along `J` steps, with the thresholds compared by a linear condition.

Every argument is a count of a finite set by a map that is one-to-one or has small fibres.
-/

open Finset

namespace Group101Proof.Engine

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weighted sum of the squares of an integer vector. -/
def qf (w : ι → ℕ) (x : ι → ℤ) : ℤ := ∑ i, (w i : ℤ) * x i ^ 2

/-- The integer vectors of weighted square length at most `T`. The box only makes the set
finite (`mem_ballZ`). -/
def ballZ (w : ι → ℕ) (T : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-(T : ℤ)) T).filter fun x => qf w x ≤ T

omit [DecidableEq ι] in
theorem term_le_qf (w : ι → ℕ) (x : ι → ℤ) (i : ι) : (w i : ℤ) * x i ^ 2 ≤ qf w x :=
  Finset.single_le_sum (f := fun i => (w i : ℤ) * x i ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem qf_nonneg (w : ι → ℕ) (x : ι → ℤ) : 0 ≤ qf w x :=
  Finset.sum_nonneg fun j _ => by positivity

variable {w : ι → ℕ} {T T' : ℕ}

theorem mem_ballZ (hw : ∀ i, 1 ≤ w i) {x : ι → ℤ} : x ∈ ballZ w T ↔ qf w x ≤ T := by
  unfold ballZ
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have h1 := term_le_qf w x i
  have hw' : (1 : ℤ) ≤ w i := by exact_mod_cast hw i
  have h2 : x i ^ 2 ≤ (w i : ℤ) * x i ^ 2 := by nlinarith [sq_nonneg (x i)]
  have h4 := Int.le_self_sq (x i)
  have h5 : -x i ≤ x i ^ 2 := by
    have := Int.le_self_sq (-x i)
    rwa [neg_sq] at this
  rw [mem_Icc]
  constructor <;> linarith

theorem ballZ_mono (hw : ∀ i, 1 ≤ w i) (h : T ≤ T') : ballZ w T ⊆ ballZ w T' := by
  intro x hx
  rw [mem_ballZ hw] at hx ⊢
  exact le_trans hx (by exact_mod_cast h)

/-- The weighted sum of squares after one coordinate is changed. -/
theorem qf_update (w : ι → ℕ) (x : ι → ℤ) (i : ι) (v : ℤ) :
    qf w (Function.update x i v) = qf w x - w i * x i ^ 2 + w i * v ^ 2 := by
  unfold qf
  rw [Fintype.sum_eq_add_sum_compl i, Fintype.sum_eq_add_sum_compl i fun j => (w j : ℤ) * x j ^ 2]
  have h : ∑ j ∈ ({i} : Finset ι)ᶜ, (w j : ℤ) * Function.update x i v j ^ 2 =
      ∑ j ∈ ({i} : Finset ι)ᶜ, (w j : ℤ) * x j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (by simpa using hj)]
  rw [h, Function.update_self]
  ring

/-! ## The stretch -/

/-- The stretch of every coordinate, moved one unit toward zero at the coordinate named. -/
def strMap (o : Option ι) (x : ι → ℤ) : ι → ℤ :=
  fun j => if o = some j then strG (x j) else strF (x j)

/-- The points of a ball whose coordinate `i` is a nonzero multiple of `K`. -/
def divPts (w : ι → ℕ) (T : ℕ) (i : ι) : Finset (ι → ℤ) :=
  (ballZ w T).filter fun x => x i ≠ 0 ∧ x i % 281600 = 0

/-- The sources of the stretch: the ball, and for each coordinate the points of `divPts`. -/
def srcPts (w : ι → ℕ) (T : ℕ) : Option ι → Finset (ι → ℤ)
  | none => ballZ w T
  | some i => divPts w T i

theorem srcPts_ball (hw : ∀ i, 1 ≤ w i) {o : Option ι} {x : ι → ℤ} (h : x ∈ srcPts w T o) :
    qf w x ≤ T := by
  cases o with
  | none => exact (mem_ballZ hw).1 h
  | some i => exact (mem_ballZ hw).1 (mem_filter.1 h).1

theorem srcPts_div {i : ι} {x : ι → ℤ} (h : x ∈ srcPts w T (some i)) :
    x i ≠ 0 ∧ x i % 281600 = 0 := (mem_filter.1 h).2

theorem strC_strMap {o : Option ι} {x : ι → ℤ} (h : x ∈ srcPts w T o) (j : ι) :
    strC (strMap o x j) = x j := by
  unfold strMap
  split_ifs with ho
  · subst ho
    exact strC_strG (srcPts_div h).1 (srcPts_div h).2
  · exact strC_strF _

theorem strGap_strMap {o : Option ι} {x : ι → ℤ} (h : x ∈ srcPts w T o) (j : ι) :
    strGap (strMap o x j) ↔ o = some j := by
  unfold strMap
  split_ifs with ho
  · subst ho
    exact ⟨fun _ => rfl, fun _ => strGap_strG (srcPts_div h).1 (srcPts_div h).2⟩
  · exact ⟨fun hg => absurd hg (not_strGap_strF _), fun h' => absurd h' ho⟩

theorem strMap_sq {o : Option ι} {x : ι → ℤ} (h : x ∈ srcPts w T o) (j : ι) :
    281600 ^ 2 * strMap o x j ^ 2 ≤ 281601 ^ 2 * x j ^ 2 := by
  unfold strMap
  split_ifs with ho
  · subst ho
    have h1 := strG_sq (srcPts_div h).1
    have h2 := strF_sq (x j)
    linarith
  · exact strF_sq _

/-- **The stretch**: the larger ball holds a point for each point of the smaller one and one
more for each of its coordinates that is a nonzero multiple of `K`. -/
theorem card_stretch (hw : ∀ i, 1 ≤ w i) (h : 281601 ^ 2 * T ≤ 281600 ^ 2 * T') :
    (ballZ w T).card + ∑ i, (divPts w T i).card ≤ (ballZ w T').card := by
  have hc : ((univ : Finset (Option ι)).sigma (srcPts w T)).card =
      (ballZ w T).card + ∑ i, (divPts w T i).card := by
    rw [card_sigma, Fintype.sum_option]
    rfl
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun p => strMap p.1 p.2) ?_ ?_
  · intro p hp
    have hp' : p.2 ∈ srcPts w T p.1 := (mem_sigma.1 (mem_coe.1 hp)).2
    rw [mem_coe, mem_ballZ hw]
    have h1 : 281600 ^ 2 * qf w (strMap p.1 p.2) ≤ 281601 ^ 2 * qf w p.2 := by
      unfold qf
      rw [mul_sum, mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := strMap_sq hp' j
      have h3 : (0 : ℤ) ≤ w j := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    have h4 := srcPts_ball hw hp'
    have h5 : (281601 : ℤ) ^ 2 * T ≤ 281600 ^ 2 * T' := by exact_mod_cast h
    nlinarith
  · intro p hp p' hp' he
    obtain ⟨o, x⟩ := p
    obtain ⟨o', x'⟩ := p'
    have hq : x ∈ srcPts w T o := (mem_sigma.1 (mem_coe.1 hp)).2
    have hq' : x' ∈ srcPts w T o' := (mem_sigma.1 (mem_coe.1 hp')).2
    have he' : strMap o x = strMap o' x' := he
    have hx : x = x' := by
      funext j
      have := congrFun he' j
      rw [← strC_strMap hq j, ← strC_strMap hq' j]
      exact congrArg strC this
    have ho : o = o' := by
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some j =>
          have h1 := (strGap_strMap hq' j).2 rfl
          rw [← congrFun he' j] at h1
          exact absurd ((strGap_strMap hq j).1 h1) (by simp)
      | some i =>
        have h1 := (strGap_strMap hq i).2 rfl
        rw [congrFun he' i] at h1
        exact (strGap_strMap hq' i).1 h1 |>.symm
    subst hx
    subst ho
    rfl

/-! ## The long lines -/

/-- The points of a ball whose line along the coordinate `i` reaches `L0`. -/
def longPts (w : ι → ℕ) (T : ℕ) (i : ι) : Finset (ι → ℤ) :=
  (ballZ w T).filter fun x => qf w x - w i * x i ^ 2 + w i * 36326400 ^ 2 ≤ T

/-- The other points of the ball. -/
def shortPts (w : ι → ℕ) (T : ℕ) (i : ι) : Finset (ι → ℤ) :=
  (ballZ w T).filter fun x => ¬ qf w x - w i * x i ^ 2 + w i * 36326400 ^ 2 ≤ T

theorem card_long_add_short (w : ι → ℕ) (T : ℕ) (i : ι) :
    (longPts w T i).card + (shortPts w T i).card = (ballZ w T).card :=
  Finset.card_filter_add_card_filter_not _

/-- **The points on long lines are at most `P` times the points of `divPts`.** -/
theorem card_long (hw : ∀ i, 1 ≤ w i) (i : ι) :
    (longPts w T i).card ≤ 283800 * (divPts w T i).card := by
  refine card_le_mul_card_image_of_maps_to
    (f := fun x => Function.update x i (muK (x i))) ?_ 283800 ?_
  · intro x hx
    obtain ⟨hb, hl⟩ := mem_filter.1 hx
    rw [mem_ballZ hw] at hb
    refine mem_filter.2 ⟨(mem_ballZ hw).2 ?_, ?_⟩
    · rw [qf_update]
      have h3 : (0 : ℤ) ≤ w i := by positivity
      rcases muK_sq (x i) with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h h3]
      · nlinarith [mul_le_mul_of_nonneg_left h h3]
    · rw [Function.update_self]
      exact ⟨muK_ne_zero _, muK_mod _⟩
  · intro z _
    have hI : (Finset.Icc (muLo (z i)) (muLo (z i) + 283799)).card = 283800 := by
      rw [Int.card_Icc]
      omega
    rw [← hI]
    refine Finset.card_le_card_of_injOn (fun x => x i) ?_ ?_
    · intro x hx
      have hz : Function.update x i (muK (x i)) = z := (mem_filter.1 (mem_coe.1 hx)).2
      have hzi : z i = muK (x i) := by rw [← hz, Function.update_self]
      rw [mem_coe, mem_Icc, hzi]
      exact muK_fiber (x i)
    · intro x hx x' hx' he
      have hz : Function.update x i (muK (x i)) = z := (mem_filter.1 (mem_coe.1 hx)).2
      have hz' : Function.update x' i (muK (x' i)) = z := (mem_filter.1 (mem_coe.1 hx')).2
      funext j
      by_cases hj : j = i
      · subst hj
        exact he
      · have h1 := congrFun hz j
        have h2 := congrFun hz' j
        rw [Function.update_of_ne hj] at h1 h2
        rw [h1, h2]

/-! ## The short lines -/

/-- The points of a ball with coordinate `i` zero whose line along `i` reaches `L1`. -/
def corePts (w : ι → ℕ) (T : ℕ) (i : ι) (L1 : ℕ) : Finset (ι → ℤ) :=
  (ballZ w T).filter fun y => y i = 0 ∧ qf w y + w i * (L1 : ℤ) ^ 2 ≤ T

theorem card_core (hw : ∀ i, 1 ≤ w i) (i : ι) (L1 : ℕ) :
    (corePts w T i L1).card * (2 * L1 + 1) ≤ (ballZ w T).card := by
  have hI : (Finset.Icc (-(L1 : ℤ)) L1).card = 2 * L1 + 1 := by
    rw [Int.card_Icc]
    omega
  rw [← hI, ← card_product]
  refine Finset.card_le_card_of_injOn (fun p => Function.update p.1 i p.2) ?_ ?_
  · intro p hp
    obtain ⟨hy, ht⟩ := mem_product.1 (mem_coe.1 hp)
    obtain ⟨_, hy0, hyq⟩ := mem_filter.1 hy
    rw [mem_Icc] at ht
    rw [mem_coe, mem_ballZ hw, qf_update, hy0]
    have h3 : (0 : ℤ) ≤ w i := by positivity
    have h4 : p.2 ^ 2 ≤ (L1 : ℤ) ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_le_mul_of_nonneg_left h4 h3]
  · intro p hp p' hp' he
    have hy0 := (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1).2.1
    have hy0' := (mem_filter.1 (mem_product.1 (mem_coe.1 hp')).1).2.1
    have he' : Function.update p.1 i p.2 = Function.update p'.1 i p'.2 := he
    refine Prod.ext ?_ ?_
    · funext j
      by_cases hj : j = i
      · subst hj
        rw [hy0, hy0']
      · have := congrFun he' j
        rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
    · have := congrFun he' i
      rwa [Function.update_self, Function.update_self] at this

/-- The weighted square of a coordinate, taken as zero at `i`. -/
def offSq (w : ι → ℕ) (i : ι) (x : ι → ℤ) (j : ι) : ℤ := if j = i then 0 else (w j : ℤ) * x j ^ 2

theorem sum_offSq (w : ι → ℕ) (i : ι) (x : ι → ℤ) :
    ∑ j, offSq w i x j = qf w x - w i * x i ^ 2 := by
  have h := qf_update w x i 0
  have h2 : qf w (Function.update x i 0) = ∑ j, offSq w i x j := by
    unfold qf offSq
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      simp only [hj, ↓reduceIte]
  rw [← h2, h]
  ring

theorem exists_bigIdx (w : ι → ℕ) (i : ι) (x : ι → ℤ) :
    ∃ k, ∀ j, offSq w i x j ≤ offSq w i x k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image univ (offSq w i x) ⟨i, mem_univ i⟩
  exact ⟨k, fun j => hk j (mem_univ j)⟩

/-- An index other than `i` where the weighted square is largest. -/
noncomputable def bigIdx (w : ι → ℕ) (i : ι) (x : ι → ℤ) : ι :=
  Classical.choose (exists_bigIdx w i x)

theorem bigIdx_spec (w : ι → ℕ) (i : ι) (x : ι → ℤ) (j : ι) :
    offSq w i x j ≤ offSq w i x (bigIdx w i x) :=
  Classical.choose_spec (exists_bigIdx w i x) j

/-- A point with its largest coordinate halved and its coordinate `i` set to zero. -/
noncomputable def shrink (w : ι → ℕ) (i : ι) (x : ι → ℤ) : ι → ℤ :=
  Function.update (Function.update x (bigIdx w i x) (halfZ (x (bigIdx w i x)))) i 0

/-- The shrunk point is shorter by the factor `1 - 3/(4n)`. -/
theorem qf_shrink (w : ι → ℕ) (i : ι) (x : ι → ℤ) :
    4 * (Fintype.card ι : ℤ) * qf w (shrink w i x) ≤
      (4 * (Fintype.card ι : ℤ) - 3) * (qf w x - w i * x i ^ 2) := by
  have hsum := sum_offSq w i x
  have hmax : ∑ j, offSq w i x j ≤ (Fintype.card ι : ℤ) * offSq w i x (bigIdx w i x) := by
    have := Finset.sum_le_card_nsmul univ (offSq w i x) _ fun j _ => bigIdx_spec w i x j
    simpa [Finset.card_univ] using this
  rw [hsum] at hmax
  have hn : (0 : ℤ) ≤ Fintype.card ι := by positivity
  by_cases hk : bigIdx w i x = i
  · have h1 : shrink w i x = Function.update x i 0 := by
      unfold shrink
      rw [hk, Function.update_idem]
    have h2 : offSq w i x (bigIdx w i x) = 0 := by
      simp only [offSq, hk, ↓reduceIte]
    rw [h1, qf_update]
    rw [h2] at hmax
    nlinarith
  · have h2 : offSq w i x (bigIdx w i x) =
        (w (bigIdx w i x) : ℤ) * x (bigIdx w i x) ^ 2 := by
      simp only [offSq, hk, ↓reduceIte]
    have h1 : qf w (shrink w i x) = qf w x - w (bigIdx w i x) * x (bigIdx w i x) ^ 2 +
        w (bigIdx w i x) * halfZ (x (bigIdx w i x)) ^ 2 - w i * x i ^ 2 := by
      unfold shrink
      rw [qf_update, qf_update, Function.update_of_ne (Ne.symm hk)]
      ring
    rw [h2] at hmax
    have h3 := halfZ_sq (x (bigIdx w i x))
    have h4 : (0 : ℤ) ≤ w (bigIdx w i x) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [h1]
    nlinarith

/-- A point from its shrunk point, the index, and the two coordinates changed. -/
theorem shrink_back (w : ι → ℕ) (i : ι) (x : ι → ℤ) :
    x = Function.update (Function.update (shrink w i x) (bigIdx w i x) (x (bigIdx w i x)))
      i (x i) := by
  funext j
  unfold shrink
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    by_cases hk : j = bigIdx w i x
    · rw [hk, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne hj, Function.update_of_ne hk]

/-- **The points on short lines are few**: at most `3n(2 L0 - 1)` for each point of `corePts`. -/
theorem card_short (hw : ∀ i, 1 ≤ w i) (hW : ∀ i, w i ≤ 36) (i : ι) (L1 : ℕ)
    (hT : 4 * Fintype.card ι * 36 * L1 ^ 2 ≤ 3 * T) :
    (shortPts w T i).card ≤
      Fintype.card ι * (3 * (72652799 * (corePts w T i L1).card)) := by
  have hI1 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by
    rw [Int.card_Icc]
    rfl
  have hI2 : (Finset.Icc (-36326399 : ℤ) 36326399).card = 72652799 := by
    rw [Int.card_Icc]
    rfl
  have hc : ((univ : Finset ι) ×ˢ ((Finset.Icc (-1 : ℤ) 1) ×ˢ
      ((Finset.Icc (-36326399 : ℤ) 36326399) ×ˢ corePts w T i L1))).card =
      Fintype.card ι * (3 * (72652799 * (corePts w T i L1).card)) := by
    rw [card_product, card_product, card_product, hI1, hI2, Finset.card_univ]
  rw [← hc]
  refine Finset.card_le_card_of_injOn
    (fun x => (bigIdx w i x, x (bigIdx w i x) - 2 * halfZ (x (bigIdx w i x)), x i,
      shrink w i x)) ?_ ?_
  · intro x hx
    obtain ⟨hb, hs⟩ := mem_filter.1 (mem_coe.1 hx)
    rw [mem_ballZ hw] at hb
    have h3 : (0 : ℤ) < w i := by exact_mod_cast hw i
    have hW' : (w i : ℤ) ≤ 36 := by exact_mod_cast hW i
    have hxi : x i ^ 2 < (36326400 : ℤ) ^ 2 := by
      by_contra hcon
      have hcon' := not_lt.1 hcon
      apply hs
      nlinarith [mul_le_mul_of_nonneg_left hcon' h3.le]
    have hab := abs_lt_of_sq_lt_sq' hxi (by norm_num)
    have hq := qf_shrink w i x
    have hT' : 4 * (Fintype.card ι : ℤ) * 36 * (L1 : ℤ) ^ 2 ≤ 3 * T := by exact_mod_cast hT
    have hnpos : (1 : ℤ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have hsq : (0 : ℤ) ≤ w i * x i ^ 2 := by positivity
    have hL : (0 : ℤ) ≤ (L1 : ℤ) ^ 2 := by positivity
    have hcore : qf w (shrink w i x) + w i * (L1 : ℤ) ^ 2 ≤ T := by
      have h6 : 4 * (Fintype.card ι : ℤ) * (qf w (shrink w i x) + w i * (L1 : ℤ) ^ 2) ≤
          4 * (Fintype.card ι : ℤ) * T := by
        have h7 : (4 * (Fintype.card ι : ℤ) - 3) * (qf w x - w i * x i ^ 2) ≤
            (4 * (Fintype.card ι : ℤ) - 3) * T :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h8 : 4 * (Fintype.card ι : ℤ) * (w i * (L1 : ℤ) ^ 2) ≤
            4 * (Fintype.card ι : ℤ) * 36 * (L1 : ℤ) ^ 2 := by
          have : (w i : ℤ) * (L1 : ℤ) ^ 2 ≤ 36 * (L1 : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_right hW' hL
          nlinarith
        nlinarith
      exact le_of_mul_le_mul_left h6 (by linarith)
    have hshr : shrink w i x ∈ corePts w T i L1 := by
      refine mem_filter.2 ⟨(mem_ballZ hw).2 ?_, ?_, hcore⟩
      · nlinarith [mul_nonneg h3.le hL]
      · unfold shrink
        rw [Function.update_self]
    have hr := halfZ_rem (x (bigIdx w i x))
    rw [mem_coe, mem_product, mem_product, mem_product, mem_Icc, mem_Icc]
    exact ⟨mem_univ _, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      ⟨by linarith [hab.1], by linarith [hab.2]⟩, hshr⟩
  · intro x _ y _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hk, hr, hi, hs⟩ := he
    have hxk : x (bigIdx w i x) = y (bigIdx w i y) := by
      by_cases hki : bigIdx w i x = i
      · rw [← hk, hki]
        exact hi
      · have h1 : shrink w i x (bigIdx w i x) = halfZ (x (bigIdx w i x)) := by
          unfold shrink
          rw [Function.update_of_ne hki, Function.update_self]
        have h2 : shrink w i y (bigIdx w i y) = halfZ (y (bigIdx w i y)) := by
          unfold shrink
          rw [Function.update_of_ne (hk ▸ hki), Function.update_self]
        have h3 : halfZ (x (bigIdx w i x)) = halfZ (y (bigIdx w i y)) := by
          rw [← h1, ← h2, hs, hk]
        linarith
    calc x = Function.update (Function.update (shrink w i x) (bigIdx w i x)
          (x (bigIdx w i x))) i (x i) := shrink_back w i x
      _ = Function.update (Function.update (shrink w i y) (bigIdx w i y)
          (y (bigIdx w i y))) i (y i) := by rw [hs, hxk, hk, hi]
      _ = y := (shrink_back w i y).symm

/-! ## One step, and the chain -/

/-- **One step**: with 2,816 coordinates and weights between 1 and 36, a ball whose threshold
is `(1 + 1/K)²` times larger has at least `5049/5000` times the points, when the smaller
threshold is at least `4·2816·36·L1²/3` with `L1 = 35·10^12`; the numeral is `4·2816·36·L1²`. -/
theorem ballZ_step (hw : ∀ i, 1 ≤ w i) (hW : ∀ i, w i ≤ 36) (hn : Fintype.card ι = 2816)
    (h : 281601 ^ 2 * T ≤ 281600 ^ 2 * T')
    (hT : 496742400000000000000000000000000 ≤ 3 * T) :
    5049 * (ballZ w T).card ≤ 5000 * (ballZ w T').card := by
  have hstr := card_stretch hw h
  have hT' : 4 * Fintype.card ι * 36 * 35000000000000 ^ 2 ≤ 3 * T := by
    rewrite [hn]
    exact le_trans (by norm_num) hT
  have hi : ∀ i : ι, 70000000000001 * (ballZ w T).card ≤
      70000000000001 * 283800 * (divPts w T i).card +
        2816 * 3 * 72652799 * (ballZ w T).card := by
    intro i
    have h1 := card_long_add_short w T i
    have h2 := card_long (T := T) hw i
    have h3 := card_short hw hW i 35000000000000 hT'
    have h4 := card_core (T := T) hw i 35000000000000
    rewrite [hn] at h3
    have h5 : (shortPts w T i).card * (2 * 35000000000000 + 1) ≤
        2816 * (3 * (72652799 * (corePts w T i 35000000000000).card)) *
          (2 * 35000000000000 + 1) := Nat.mul_le_mul_right _ h3
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => hi i
  rw [Finset.sum_const, Finset.card_univ, hn, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hn, smul_eq_mul, smul_eq_mul] at hsum
  generalize ∑ i, (divPts w T i).card = S at hstr hsum
  omega

/-- **The chain**: `J` steps, between thresholds compared by a linear condition. -/
theorem ballZ_chain (hw : ∀ i, 1 ≤ w i) (hW : ∀ i, w i ≤ 36) (hn : Fintype.card ι = 2816)
    (Ttop : ℕ) : ∀ (J T T' : ℕ), 496742400000000000000000000000000 ≤ 3 * T → T' ≤ Ttop →
      281601 * T + J * (2 * Ttop + 281601) ≤ 281601 * T' →
      5049 ^ J * (ballZ w T).card ≤ 5000 ^ J * (ballZ w T').card := by
  intro J
  induction J with
  | zero =>
    intro T T' _ _ h
    rewrite [Nat.zero_mul, Nat.add_zero] at h
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact Finset.card_le_card (ballZ_mono hw (Nat.le_of_mul_le_mul_left h (by norm_num)))
  | succ J ih =>
    intro T T' hT htop h
    have hdm := Nat.div_add_mod (79298560000 * T') 79299123201
    have hlt := Nat.mod_lt (79298560000 * T') (by norm_num : 0 < 79299123201)
    have hsm : (J + 1) * (2 * Ttop + 281601) =
        J * (2 * Ttop + 281601) + (2 * Ttop + 281601) := Nat.succ_mul _ _
    rewrite [hsm] at h
    obtain ⟨m, hm⟩ : ∃ m, J * (2 * Ttop + 281601) = m := ⟨_, rfl⟩
    rewrite [hm] at h
    have h1 : 281601 * T + m ≤ 281601 * (79298560000 * T' / 79299123201) := by omega
    have hih := ih T (79298560000 * T' / 79299123201) hT (by omega) (by rewrite [hm]; exact h1)
    have hTT : T ≤ 79298560000 * T' / 79299123201 :=
      Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h1) (by norm_num)
    have hst := ballZ_step (w := w) (T := 79298560000 * T' / 79299123201) (T' := T') hw hW hn
      (by norm_num; omega) (le_trans hT (Nat.mul_le_mul_left 3 hTT))
    calc 5049 ^ (J + 1) * (ballZ w T).card
        = 5049 * (5049 ^ J * (ballZ w T).card) := by ring
      _ ≤ 5049 * (5000 ^ J * (ballZ w (79298560000 * T' / 79299123201)).card) :=
        Nat.mul_le_mul_left _ hih
      _ = 5000 ^ J * (5049 * (ballZ w (79298560000 * T' / 79299123201)).card) := by ring
      _ ≤ 5000 ^ J * (5000 * (ballZ w T').card) := Nat.mul_le_mul_left _ hst
      _ = 5000 ^ (J + 1) * (ballZ w T').card := by ring

end Group101Proof.Engine
