import Group101Proof.Sim.RejectedBranch
import Group101Proof.Statement.Target

/-!
# The slots of an attempt, for a scheme whose response has a shape

`Sim/Plan.md`, section 2 (D4, D5, D6) and section 5 (hops G6 and G9). The abstract scheme
gives the response of a slot as an arbitrary program. The hypotheses that the simulation
needs of it are definitions of the statement (`Statement/Target.lean`, "The hypotheses of the
simulation"), and the foundations of this folder are applied to them here:

* `RejShape S`: the response is a full response `zOf c p m`, a test `acc` on it, and the part
  `out` that is sent; the commitment of the full response is the commitment of the mask plus
  the challenge times the partial public key;
* `RejLaw F T short coin`: the two facts of the rejection lemma for the masks and the target
  of the scheme, with the `ε` and the `M` of the terms, for every challenge and piece that are
  `short`; and a coin of bias `M⁻¹`;
* `TermsSane T`: the terms are in the range in which the bound says something.

Proven from them:

* `slot_real_eq`: the commitment and the response of a slot, as the honest signer computes
  them from the mask, are the commitment computed back from the full response and the tested
  response (the paper's Games 6 and 7 for one slot: no loss);
* `slot_ratio`, `slots_ratio`: the tested responses of one slot, and of the `K` slots of an
  attempt, compare with the draws of the ideal sampler with the factor of the paper's Game 10
  and its `K`-th power;
* `factor_pow_le_renyi`: that factor, to the power of the number of slot sessions, is at most
  the factor `Terms.renyi` of the statement.

`coinScheme` is a small scheme with a sampler that rejects half of its masks; it shows that the
three hypotheses can be met together, with `M = 2` and `ε = 0`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **Bounds on the ratio multiply over the slots.** If the draws of each index compare with
the factor `r`, the `n` draws in order compare with `r ^ n`. -/
theorem RatioLe.slots {α : Type} : ∀ (n : ℕ) (f g : Fin n → ProbComp α) (r : ℝ≥0∞),
    (∀ i, RatioLe (f i) (g i) r) →
      RatioLe (Statement.finMapM n f) (Statement.finMapM n g) (r ^ n)
  | 0, _, _, _, _ => by
    rw [pow_zero]
    exact RatioLe.refl _
  | n + 1, f, g, r, h => by
    rw [pow_succ']
    change RatioLe (f 0 >>= fun a => Statement.finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))
      (g 0 >>= fun a => Statement.finMapM n (fun i => g i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest)) _
    refine RatioLe.bind (h 0) fun a _ => ?_
    exact RatioLe.bind_left (RatioLe.slots n _ _ r fun i => h i.succ) _

variable {S : Scheme}

/-- Terms in range have `M` above 1, as the rejection lemma asks. -/
theorem Statement.TermsSane.one_lt_M {T : Terms} (hT : TermsSane T) : 1 < T.M := by
  refine lt_of_lt_of_le ?_ hT.M_ge
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- **One slot as the honest signer computes it** (the paper's Games 6 and 7, for one slot).
For a scheme with the shape: the commitment of a fresh mask together with the response to a
challenge is the commitment computed back from the full response, the challenge and the
partial public key, together with the tested response. No probability changes. -/
theorem slot_real_eq (F : RejShape S) (rho : B32) (c : S.Chal) (p : S.Piece) :
    (S.sampleMask >>= fun m => (fun z => (S.commit rho m, z)) <$> S.respond c p m) =
      (fun z => (S.commit rho z - F.mulc c (S.partialKey rho p),
        if F.acc z then some (F.out z) else none)) <$> (F.zOf c p <$> S.sampleMask) := by
  rw [Functor.map_map, ← bind_pure_comp]
  refine bind_congr fun m => ?_
  rw [F.respond_eq, map_pure, F.commit_zOf, add_sub_cancel_right]

/-- **One slot against the ideal sampler** (the paper's Game 10, for one slot). For a short
pair of a challenge and a piece, the tested full response compares with the draw of the ideal
sampler with the factor `1 + ε / (M - 1)`. -/
theorem slot_ratio (F : RejShape S) {T : Terms} {short : S.Chal → S.Piece → Prop}
    {coin : ProbComp Bool} (L : RejLaw F T short coin) (hT : TermsSane T) (c : S.Chal)
    (p : S.Piece) (h : short c p) :
    RatioLe (realRej (F.zOf c p <$> S.sampleMask) F.acc) (idealRej S.sampleTarget coin)
      (1 + T.eps / (T.M - 1)) :=
  realRej_ratio _ _ _ _ T.M T.eps hT.one_lt_M hT.M_top hT.eps_lt.le L.coin_true
    (L.ratio c p h) (L.accept c p h)

/-- **The slots of an attempt against the ideal sampler.** With one challenge for each slot,
each short with the piece, the `K` tested full responses compare with `K` draws of the ideal
sampler with the factor `(1 + ε / (M - 1)) ^ K`. -/
theorem slots_ratio (F : RejShape S) {T : Terms} {short : S.Chal → S.Piece → Prop}
    {coin : ProbComp Bool} (L : RejLaw F T short coin) (hT : TermsSane T)
    (c : Slot S → S.Chal) (p : S.Piece) (h : ∀ s, short (c s) p) :
    RatioLe (finMapM S.slots fun s => realRej (F.zOf (c s) p <$> S.sampleMask) F.acc)
      (finMapM S.slots fun _ => idealRej S.sampleTarget coin)
      ((1 + T.eps / (T.M - 1)) ^ S.slots) :=
  RatioLe.slots S.slots _ _ _ fun s => slot_ratio F L hT (c s) p (h s)

/-- **The factor of the game is covered by the factor of the statement.** With `M` at least
3/2, the factor `1 + ε / (M - 1)` of one slot is at most `1 + 2 ε / (1 - ε)`, so its `Q`-th
power is at most `Terms.renyi T Q`. -/
theorem factor_pow_le_renyi {T : Terms} (hM : 3 / 2 ≤ T.M) (Q : ℕ) :
    (1 + T.eps / (T.M - 1)) ^ Q ≤ T.renyi Q := by
  unfold Terms.renyi
  refine pow_le_pow_left₀ zero_le (add_le_add le_rfl ?_) Q
  have h32 : (2 : ℝ≥0∞)⁻¹ + 1 = 3 / 2 := by
    rw [div_eq_mul_inv, show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul,
      ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top]
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ T.M - 1 :=
    ENNReal.le_sub_of_add_le_right one_ne_top (h32.le.trans hM)
  calc T.eps / (T.M - 1) ≤ T.eps / 2⁻¹ := ENNReal.div_le_div_left hhalf _
    _ = 2 * T.eps := by rw [div_eq_mul_inv, inv_inv, mul_comm]
    _ ≤ 2 * T.eps / (1 - T.eps) := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_right' (ENNReal.one_le_inv.2 tsub_le_self)

/-! ## The hypotheses can be met -/

/-- A scheme with one value in every type but the mask, which is one bit. A slot is answered
when the bit is set. It serves only to show that the hypotheses of this file are
consistent. -/
def coinScheme : Scheme where
  Msg := Unit
  Ctx := Unit
  Group := Unit
  PK := Unit
  LSK := Unit
  Sig := Unit
  Rk := Unit
  Piece := Unit
  Mask := Bool
  Chal := Unit
  Resp := Unit
  ιRO := Unit
  roSpec := fun _ => Unit
  slots := 1
  maxAttempts := 1
  mldsa := ⟨pure ((), ()), fun _ _ _ => pure (), fun _ _ _ => pure true⟩
  ctxDKG := ()
  ctxTrial := ()
  msgOfHash := fun _ => ()
  expandPiece := fun _ => ()
  dealerPiece := pure ()
  partialKey := fun _ _ => ()
  publicKey := fun _ _ => ()
  trOf := fun _ => default
  sampleMask := ($ᵗ Bool : ProbComp Bool)
  sampleTarget := pure true
  commit := fun _ _ => ()
  hashCommit := fun _ _ _ => pure default
  challenge := fun _ _ _ _ => pure ()
  respond := fun _ _ m => pure (if m then some () else none)
  combine := fun _ _ _ _ _ => pure none

/-- The shape of the response of `coinScheme`: the full response is the mask. -/
def coinShape : RejShape coinScheme where
  zOf := fun _ _ m => m
  acc := fun m => m
  out := fun _ => ()
  mulc := fun _ x => x
  respond_eq := fun _ _ _ => rfl
  commit_zOf := fun _ _ _ _ => rfl

/-- The terms of `coinScheme`: nothing escapes the test, and half of the masks pass it. -/
def coinTerms : Terms := ⟨0, 2, 0⟩

/-- The terms of `coinScheme` are in range. -/
theorem termsSane_coinTerms : TermsSane coinTerms where
  eps_lt := zero_lt_one
  M_ge := by
    change (3 : ℝ≥0∞) / 2 ≤ 2
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  M_top := by
    change (2 : ℝ≥0∞) ≠ ⊤
    norm_num
  negl_top := zero_ne_top

/-- A set bit in an event is at most half as likely as the event at the set bit. -/
theorem coin_ratio (q : Bool → Prop) :
    Pr{let z ← (fun m : Bool => m) <$> ($ᵗ Bool : ProbComp Bool)}[z = true ∧ q z] ≤
      (2 : ℝ≥0∞)⁻¹ * Pr{let z ← (pure true : ProbComp Bool)}[q z] := by
  classical
  rw [prEvent_map, prEvent_pure]
  by_cases hq : q true
  · simp only [hq, ↓reduceIte, mul_one]
    rw [← fairCoin_true]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  · simp only [hq, ↓reduceIte, mul_zero]
    refine (prEvent_eq_zero_of_forall_not _ _ fun z hz => hq ?_).le
    rw [← hz.1]
    exact hz.2

/-- The bit is set with probability one half. -/
theorem coin_accept :
    (1 - 0) * (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let z ← (fun m : Bool => m) <$> ($ᵗ Bool : ProbComp Bool)}[z = true] := by
  rw [prEvent_map, tsub_zero, one_mul, fairCoin_true]

/-- **The law of the response holds for `coinScheme`**, for every challenge and piece, with a
fair coin for the ideal sampler. -/
theorem rejLaw_coinScheme :
    RejLaw coinShape coinTerms (fun _ _ => True) ($ᵗ Bool : ProbComp Bool) where
  coin_true := fairCoin_true
  ratio := fun _ _ _ q => coin_ratio q
  accept := fun _ _ _ => coin_accept

/-- **The hypotheses of this file hold together for one scheme**, with terms in range and a
sampler that does reject. -/
theorem slot_hypotheses_satisfiable :
    ∃ (S : Scheme) (F : RejShape S) (T : Terms) (short : S.Chal → S.Piece → Prop)
      (coin : ProbComp Bool), RejLaw F T short coin ∧ TermsSane T ∧ (∃ c p, short c p) :=
  ⟨coinScheme, coinShape, coinTerms, fun _ _ => True, _, rejLaw_coinScheme,
    termsSane_coinTerms, (), (), trivial⟩

end Group101Proof
