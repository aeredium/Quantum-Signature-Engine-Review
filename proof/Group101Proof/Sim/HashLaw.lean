import Group101Proof.Sim.Simulator
import Group101Proof.Sim.HidingKernel
import Group101Proof.Proof.CeremonyHash

/-!
# What the shape of the hash gives for an answer of the commitment hash

`Sim/Plan.md`, section 3 and section 5, hops G2 and G3. By `HashShape` the commitment hash
and the message hash may be asked at the same input, and the commitment hash reads 32 bytes of
an answer that may hold more. Three facts about a uniform answer at an input of the commitment
hash follow from the two laws `cmtRead_cmtAns` and `cmtAns_uniform`, and they are what the hops
that write a commitment answer use:

* `cmtFill`, `cmtFill_uniform`: the answer the simulator writes, the 32 bytes it sent with a
  fresh rest, is a uniform answer when the 32 bytes are uniform;
* `cmtRead_joint`: a uniform answer with the 32 bytes read off it has the distribution of 32
  uniform bytes with an answer filled from them. It is the hypothesis `hjoint` of
  `deferred_hiding_fill`;
* `cmtRead_uniform`, `cmtRead_guess`, `cmtVal_guess`: the 32 bytes read off a uniform answer
  are uniform, so they are given ones with probability at most `1 / 2^256`. It is the bound
  that `collision_bound` and `fresh_bad_answer_bound` take for the commitment hash;
* `cmtIn_guess`, `cmt_hiding_fill`: `deferred_hiding_fill` for the commitment hash. For one
  commitment hash of a party on vectors drawn by any draw that gives each family of vectors
  probability at most `β`: the game in which the hash is the oracle's answer, and the game in
  which it is 32 uniform bytes and the answer is filled and written when the vectors are
  drawn, differ by at most `q * β` in the probability of every event, in both directions.
  This is the hop G2 for one attempt cut out of a game. The hop for the games is proven in
  `Sim/G2Uniform.lean` (`g2_two_sided`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The answer the simulator writes at an input of the commitment hash**: the 32 bytes it
sent, with a fresh rest. -/
def cmtFill (tr : B64) (i : Party) (w : Slot S → S.Rk) (v : B32) :
    ProbComp (S.roSpec.Range (H.cmtIn tr i w)) :=
  ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r => pure (H.cmtAns tr i w v r)

/-- **A filled answer reads as the 32 bytes it was filled from.** -/
theorem cmtFill_read (tr : B64) (i : Party) (w : Slot S → S.Rk) (v : B32)
    (u : S.roSpec.Range (H.cmtIn tr i w)) (hu : u ∈ support (cmtFill H tr i w v)) :
    H.cmtRead tr i w u = v := by
  obtain ⟨r, -, hu⟩ := (mem_support_bind_iff _ _ _).mp hu
  rw [support_pure, Set.mem_singleton_iff] at hu
  rw [hu, H.cmtRead_cmtAns]

/-- **An answer filled from 32 uniform bytes is a uniform answer.** -/
theorem cmtFill_uniform (tr : B64) (i : Party) (w : Slot S → S.Rk) :
    (($ᵗ B32 : ProbComp B32) >>= fun v => cmtFill H tr i w v) =ᵈ
      ($ᵗ S.roSpec.Range (H.cmtIn tr i w) : ProbComp (S.roSpec.Range (H.cmtIn tr i w))) :=
  evalDistEq_of_forall_prEvent_eq_output fun u => H.cmtAns_uniform tr i w u

/-- **A uniform answer with the 32 bytes read off it has the distribution of 32 uniform bytes
with an answer filled from them.** -/
theorem cmtRead_joint (tr : B64) (i : Party) (w : Slot S → S.Rk) :
    (($ᵗ S.roSpec.Range (H.cmtIn tr i w) : ProbComp (S.roSpec.Range (H.cmtIn tr i w))) >>=
        fun y => (pure (H.cmtRead tr i w y, y) :
          ProbComp (B32 × S.roSpec.Range (H.cmtIn tr i w)))) =ᵈ
      (($ᵗ B32 : ProbComp B32) >>= fun c => cmtFill H tr i w c >>= fun y =>
        (pure (c, y) : ProbComp (B32 × S.roSpec.Range (H.cmtIn tr i w)))) := by
  have h := ((cmtFill_uniform H tr i w).bind_left fun y =>
    (pure (H.cmtRead tr i w y, y) : ProbComp (B32 × S.roSpec.Range (H.cmtIn tr i w)))).symm
  have e : (($ᵗ B32 : ProbComp B32) >>= fun v => cmtFill H tr i w v) >>= (fun y =>
      (pure (H.cmtRead tr i w y, y) : ProbComp (B32 × S.roSpec.Range (H.cmtIn tr i w)))) =
      (($ᵗ B32 : ProbComp B32) >>= fun c => cmtFill H tr i w c >>= fun y =>
        (pure (c, y) : ProbComp (B32 × S.roSpec.Range (H.cmtIn tr i w)))) := by
    rw [bind_assoc]
    refine bind_congr fun c => ?_
    refine OracleComp.bind_congr_of_forall_mem_support _ fun y hy => ?_
    rw [cmtFill_read H tr i w c y hy]
  rwa [e] at h

/-- **The 32 bytes read off a uniform answer are uniform.** -/
theorem cmtRead_uniform (tr : B64) (i : Party) (w : Slot S → S.Rk) :
    (H.cmtRead tr i w <$> ($ᵗ S.roSpec.Range (H.cmtIn tr i w) :
        ProbComp (S.roSpec.Range (H.cmtIn tr i w)))) =ᵈ ($ᵗ B32 : ProbComp B32) := by
  have h := (cmtRead_joint H tr i w).bind_left fun p => (pure p.1 : ProbComp B32)
  simp only [bind_assoc, pure_bind] at h
  rw [map_eq_bind_pure_comp]
  refine h.trans ?_
  have e : (($ᵗ B32 : ProbComp B32) >>= fun c => cmtFill H tr i w c >>= fun _ =>
      (pure c : ProbComp B32)) =ᵈ (($ᵗ B32 : ProbComp B32) >>= fun c => pure c) :=
    EvalDistEq.bind_congr_of_support _ fun c _ => EvalDistEq.bind_const _ _
  rwa [bind_pure] at e

/-- **The 32 bytes read off a uniform answer are given ones with probability at most
`1 / 2^256`.** -/
theorem cmtRead_guess (tr : B64) (i : Party) (w : Slot S → S.Rk) (v : B32) :
    Pr{let u ← ($ᵗ S.roSpec.Range (H.cmtIn tr i w) :
        ProbComp (S.roSpec.Range (H.cmtIn tr i w)))}[H.cmtRead tr i w u = v] ≤
      ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := (cmtRead_uniform H tr i w).prEvent_eq (fun x => x = v)
  rw [prEvent_map] at h
  refine le_of_eq (h.trans ?_)
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast]

/-- **A uniform answer, at any input, carries given 32 bytes of commitment hash with
probability at most `1 / 2^256`.** At an input of the commitment hash this is `cmtRead_guess`;
at another input an answer carries none. -/
theorem cmtVal_guess (t : S.ιRO) (v : B32) :
    Pr{let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))}[H.cmtVal t u = some v] ≤
      ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  rcases hx : H.cmtOf t with _ | x
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
    have h := H.cmtVal_isSome t u (by rw [hu]; rfl)
    rw [hx] at h
    cases h
  · have ht := H.cmtIn_of_cmtOf t x hx
    subst ht
    refine le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => ?_)
      (cmtRead_guess H x.1 x.2.1 x.2.2 v)
    rw [H.cmtVal_cmtIn] at hu
    exact Option.some.inj hu

/-- **An input of the commitment hash is as hard to guess as the vectors hashed.** -/
theorem cmtIn_guess {σ : Type} (tr : σ → B64) (i : σ → Party)
    (samp : σ → ProbComp (Slot S → S.Rk)) (β : ℝ≥0∞)
    (hβ : ∀ s w, Pr{let x ← samp s}[x = w] ≤ β) (s : σ) (t : S.ιRO) :
    Pr{let x ← samp s}[H.cmtIn (tr s) (i s) x = t] ≤ β :=
  prEvent_input_le_of_injective (fun s x => H.cmtIn (tr s) (i s) x)
    (fun s x x' h => by
      have h1 := H.cmtOf_cmtIn (tr s) (i s) x
      have h2 := H.cmtOf_cmtIn (tr s) (i s) x'
      dsimp only at h
      rw [h, h2] at h1
      exact (congrArg (fun p : B64 × Party × (Slot S → S.Rk) => p.2.2)
        (Option.some.inj h1)).symm)
    samp β hβ s t

/-- The real game of one commitment hash: `hideRealC` at the input of the commitment hash,
with the 32 bytes read off the oracle's answer as the commitment. -/
def cmtRealGame {σ τ ω : Type} (tr : σ → B64) (i : σ → Party)
    (samp : σ → ProbComp (Slot S → S.Rk)) (A : OracleComp (unifSpec + S.roSpec) σ) (b : σ → Bool)
    (D : σ → B32 → OracleComp (unifSpec + S.roSpec) τ)
    (E : σ → τ → (Slot S → S.Rk) → S.roSpec.QueryCache → ProbComp ω)
    (Else : σ → S.roSpec.QueryCache → ProbComp ω) (c₀ : S.roSpec.QueryCache) : ProbComp ω :=
  hideRealC (fun s x => H.cmtIn (tr s) (i s) x) (fun s x => H.cmtRead (tr s) (i s) x)
    samp A b D E Else c₀

/-- The ideal game of one commitment hash: `hideIdealK` with 32 uniform bytes as the
commitment and the answer filled from them by `cmtFill` when the vectors are drawn. -/
def cmtIdealGame {σ τ ω : Type} (tr : σ → B64) (i : σ → Party)
    (samp : σ → ProbComp (Slot S → S.Rk)) (A : OracleComp (unifSpec + S.roSpec) σ) (b : σ → Bool)
    (D : σ → B32 → OracleComp (unifSpec + S.roSpec) τ)
    (E : σ → τ → (Slot S → S.Rk) → S.roSpec.QueryCache → ProbComp ω)
    (Else : σ → S.roSpec.QueryCache → ProbComp ω) (c₀ : S.roSpec.QueryCache) : ProbComp ω :=
  hideIdealK (fun s x => H.cmtIn (tr s) (i s) x) (fun s x c => cmtFill H (tr s) (i s) x c)
    (fun _ => ($ᵗ B32 : ProbComp B32)) samp A b D E Else c₀

/-- **Hiding for one commitment hash of the signing protocol** (`Sim/Plan.md`, G2, for one
attempt cut out of a game). The first stage leaves a state `s`, which fixes the value `tr s`
and the party `i s`. Where the test `b s` holds: in the real game the vectors are drawn by
`samp s`, the oracle is asked at the input of the commitment hash, and the second stage runs
on the 32 bytes read; in the ideal game the second stage runs on 32 uniform bytes, then the
vectors are drawn, and the answer written at the input is those bytes with a fresh rest
(`cmtFill`). If the draw gives each family of vectors probability at most `β` and the first two
stages ask the oracle at most `q` times, every event of what follows has probabilities in the
two games that differ by at most `q * β`. The inputs of the commitment hash need not be apart
from those of the message hash. -/
theorem cmt_hiding_fill {σ τ ω : Type} (tr : σ → B64) (i : σ → Party)
    (samp : σ → ProbComp (Slot S → S.Rk)) (β : ℝ≥0∞)
    (hβ : ∀ s w, Pr{let x ← samp s}[x = w] ≤ β)
    (A : OracleComp (unifSpec + S.roSpec) σ) (b : σ → Bool)
    (D : σ → B32 → OracleComp (unifSpec + S.roSpec) τ) {q : ℕ}
    (hAD : IsQueryBoundP
      (A >>= fun s => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (unifSpec + S.roSpec) B32) >>=
        fun c => (fun _ => s) <$> D s c)
      (fun t => Sum.elim (fun _ => false) (fun _ : S.ιRO => true) t = true) q)
    (E : σ → τ → (Slot S → S.Rk) → S.roSpec.QueryCache → ProbComp ω)
    (Else : σ → S.roSpec.QueryCache → ProbComp ω)
    (c₀ : S.roSpec.QueryCache) (hc₀ : ∀ s x, c₀ (H.cmtIn (tr s) (i s) x) = none)
    (P : ω → Prop) :
    Pr{let a ← cmtRealGame H tr i samp A b D E Else c₀}[P a] ≤
        Pr{let a ← cmtIdealGame H tr i samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β ∧
      Pr{let a ← cmtIdealGame H tr i samp A b D E Else c₀}[P a] ≤
        Pr{let a ← cmtRealGame H tr i samp A b D E Else c₀}[P a] + (q : ℝ≥0∞) * β :=
  deferred_hiding_fill (fun _ => true) (fun s x => H.cmtIn (tr s) (i s) x) (fun _ _ => rfl)
    samp β (fun s t => cmtIn_guess H tr i samp β hβ s t)
    (fun s x => H.cmtRead (tr s) (i s) x) (fun s x c => cmtFill H (tr s) (i s) x c)
    (fun _ => ($ᵗ B32 : ProbComp B32)) (fun s x => cmtRead_uniform H (tr s) (i s) x)
    (fun s x => cmtRead_joint H (tr s) (i s) x) A b D hAD E Else c₀ hc₀ P

end Group101Proof
