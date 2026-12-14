import Group101Proof.StepA.TransferApart

/-!
# The two data that an honest party without the separation needs

`StepA/PlanRound2.md`, section "Party 0 without the separation". Where the commitment inputs
of the honest party can be message-hash inputs, step A needs another forger, which reserves a
pair for every attempt. That forger needs two data that neither the statement nor the
premises of this folder have. They are defined here and nothing is proven from them: no
theorem of this folder takes them as a premise.

* `FreshPairs S`: a program that draws a pair of a message and a context string, and a number
  `gamma` that bounds the probability of every pair;
* `MuSplit H`: an answer at a message-hash input is read as 32 bytes and a rest; the value of
  the message hash is a function `muOf` of the two; the reading of a uniform answer is uniform
  32 bytes and a uniform rest; and where a commitment answer made of 32 bytes and a rest stands
  at a message-hash input, the value read there is `muOf` of the two;
* `hashFreshPairs`, `hashMuSplit`: the scheme `hashScheme` of `Sim/ShapeWitness.lean`, in which
  the commitment inputs of party 0 are message-hash inputs, has both, with
  `gamma = 1 / q^(n·k)`;
* `hash_not_apart`, `hash_chalMuTied`, `hash_reserved_data`: in that scheme party 0 has no
  `CmtMuApart`, `ChalMuTied` holds, and the two data exist. So the case the data are for is
  not empty.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A supply of fresh pairs.** A program that draws a pair of a message and a context
string, with every pair of probability at most `gamma`. -/
structure FreshPairs (S : Scheme) where
  /-- The draw of a pair. -/
  draw : ProbComp (S.Msg × S.Ctx)
  /-- The bound on the probability of one pair. -/
  gamma : ℝ≥0∞
  /-- Every pair is drawn with probability at most `gamma`. -/
  guess : ∀ x : S.Msg × S.Ctx, Pr{let p ← draw}[p = x] ≤ gamma

/-- **The reading of an answer at a message-hash input as 32 bytes and a rest.** -/
structure MuSplit {S : Scheme} (H : HashShape S) where
  /-- The value of the message hash, from the 32 bytes and the rest. -/
  muOf : B32 → H.Rest → H.Mu
  /-- An answer at a message-hash input, as 32 bytes and a rest. -/
  split : ∀ tr msg ctx, S.roSpec.Range (H.muIn tr msg ctx) → B32 × H.Rest
  /-- The value read is `muOf` of the two parts. -/
  read_split : ∀ tr msg ctx a,
    H.muRead tr msg ctx a = muOf (split tr msg ctx a).1 (split tr msg ctx a).2
  /-- The two parts of a uniform answer are uniform 32 bytes and a uniform rest. -/
  split_uniform : ∀ tr msg ctx (x : B32 × H.Rest),
    Pr{let a ← ($ᵗ S.roSpec.Range (H.muIn tr msg ctx) :
        ProbComp (S.roSpec.Range (H.muIn tr msg ctx)))}[split tr msg ctx a = x] =
      Pr{let y ← (do
        let v ← ($ᵗ B32 : ProbComp B32)
        let r ← ($ᵗ H.Rest : ProbComp H.Rest)
        return (v, r) : ProbComp (B32 × H.Rest))}[y = x]
  /-- Where a commitment answer made of 32 bytes and a rest is read as a value of the message
  hash, the value is `muOf` of the two. -/
  read_cmtAns : ∀ tr i w v r m,
    H.muVal (H.cmtIn tr i w) (H.cmtAns tr i w v r) = some m → m = muOf v r

/-! ## The scheme in which the two inputs meet has both -/

/-- The supply of fresh pairs of `hashScheme`: a message whose one family of vectors is a
uniform vector. -/
noncomputable def hashFreshPairs : FreshPairs hashScheme where
  draw := (fun u : WideRk => ((fun _ => u : Fin 1 → WideRk), ())) <$>
    ($ᵗ WideRk : ProbComp WideRk)
  gamma := ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹
  guess := fun x => by
    rw [prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ (fun u : WideRk => u = x.1 0)
      fun u _ hu => ?_) (le_of_eq (wideRk_guess (x.1 0)))
    change ((fun _ => u : Fin 1 → WideRk), ()) = x at hu
    rw [← hu]

/-- The reading of `hashScheme`: an answer is two strings of 32 bytes, and the value of the
message hash is the two together. -/
def hashMuSplit : MuSplit hashShape where
  muOf := fun v r => (v, r)
  split := fun _ _ _ a => a
  read_split := fun _ _ _ _ => rfl
  split_uniform := fun tr msg _ x => (hashShape.cmtAns_uniform tr 0 msg x).symm
  read_cmtAns := fun _ i _ v r m hm => by
    change (if i = 0 then some (v, r) else none) = some m at hm
    split at hm
    · cases hm
      rfl
    · cases hm

/-- In `hashScheme` the commitment inputs of party 0 are not apart from the message-hash
inputs. -/
theorem hash_not_apart : ¬CmtMuApart hashShape 0 :=
  fun h => h default (fun _ => 0) default (fun _ => 0) () rfl

/-- In `hashScheme` no challenge input is a message-hash input, so the tie holds with any
function. -/
theorem hash_chalMuTied (f : B64 → hashShape.Mu) : ChalMuTied hashShape f :=
  fun _ _ _ _ _ e => by cases e

/-- **The case the two data are for is not empty**: in `hashScheme`, which meets the premises
of the simulation, party 0 has no `CmtMuApart`, `ChalMuTied` holds for every function, and a
supply of fresh pairs with `gamma = 1 / q^(n·k)` and a reading of the answers exist. -/
theorem hash_reserved_data :
    ¬CmtMuApart hashShape 0 ∧ (∀ f : B64 → hashShape.Mu, ChalMuTied hashShape f) ∧
      (∃ P : FreshPairs hashScheme, P.gamma = ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹) ∧
      Nonempty (MuSplit hashShape) :=
  ⟨hash_not_apart, hash_chalMuTied, ⟨hashFreshPairs, rfl⟩, ⟨hashMuSplit⟩⟩

end Group101Proof
