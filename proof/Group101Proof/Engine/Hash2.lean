import Group101Proof.Engine.Model2

/-!
# The shape of the hash of the second model, and the shape of its response

`Engine/PlanStepA.md`, file 2. `engineHash2 P : HashShape (engineModel2 P)` is the shape of
`Engine/Hash.lean` with the commitment input that carries the byte `0xC1` after `tr`.

Proven again, because the proof looks at the layout of a commitment input:

* `cmtInput2_inj`: an input of the commitment hash determines the hashed values;
* `length_cmtInput2`: it has 39,810 bytes, and `cmtInput2_ne_chalInput`: it is no input of the
  challenge hash, which has 832;
* `cmtOf2`, `cmtVal2` and their laws: which strings are inputs of the commitment hash, decided
  by classical choice named in full, as in the first model.

Used as the first model has them, because the proof does not look at that layout: the
splitting of 64 bytes (`join32_uniform`, `first32_join32`), the message hash (`muInput_inj`,
`muVal`, `muVal_muInput`), the challenge hash (`chalInput_inj`), and for the sizes
`vec6_guess`, `highV_guess`, `muVal_guess`.

**What is new.** `cmtInput2_ne_muInput`: no input of the commitment hash of any party is an
input of the message hash. After the 64 bytes of `tr` the first has the byte `0xC1` and the
second the byte `0x00`. `cmtInput2_ne_framed` says the same of every string that has, after 64
bytes, a byte other than `0xC1`: so also of the pre-hash form of the standard, whose byte is
`0x01`, although that form is not in the model.

`entropyLaw_engine2` and `engineRej2` are the sizes and the shape of the response for the
second model.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

variable (P : EngineParams)

/-! ## The commitment input -/

/-- **An input of the commitment hash of the second model determines the hashed values.** -/
theorem cmtInput2_inj {tr tr' : B64} {i i' : Party} {w w' : Fin 9 → Vec 6}
    (h : cmtInput2 P tr i w = cmtInput2 P tr' i' w') : tr = tr' ∧ i = i' ∧ w = w' := by
  unfold cmtInput2 at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  obtain ⟨-, h2'⟩ := List.cons.inj h2
  obtain ⟨h3, h4⟩ := List.cons.inj h2'
  have h5 := flatten_ofFn_inj 4416 9 _ _ (fun _ => Vector.length_toList)
    (fun _ => Vector.length_toList) h4
  refine ⟨Vector.toList_inj.1 h1, partyByte_inj i i' h3, funext fun s => ?_⟩
  exact P.packW_inj (Vector.toList_inj.1 (congrFun h5 s))

/-- An input of the commitment hash of the second model has 39,810 bytes. -/
theorem length_cmtInput2 (tr : B64) (i : Party) (w : Fin 9 → Vec 6) :
    (cmtInput2 P tr i w).length = 39810 := by
  unfold cmtInput2
  rw [List.length_append, List.length_cons, List.length_cons, Vector.length_toList,
    length_flatten_ofFn 4416 9 _ fun _ => Vector.length_toList]

/-- **An input of the commitment hash is no input of the challenge hash**: 39,810 bytes
against 832. -/
theorem cmtInput2_ne_chalInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (mu : B64)
    (hi : HighVec 6) : cmtInput2 P tr i w ≠ chalInput P mu hi := by
  intro h
  have h' := congrArg List.length h
  rw [length_cmtInput2, length_chalInput] at h'
  omega

/-- **An input of the commitment hash is no string that has, after 64 bytes, a byte other
than `0xC1`.** -/
theorem cmtInput2_ne_framed (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (tr' : B64) (b : UInt8)
    (rest : List UInt8) (hb : b ≠ cmtByte) : cmtInput2 P tr i w ≠ tr'.toList ++ (b :: rest) := by
  intro h
  unfold cmtInput2 at h
  obtain ⟨-, h2⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  exact hb (List.cons.inj h2).1.symm

/-- The byte `0xC1` is not the byte `0x00` of the message hash. -/
theorem zero_ne_cmtByte : (0 : UInt8) ≠ cmtByte := by decide

/-- The byte `0xC1` is not the byte `0x01` of the pre-hash form of the standard. -/
theorem one_ne_cmtByte : (1 : UInt8) ≠ cmtByte := by decide

/-- **No input of the commitment hash of the second model, of any party, is an input of the
message hash.** -/
theorem cmtInput2_ne_muInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (tr' : B64) (msg : Msg)
    (ctx : Ctx) : cmtInput2 P tr i w ≠ muInput tr' msg ctx :=
  cmtInput2_ne_framed P tr i w tr' 0 _ zero_ne_cmtByte

/-! ## Which strings are commitment inputs -/

/-- The hashed values of an input of the commitment hash of the second model, and nothing for
another string. The decision is by classical choice, named in full as in the first model. -/
noncomputable def cmtOf2 (t : List UInt8) : Option (B64 × Party × (Fin 9 → Vec 6)) :=
  @dite _ (∃ x : B64 × Party × (Fin 9 → Vec 6), cmtInput2 P x.1 x.2.1 x.2.2 = t)
    (Classical.propDecidable _) (fun h => some (Classical.choose h)) (fun _ => none)

theorem cmtOf2_cmtInput2 (tr : B64) (i : Party) (w : Fin 9 → Vec 6) :
    cmtOf2 P (cmtInput2 P tr i w) = some (tr, i, w) := by
  have h : ∃ x : B64 × Party × (Fin 9 → Vec 6),
      cmtInput2 P x.1 x.2.1 x.2.2 = cmtInput2 P tr i w := ⟨(tr, i, w), rfl⟩
  unfold cmtOf2
  split
  · rename_i h'
    obtain ⟨h1, h2, h3⟩ := cmtInput2_inj P (Classical.choose_spec h')
    exact congrArg some (Prod.ext h1 (Prod.ext h2 h3))
  · rename_i h'
    exact absurd h h'

theorem cmtInput2_of_cmtOf2 (t : List UInt8) (x : B64 × Party × (Fin 9 → Vec 6))
    (h : cmtOf2 P t = some x) : cmtInput2 P x.1 x.2.1 x.2.2 = t := by
  unfold cmtOf2 at h
  split at h
  · rename_i hex
    rw [← Option.some.inj h]
    exact Classical.choose_spec hex
  · cases h

/-- The 32 bytes of an answer, at an input of the commitment hash of the second model. -/
noncomputable def cmtVal2 (t : List UInt8) (u : B64) : Option B32 :=
  if (cmtOf2 P t).isSome then some (first32 u) else none

theorem cmtVal2_cmtInput2 (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (u : B64) :
    cmtVal2 P (cmtInput2 P tr i w) u = some (first32 u) := by
  unfold cmtVal2
  rw [cmtOf2_cmtInput2]
  rfl

theorem cmtOf2_isSome_of_cmtVal2 (t : List UInt8) (u : B64) (h : (cmtVal2 P t u).isSome) :
    (cmtOf2 P t).isSome := by
  by_contra hc
  have e : cmtVal2 P t u = none := by
    unfold cmtVal2
    exact ite_eq_right hc
  rw [e] at h
  exact Bool.false_ne_true h

/-! ## The shape -/

/-- **The shape of the hash of the second model**, with every law proven. -/
noncomputable def engineHash2 : HashShape (engineModel2 P) where
  Mu := B64
  High := HighVec 6
  Seed := B64
  Rest := B32
  cmtIn := cmtInput2 P
  cmtAns := fun _ _ _ v r => join32 v r
  cmtRead := fun _ _ _ u => first32 u
  cmtOf := cmtOf2 P
  cmtVal := cmtVal2 P
  muIn := muInput
  muRead := fun _ _ _ a => a
  muVal := muVal
  high := highV
  chalIn := chalInput P
  seedAns := fun _ _ s => s
  seedRead := fun _ _ u => u
  ball := ballOf P
  hashCommit_eq := fun _ _ _ => rfl
  challenge_eq := fun _ _ _ _ => rfl
  cmtRead_cmtAns := fun _ _ _ v r => first32_join32 v r
  cmtAns_uniform := fun _ _ _ u => join32_uniform u
  seedRead_seedAns := fun _ _ _ => rfl
  seedAns_seedRead := fun _ _ _ => rfl
  cmtOf_cmtIn := cmtOf2_cmtInput2 P
  cmtIn_of_cmtOf := cmtInput2_of_cmtOf2 P
  cmtVal_cmtIn := fun tr i w u => cmtVal2_cmtInput2 P tr i w u
  cmtVal_isSome := fun t u h => cmtOf2_isSome_of_cmtVal2 P t u h
  muVal_muIn := fun tr msg ctx a => muVal_muInput tr msg ctx a
  muIn_inj := fun _ _ _ _ _ _ h => muInput_inj h
  chalIn_inj := fun _ _ _ _ h => chalInput_inj P h
  cmt_ne_chal := fun tr i w mu hi => cmtInput2_ne_chalInput P tr i w mu hi

/-- **The sizes hold for the second model.** None of the three looks at the commitment
input. -/
theorem entropyLaw_engine2 : EntropyLaw (engineHash2 P) where
  rk_guess := fun x => (vec6_guess x).le
  high_guess := fun hi => highV_guess hi
  mu_guess := fun t m => muVal_guess t m

/-- **The shape of the response of the second model**: that of the first. The response and
the commitment of a mask are untouched. -/
noncomputable def engineRej2 : RejShape (engineModel2 P) where
  zOf := zOf
  acc := accOf
  out := outOf
  mulc := fun (c : R) (t : Vec 6) => c • t
  respond_eq := fun _ _ _ => rfl
  commit_zOf := fun rho c p m => commit_zOf (P.expandA rho) c p m

/-- **The law of the response holds for the second model with its ideal sampler**, by the
counts of the first: the sampler, the test and the shift are the same. -/
theorem rejLaw_engine2 (negl : ℝ≥0∞) :
    RejLaw (engineRej2 P) (engineTerms engineEps negl) shortB engineCoin where
  coin_true := coin_true_engine
  ratio := fun c p _ q => ratio_shift (shift c p) q
  accept := fun c p hs => accept_shift (shift c p) engineEps (acceptBound_engine c p hs)

end Group101Proof.Engine
