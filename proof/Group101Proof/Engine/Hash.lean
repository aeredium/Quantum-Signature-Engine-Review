import Group101Proof.Engine.Cheap

/-!
# The shape of the hash of the model

`Engine/Plan.md`, section 2, file 5. `engineHash P : HashShape (engineModel P)` gives the
three kinds of input of the one oracle with the layouts of the first model, and proves every
law the structure asks. The first model has the commitment input without the byte `0xC1`
after `tr`. It is kept to show why the byte is needed: `cmt_meets_mu` below. The second model
(`Engine/Model2.lean`, `Engine/Hash2.lean`) has the byte, and that is the layout of the
signing code. The laws:

* an input of the commitment hash (`tr`, the party byte, nine packed commitments) determines
  the hashed values (`cmtInput_inj`), by the lengths of its parts and because the packing of
  a vector is one-to-one;
* an input of the message hash (`tr`, a zero byte, the length of the context, the context,
  the message) determines the three (`muInput_inj`): the length byte says where the context
  ends, since a context has at most 255 bytes;
* an input of the challenge hash (`mu`, the packed high part) determines both
  (`chalInput_inj`);
* an input of the commitment hash has 39,809 bytes and an input of the challenge hash 832,
  so the two are apart (`cmtInput_ne_chalInput`);
* an answer is 64 bytes: the commitment hash reads the first 32, and 32 uniform bytes with a
  uniform rest of 32 are 64 uniform bytes (`join32_uniform`).

**Party 0's commitment input and a message input can be the same string.** Nothing here
assumes them apart, and they are not: `cmt_meets_mu` proves that every input of the
commitment hash of party 0 is an input of the message hash, for the empty context and a
message read off the packed commitments. So the answer there is read by both, the first 32
bytes by the commitment hash and all 64 by the message hash, as the structure allows.

Which strings are inputs of the commitment hash or of the message hash is decided by
classical choice (`cmtOf`, `cmtVal`, `muVal`): the structure asks for functions, not for
programs.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Engine

open Statement

/-! ## Bytes -/

theorem join32_first32_last32 (a : B64) : join32 (first32 a) (last32 a) = a := by
  refine Vector.ext fun i hi => ?_
  simp only [join32, first32, last32, Vector.getElem_ofFn, Vector.get_eq_getElem]
  split
  · rfl
  · have e : i - 32 + 32 = i := by omega
    simp only [e]

theorem first32_join32 (v r : B32) : first32 (join32 v r) = v := by
  refine Vector.ext fun i hi => ?_
  simp only [join32, first32, Vector.getElem_ofFn, Vector.get_eq_getElem, hi, ↓reduceDIte]

theorem last32_join32 (v r : B32) : last32 (join32 v r) = r := by
  refine Vector.ext fun i hi => ?_
  have h : ¬ i + 32 < 32 := by omega
  simp only [join32, last32, Vector.getElem_ofFn, Vector.get_eq_getElem, h, ↓reduceDIte,
    Nat.add_sub_cancel]

/-- 64 bytes are their first 32 and their last 32. -/
def splitEquiv : B64 ≃ B32 × B32 where
  toFun a := (first32 a, last32 a)
  invFun x := join32 x.1 x.2
  left_inv := join32_first32_last32
  right_inv x := Prod.ext (first32_join32 x.1 x.2) (last32_join32 x.1 x.2)

/-- **32 uniform bytes with a uniform rest of 32 are 64 uniform bytes.** -/
theorem join32_uniform (u : B64) :
    Pr{let x ← (do
        let v ← ($ᵗ B32 : ProbComp B32)
        let r ← ($ᵗ B32 : ProbComp B32)
        return join32 v r : ProbComp B64)}[x = u] =
      Pr{let x ← ($ᵗ B64 : ProbComp B64)}[x = u] := by
  have h1 : (do
      let v ← ($ᵗ B32 : ProbComp B32)
      let r ← ($ᵗ B32 : ProbComp B32)
      return join32 v r : ProbComp B64) =
      (fun x : B32 × B32 => join32 x.1 x.2) <$> ($ᵗ (B32 × B32) : ProbComp (B32 × B32)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
  rw [h1, prEvent_map]
  have h2 : ∀ x : B32 × B32, (join32 x.1 x.2 = u) ↔ (x = splitEquiv u) := fun x =>
    ⟨fun h => by rw [← h]; exact (splitEquiv.apply_symm_apply x).symm,
      fun h => by rw [h]; exact splitEquiv.symm_apply_apply u⟩
  simp only [h2]
  rw [SampleableType.prEvent_uniformSample_eq_singleton,
    SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_congr splitEquiv]

/-! ## Lists -/

/-- Lists of one length, joined, determine the lists. -/
theorem flatten_ofFn_inj {α : Type} (L : ℕ) : ∀ (n : ℕ) (f g : Fin n → List α),
    (∀ i, (f i).length = L) → (∀ i, (g i).length = L) →
    (List.ofFn f).flatten = (List.ofFn g).flatten → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, hr⟩ := List.append_inj h ((hf 0).trans (hg 0).symm)
    have ih := flatten_ofFn_inj L n (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf _) (fun i => hg _) hr
    funext i
    exact Fin.cases h0 (fun j => congrFun ih j) i

/-- The length of lists of one length, joined. -/
theorem length_flatten_ofFn {α : Type} (L : ℕ) : ∀ (n : ℕ) (f : Fin n → List α),
    (∀ i, (f i).length = L) → (List.ofFn f).flatten.length = n * L
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
      length_flatten_ofFn L n (fun i => f i.succ) fun i => hf _]
    ring

/-- A length of at most 255 is read back from its byte. -/
theorem byte_inj {a b : ℕ} (ha : a ≤ 255) (hb : b ≤ 255) (h : UInt8.ofNat a = UInt8.ofNat b) :
    a = b := by
  have h' := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at h'
  omega

/-- The party byte determines the party. -/
theorem partyByte_inj : ∀ i i' : Party, partyByte i = partyByte i' → i = i' := by decide

/-! ## The three inputs -/

variable (P : EngineParams)

/-- **An input of the commitment hash determines the hashed values.** -/
theorem cmtInput_inj {tr tr' : B64} {i i' : Party} {w w' : Fin 9 → Vec 6}
    (h : cmtInput P tr i w = cmtInput P tr' i' w') : tr = tr' ∧ i = i' ∧ w = w' := by
  unfold cmtInput at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  have h5 := flatten_ofFn_inj 4416 9 _ _ (fun _ => Vector.length_toList)
    (fun _ => Vector.length_toList) h4
  refine ⟨Vector.toList_inj.1 h1, partyByte_inj i i' h3, funext fun s => ?_⟩
  exact P.packW_inj (Vector.toList_inj.1 (congrFun h5 s))

/-- **An input of the message hash determines `tr`, the message and the context.** -/
theorem muInput_inj {tr tr' : B64} {msg msg' : Msg} {ctx ctx' : Ctx}
    (h : muInput tr msg ctx = muInput tr' msg' ctx') : tr = tr' ∧ msg = msg' ∧ ctx = ctx' := by
  unfold muInput at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  obtain ⟨-, h3⟩ := List.cons.inj h2
  obtain ⟨h4, h5⟩ := List.cons.inj h3
  obtain ⟨h6, h7⟩ := List.append_inj h5 (byte_inj ctx.2 ctx'.2 h4)
  exact ⟨Vector.toList_inj.1 h1, h7, Subtype.ext h6⟩

/-- **An input of the challenge hash determines `mu` and the high part.** -/
theorem chalInput_inj {mu mu' : B64} {hi hi' : HighVec 6}
    (h : chalInput P mu hi = chalInput P mu' hi') : mu = mu' ∧ hi = hi' := by
  unfold chalInput at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Vector.length_toList, Vector.length_toList])
  exact ⟨Vector.toList_inj.1 h1, P.packW1_inj (Vector.toList_inj.1 h2)⟩

/-- An input of the commitment hash has 39,809 bytes. -/
theorem length_cmtInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) :
    (cmtInput P tr i w).length = 39809 := by
  unfold cmtInput
  rw [List.length_append, List.length_cons, Vector.length_toList,
    length_flatten_ofFn 4416 9 _ fun _ => Vector.length_toList]

/-- An input of the challenge hash has 832 bytes. -/
theorem length_chalInput (mu : B64) (hi : HighVec 6) : (chalInput P mu hi).length = 832 := by
  unfold chalInput
  rw [List.length_append, Vector.length_toList, Vector.length_toList]

/-- **An input of the commitment hash is no input of the challenge hash.** -/
theorem cmtInput_ne_chalInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (mu : B64)
    (hi : HighVec 6) : cmtInput P tr i w ≠ chalInput P mu hi := by
  intro h
  have h' := congrArg List.length h
  rw [length_cmtInput, length_chalInput] at h'
  omega

/-- The empty context. -/
def emptyCtx : Ctx := ⟨[], Nat.zero_le _⟩

/-- **Every input of the commitment hash of party 0 is an input of the message hash.** After
`tr` and the zero byte, the first byte of the packed commitments is read as the length of a
context, that many bytes as the context, and the rest as the message. The two kinds of input
are not apart, and nothing in this folder assumes that they are. -/
theorem cmt_meets_mu (tr : B64) (w : Fin 9 → Vec 6) :
    ∃ (msg : Msg) (ctx : Ctx), cmtInput P tr 0 w = muInput tr msg ctx := by
  have hlen := length_flatten_ofFn 4416 9 (fun s => (P.packW (w s)).toList)
    (fun _ => Vector.length_toList)
  unfold cmtInput muInput
  generalize (List.ofFn fun s => (P.packW (w s)).toList).flatten = F at hlen
  match F, hlen with
  | [], h => simp at h
  | b0 :: F', h =>
    have hb : b0.toNat < 256 := UInt8.toNat_lt b0
    have hF : F'.length = 39743 := by
      rw [List.length_cons] at h
      omega
    have ht : (F'.take b0.toNat).length = b0.toNat := by
      rw [List.length_take, hF]
      omega
    refine ⟨F'.drop b0.toNat, ⟨F'.take b0.toNat, by rw [ht]; omega⟩, ?_⟩
    have h0 : partyByte 0 = 0 := rfl
    simp only [h0, ht, UInt8.ofNat_toNat, List.take_append_drop]

/-! ## The shape -/

/-- The hashed values of an input of the commitment hash, and nothing for another string.
Whether a string is such an input is decided by classical choice, named here in full: the
search for an instance would otherwise decide it by listing all 64-byte strings. -/
noncomputable def cmtOf (t : List UInt8) : Option (B64 × Party × (Fin 9 → Vec 6)) :=
  @dite _ (∃ x : B64 × Party × (Fin 9 → Vec 6), cmtInput P x.1 x.2.1 x.2.2 = t)
    (Classical.propDecidable _) (fun h => some (Classical.choose h)) (fun _ => none)

theorem cmtOf_cmtInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) :
    cmtOf P (cmtInput P tr i w) = some (tr, i, w) := by
  have h : ∃ x : B64 × Party × (Fin 9 → Vec 6),
      cmtInput P x.1 x.2.1 x.2.2 = cmtInput P tr i w := ⟨(tr, i, w), rfl⟩
  unfold cmtOf
  split
  · rename_i h'
    obtain ⟨h1, h2, h3⟩ := cmtInput_inj P (Classical.choose_spec h')
    exact congrArg some (Prod.ext h1 (Prod.ext h2 h3))
  · rename_i h'
    exact absurd h h'

theorem cmtInput_of_cmtOf (t : List UInt8) (x : B64 × Party × (Fin 9 → Vec 6))
    (h : cmtOf P t = some x) : cmtInput P x.1 x.2.1 x.2.2 = t := by
  unfold cmtOf at h
  split at h
  · rename_i hex
    rw [← Option.some.inj h]
    exact Classical.choose_spec hex
  · cases h

theorem cmtOf_isSome_iff (t : List UInt8) :
    (cmtOf P t).isSome ↔ ∃ x : B64 × Party × (Fin 9 → Vec 6), cmtInput P x.1 x.2.1 x.2.2 = t := by
  unfold cmtOf
  split
  · rename_i hex
    exact ⟨fun _ => hex, fun _ => rfl⟩
  · rename_i hex
    exact ⟨fun h => (by cases h), fun h => absurd h hex⟩

/-- The 32 bytes of an answer, at an input of the commitment hash. -/
noncomputable def cmtVal (t : List UInt8) (u : B64) : Option B32 :=
  if (cmtOf P t).isSome then some (first32 u) else none

/-- The value `mu` of an answer, at an input of the message hash. The decision is by
classical choice, named in full as in `cmtOf`. -/
noncomputable def muVal (t : List UInt8) (u : B64) : Option B64 :=
  @ite _ (∃ (tr : B64) (msg : Msg) (ctx : Ctx), muInput tr msg ctx = t)
    (Classical.propDecidable _) (some u) none

theorem cmtVal_cmtInput (tr : B64) (i : Party) (w : Fin 9 → Vec 6) (u : B64) :
    cmtVal P (cmtInput P tr i w) u = some (first32 u) := by
  unfold cmtVal
  rw [cmtOf_cmtInput]
  rfl

theorem cmtOf_isSome_of_cmtVal (t : List UInt8) (u : B64) (h : (cmtVal P t u).isSome) :
    (cmtOf P t).isSome := by
  by_contra hc
  have e : cmtVal P t u = none := by
    unfold cmtVal
    exact ite_eq_right hc
  rw [e] at h
  exact Bool.false_ne_true h

theorem muVal_muInput (tr : B64) (msg : Msg) (ctx : Ctx) (a : B64) :
    muVal (muInput tr msg ctx) a = some a := by
  unfold muVal
  split
  · rfl
  · rename_i h
    exact absurd ⟨tr, msg, ctx, rfl⟩ h

/-- Only an answer itself is read as a value of the message hash. -/
theorem eq_of_muVal (t : List UInt8) (u m : B64) (h : muVal t u = some m) : u = m := by
  unfold muVal at h
  split at h
  · exact Option.some.inj h
  · cases h

/-- **The shape of the hash of the model**, with every law proven. -/
noncomputable def engineHash : HashShape (engineModel P) where
  Mu := B64
  High := HighVec 6
  Seed := B64
  Rest := B32
  cmtIn := cmtInput P
  cmtAns := fun _ _ _ v r => join32 v r
  cmtRead := fun _ _ _ u => first32 u
  cmtOf := cmtOf P
  cmtVal := cmtVal P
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
  cmtOf_cmtIn := cmtOf_cmtInput P
  cmtIn_of_cmtOf := cmtInput_of_cmtOf P
  cmtVal_cmtIn := fun tr i w u => cmtVal_cmtInput P tr i w u
  cmtVal_isSome := fun t u h => cmtOf_isSome_of_cmtVal P t u h
  muVal_muIn := fun tr msg ctx a => muVal_muInput tr msg ctx a
  muIn_inj := fun _ _ _ _ _ _ h => muInput_inj h
  chalIn_inj := fun _ _ _ _ h => chalInput_inj P h
  cmt_ne_chal := fun tr i w mu hi => cmtInput_ne_chalInput P tr i w mu hi

/-- The model's commitment input of party 0 and message input do meet, in the terms of the
shape. -/
theorem engineHash_inputs_meet (tr : B64) (w : Fin 9 → Vec 6) :
    ∃ msg ctx, (engineHash P).cmtIn tr 0 w = (engineHash P).muIn tr msg ctx :=
  cmt_meets_mu P tr w

end Group101Proof.Engine
