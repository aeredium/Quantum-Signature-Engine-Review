import Group101Proof.Sim.ShapeWitness

/-!
# A scheme that meets every premise of the target and has no faithful forger

This file gives the scheme `ctrScheme`, its shape of
the hash `ctrShape` and its shape of the response `ctrRej`, and shows that every premise that
`target` carries beside `SimTransfers` holds for them (`ctr_target_premises`). The files
`CounterForger.lean`, `CounterSim.lean` and `CounterMain.lean` then show that `SimTransfers`
fails for the simulator of `Sim/Simulator.lean` and every family of forgers.

The scheme, in plain words:

* a message is one bit; a vector is the 1,536 coefficients modulo `q` of ML-DSA-65, so that the
  sizes of `EntropyLaw` hold; a mask is one bit, accepted when set; a challenge is one bit;
* the oracle has three kinds of input, kept apart by their constructor: the input of the
  commitment hash, with an answer of twice 32 bytes; the input of the message hash, with an
  answer of 64 bytes; the input of the challenge hash, with an answer of one bit;
* every commitment and every partial public key is the zero vector;
* a challenge times a vector is the zero vector when the vector is zero or the challenge is
  set, and the vector of ones otherwise;
* the verifier does not read the message, the context or the signature. It asks the message
  hash of the message `false`, then the challenge hash at that value and the zero vector, and
  accepts when the bit there is set.

The verifier is what makes the scheme a counter-example: it is not bound to the message it is
given. Nothing among the premises of the target says that a verifier is.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- The inputs of the hash of `ctrScheme`: of the commitment hash, of the message hash and of
the challenge hash. The three are apart. -/
inductive CtrIn
  | cmt (tr : B64) (i : Party) (w : Fin 1 → WideRk)
  | mu (tr : B64) (m : Bool)
  | chal (mu : B64) (hi : WideRk)
deriving DecidableEq

/-- The answers: twice 32 bytes, of which the commitment hash reads the first; 64 bytes of
message hash; one bit of seed. It is marked reducible so that the type of an answer at a given
input is seen. -/
@[reducible] def CtrIn.Out : CtrIn → Type
  | .cmt .. => B32 × B32
  | .mu .. => B64
  | .chal .. => Bool

instance (t : CtrIn) : SampleableType (CtrIn.Out t) :=
  match t with
  | .cmt .. => inferInstanceAs (SampleableType (B32 × B32))
  | .mu .. => inferInstanceAs (SampleableType B64)
  | .chal .. => inferInstanceAs (SampleableType Bool)

/-- The oracle of `ctrScheme`. -/
abbrev ctrSpec : OracleSpec CtrIn := CtrIn.Out

/-- The vector of ones. -/
def onesRk : WideRk := fun _ => 1

/-- **The verifier of `ctrScheme`.** It asks the message hash of the message `false`, then the
challenge hash at the value read and the zero vector, and gives the bit read there. -/
def ctrVerify : OracleComp (unifSpec + ctrSpec) Bool :=
  (liftM (ctrSpec.query (CtrIn.mu default false)) : OracleComp (unifSpec + ctrSpec) B64) >>=
    fun a =>
  (liftM (ctrSpec.query (CtrIn.chal a 0)) : OracleComp (unifSpec + ctrSpec) Bool) >>= fun b =>
  pure b

/-- The scheme of the counter-example. It is marked reducible so that its types are seen to be
the types written here. -/
@[reducible] def ctrScheme : Scheme where
  Msg := Bool
  Ctx := Unit
  Group := Unit
  PK := Unit
  LSK := Unit
  Sig := Unit
  Rk := WideRk
  Piece := Unit
  Mask := Bool
  Chal := Bool
  Resp := Unit
  ιRO := CtrIn
  roSpec := CtrIn.Out
  slots := 1
  maxAttempts := 1
  mldsa := ⟨pure ((), ()), fun _ _ _ => pure (), fun _ _ _ => ctrVerify⟩
  ctxDKG := ()
  ctxTrial := ()
  msgOfHash := fun _ => false
  expandPiece := fun _ => ()
  dealerPiece := pure ()
  partialKey := fun _ _ => 0
  publicKey := fun _ _ => ()
  trOf := fun _ => default
  sampleMask := ($ᵗ Bool : ProbComp Bool)
  sampleTarget := pure true
  commit := fun _ _ => 0
  hashCommit := fun tr i w =>
    (liftM (ctrSpec.query (CtrIn.cmt tr i w)) : OracleComp (unifSpec + ctrSpec) (B32 × B32)) >>=
      fun a => pure a.1
  challenge := fun tr msg _ w =>
    (liftM (ctrSpec.query (CtrIn.mu tr msg)) : OracleComp (unifSpec + ctrSpec) B64) >>= fun a =>
    (liftM (ctrSpec.query (CtrIn.chal a w)) : OracleComp (unifSpec + ctrSpec) Bool) >>= fun b =>
    pure b
  respond := fun _ _ m => pure (if m then some () else none)
  combine := fun _ _ _ _ _ => pure none

/-- The shape of the hash of `ctrScheme`. The high part of a vector is the vector, a seed is a
bit and is the challenge. No input serves two roles. -/
def ctrShape : HashShape ctrScheme where
  Mu := B64
  High := WideRk
  Seed := Bool
  Rest := B32
  cmtIn := fun tr i w => CtrIn.cmt tr i w
  cmtAns := fun _ _ _ v r => (v, r)
  cmtRead := fun _ _ _ u => u.1
  cmtOf := fun t => match t with
    | .cmt tr i w => some (tr, i, w)
    | _ => none
  cmtVal := fun t => match t with
    | .cmt .. => fun u => some u.1
    | _ => fun _ => none
  muIn := fun tr msg _ => CtrIn.mu tr msg
  muRead := fun _ _ _ a => a
  muVal := fun t => match t with
    | .mu .. => fun a => some a
    | _ => fun _ => none
  high := fun w => w
  chalIn := fun mu hi => CtrIn.chal mu hi
  seedAns := fun _ _ s => s
  seedRead := fun _ _ u => u
  ball := fun s => s
  hashCommit_eq := fun _ _ _ => bind_pure_comp _ _
  challenge_eq := fun _ _ _ _ => rfl
  cmtRead_cmtAns := fun _ _ _ _ _ => rfl
  cmtAns_uniform := fun _ _ _ u => by
    change Pr{let x ← (do
        let v ← ($ᵗ B32 : ProbComp B32)
        let r ← ($ᵗ B32 : ProbComp B32)
        return (v, r) : ProbComp (B32 × B32))}[x = u] =
      Pr{let x ← ($ᵗ (B32 × B32) : ProbComp (B32 × B32))}[x = u]
    rw [SampleableType.uniformSample_prod_eq_bind]
  seedRead_seedAns := fun _ _ _ => rfl
  seedAns_seedRead := fun _ _ _ => rfl
  cmtOf_cmtIn := fun _ _ _ => rfl
  cmtIn_of_cmtOf := fun t x h => by
    cases t with
    | cmt tr i w =>
      cases h
      rfl
    | mu tr m => cases h
    | chal mu hi => cases h
  cmtVal_cmtIn := fun _ _ _ _ => rfl
  cmtVal_isSome := fun t u h => by
    cases t with
    | cmt tr i w => rfl
    | mu tr m => cases h
    | chal mu hi => cases h
  muVal_muIn := fun _ _ _ _ => rfl
  muIn_inj := fun _ _ _ _ _ _ h => by
    cases h
    exact ⟨rfl, rfl, rfl⟩
  chalIn_inj := fun _ _ _ _ h => by
    cases h
    exact ⟨rfl, rfl⟩
  cmt_ne_chal := fun _ _ _ _ _ h => by cases h

/-- **In `ctrScheme` no input of the hash serves two roles**: an input of the commitment hash
is no input of the message hash, and an input of the message hash is no input of the challenge
hash. So the counter-example owes nothing to an overlap of the roles. -/
theorem ctrShape_inputs_apart :
    (∀ tr i w tr' msg ctx, ctrShape.cmtIn tr i w ≠ ctrShape.muIn tr' msg ctx) ∧
      (∀ tr msg ctx mu hi, ctrShape.muIn tr msg ctx ≠ ctrShape.chalIn mu hi) :=
  ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

/-- A challenge times a vector, in `ctrScheme`: zero when the vector is zero or the challenge
is set, and the vector of ones otherwise. It is marked irreducible so that no check of two
terms unfolds it and starts to decide whether a vector is zero; its two values are given by
`ctrMulc_zero` here and by `ctrMulc_true` and `ctrMulc_false` of `CounterSim.lean`. -/
@[irreducible] def ctrMulc (c : Bool) (x : WideRk) : WideRk :=
  if x = 0 ∨ c = true then 0 else onesRk

/-- A challenge times the zero vector is the zero vector. -/
theorem ctrMulc_zero (c : Bool) : ctrMulc c 0 = 0 := by
  unfold ctrMulc
  exact ite_eq_left (Or.inl rfl)

/-- The shape of the response of `ctrScheme`: the full response is the mask. It is marked
reducible, as the scheme is. -/
@[reducible] def ctrRej : RejShape ctrScheme where
  zOf := fun _ _ m => m
  acc := fun m => m
  out := fun _ => ()
  mulc := ctrMulc
  respond_eq := fun _ _ _ => rfl
  commit_zOf := fun _ c _ _ => by
    have h : ctrMulc c 0 = 0 := ctrMulc_zero c
    exact ((congrArg (fun x : WideRk => 0 + x) h).trans (add_zero (0 : WideRk))).symm

/-- The law of the response holds for `ctrScheme`, with a fair coin. -/
theorem rejLaw_ctrScheme :
    RejLaw ctrRej coinTerms (fun _ _ => True) ($ᵗ Bool : ProbComp Bool) where
  coin_true := fairCoin_true
  ratio := fun _ _ _ q => coin_ratio q
  accept := fun _ _ _ => coin_accept

/-- The simulator of `Sim/Simulator.lean`, for `ctrScheme`. -/
def ctrSim : SignSimulator ctrScheme :=
  paperSim ctrShape ctrRej ($ᵗ Bool : ProbComp Bool)

/-- **The sizes hold for `ctrScheme`.** -/
theorem entropyLaw_ctrScheme : EntropyLaw ctrShape where
  rk_guess := fun x => (wideRk_guess x).le
  high_guess := fun hi => by
    refine (wideRk_guess hi).le.trans ?_
    rw [ENNReal.inv_pow]
    refine pow_le_pow_left₀ zero_le ?_ _
    rw [div_eq_mul_inv]
    refine le_mul_of_one_le_left' ?_
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * gamma2))
  mu_guess := fun t m => by
    cases t with
    | cmt tr i w =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by cases hu)
        zero_le
    | mu tr b =>
      exact le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => Option.some.inj hu)
        (b64_guess m).le
    | chal mu hi =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by cases hu)
        zero_le

/-- The law of the short challenges holds for `ctrScheme`, for every number of slot
sessions. -/
theorem shortLaw_ctrScheme (Q : ℕ) : ShortLaw ctrShape coinTerms (fun _ _ => True) Q := by
  unfold ShortLaw
  rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h trivial, mul_zero]
  exact zero_le

/-- The numbers of hash queries of the algorithms of `ctrScheme`: one for the commitment hash,
two for the challenge, two for a verification and so for the gate, none elsewhere. -/
def ctrCost : HashCost := ⟨0, 0, 2, 1, 2, 0, 2⟩

/-- The verifier of `ctrScheme` asks the oracle twice. -/
theorem ctrVerify_bound (pk : ctrScheme.PK) (m : ctrScheme.Msg × ctrScheme.Ctx)
    (sig : ctrScheme.Sig) :
    (ctrScheme.mldsa.verify pk m sig).IsQueryBoundP
      (fun t => isChooseSchemeHash ctrScheme t = true) 2 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.mu default false))) :
      OracleComp (unifSpec + ctrScheme.roSpec) _) >>= fun a =>
      (liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.chal a 0))) :
        OracleComp (unifSpec + ctrScheme.roSpec) _) >>= fun b => pure b)
    (fun t => isChooseSchemeHash ctrScheme t = true) 2
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by norm_num), fun a => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by split <;> omega), fun _ => trivial⟩

/-- **The hash queries of the algorithms of `ctrScheme` are bounded** by `ctrCost`. -/
theorem hashCostBound_ctrScheme : HashCostBound ctrScheme ctrCost where
  keygen := trivial
  sign := fun _ _ _ => trivial
  verify := ctrVerify_bound
  hashCommit := fun tr i w => by
    change IsQueryBoundP
      ((liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.cmt tr i w))) :
        OracleComp (unifSpec + ctrScheme.roSpec) _) >>= fun a => pure a.1) _ 1
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr Nat.one_pos, fun _ => trivial⟩
  challenge := fun tr msg ctx w => by
    change IsQueryBoundP
      ((liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.mu tr msg))) :
        OracleComp (unifSpec + ctrScheme.roSpec) _) >>= fun a =>
        (liftM ((unifSpec + ctrScheme.roSpec).query (Sum.inr (CtrIn.chal a w))) :
          OracleComp (unifSpec + ctrScheme.roSpec) _) >>= fun b => pure b) _ 2
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (by norm_num), fun a => ?_⟩
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr (by split <;> omega), fun _ => trivial⟩
  combine := fun _ _ _ _ _ => trivial
  gate := fun pk msg ctx sig => ctrVerify_bound pk (msg, ctx) sig

/-- The law of the seed of a piece holds for `ctrScheme`: it has one piece. -/
theorem seedPieceLaw_ctrScheme : SeedPieceLaw ctrScheme := by
  intro p
  have hp : ∀ x : ctrScheme.Piece, x = p := fun x => (rfl : (x : Unit) = p)
  rw [prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x,
    prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x]

/-- The law of key generation holds for `ctrScheme`: it has one public key, and its key
generation asks nothing. -/
theorem keygenLaw_ctrScheme : KeygenLaw ctrScheme := by
  intro f
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  change Pr{let b ← (simulateQ ctrScheme.roSpec.romImpl (f ())).run' ∅}[b = true] =
    Pr{let b ← (simulateQ ctrScheme.roSpec.romImpl
      ((liftM ($ᵗ B32 : ProbComp B32) : SchemeComp ctrScheme B32) >>= fun _ => f ())).run' ∅}[
        b = true]
  rw [run'_lift_bind (S := ctrScheme), map_bind]
  exact (OracleComp.prEvent_bind_const _ _).symm

/-- **Every premise that the target carries beside `SimTransfers` holds for `ctrScheme`**, with
its two shapes, the terms of a fair coin, and finite budgets for all values of the other
numbers: the law of the seed of a piece, the bounds on the hash queries, the two budgets, the
law of the response, the law of the short challenges, the sizes, the range of the terms, one
slot, and the law of key generation. -/
theorem ctr_target_premises :
    SeedPieceLaw ctrScheme ∧ HashCostBound ctrScheme ctrCost ∧
      (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
        IdealBudget ctrScheme ctrCost nC qS qRO qROm ∧
          SimBudget ctrScheme ctrCost qS qROm qROi) ∧
      RejLaw ctrRej coinTerms (fun _ _ => True) ($ᵗ Bool : ProbComp Bool) ∧
      (∀ qS : ℕ, ShortLaw ctrShape coinTerms (fun _ _ => True) (slotSessions ctrScheme qS)) ∧
      EntropyLaw ctrShape ∧ TermsSane coinTerms ∧ 0 < ctrScheme.slots ∧ KeygenLaw ctrScheme :=
  ⟨seedPieceLaw_ctrScheme, hashCostBound_ctrScheme,
    fun nC qS qRO => ⟨_, _, idealBudget_double ctrScheme ctrCost nC qS qRO,
      simBudget_exact ctrScheme ctrCost qS _⟩,
    rejLaw_ctrScheme, fun _ => shortLaw_ctrScheme _, entropyLaw_ctrScheme,
    termsSane_coinTerms, Nat.one_pos, keygenLaw_ctrScheme⟩

end Group101Proof
