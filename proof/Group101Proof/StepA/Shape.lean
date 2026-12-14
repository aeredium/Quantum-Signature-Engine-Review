import Group101Proof.StepA.Repair
import Group101Proof.StepA.CounterMain

/-!
# The shape of the verifier, and two separations of the inputs of the hash

`StepA/PlanRound1.md`, file 1. Step A takes a premise on the verifier, which the
counter-scheme of `StepA/Counter.lean` does not meet. This file states it, with two separations
that the bound of the bad event uses. Nothing here is part of `Statement/`.

* `VerifyShape H`: the verifier asks the message hash of the pair it is given, under the value
  `tr` of the public key, and then runs a program `core` that can ask only the challenge hash
  at the value read. The program `core` is written over an oracle whose inputs are high parts
  and whose answers are seeds, so that it cannot ask anything else;
* `CmtMuApart H h`: no input of the commitment hash of party `h` is an input of the message
  hash;
* `ChalMuTied H f`: an input of the challenge hash that is an input of the message hash under
  `tr` has the value `f tr` of the message hash.

For the verifier of FIPS 204 (Algorithm 8 of the standard): it computes `tr` from the public key,
the message hash from `tr` and the framed message, a high part from the signature and the key, and
asks the challenge hash once, at the message hash and that high part. So `VerifyShape` holds for it,
with one query in `core`. In the first model of the scheme `CmtMuApart` holds for parties 1 and 2
and fails for party 0 (`HashShape`'s own text); in the second model, whose commitment input carries
the byte `0xC1`, it holds for every party (`cmtMuApart_engine2`). For the second model `ChalMuTied`
holds with `f` the identity of 64 bytes (`chalMuTied_engine2`):
an input of the challenge hash begins with the 64 bytes of the message hash and an input of the
message hash with the 64 bytes of `tr`.

Proven here: the counter-scheme `ctrScheme` has no `VerifyShape` (`ctr_no_verifyShape`); and
the scheme `vsScheme`, which is `ctrScheme` with a verifier that asks the message hash of the
message it is given, meets every premise of `target` beside `SimTransfers` together with the
three new ones (`vs_premises`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- The challenge hash at one value of the message hash, as an oracle of its own: an input is a
high part, an answer is a seed. -/
abbrev chalSpec (H : HashShape S) : OracleSpec.{0, 0} H.High := fun _ => H.Seed

/-- A query of that oracle, answered by the hash of the scheme at the challenge input of the
value `mu`. -/
def chalAsk (H : HashShape S) (mu : H.Mu) : QueryImpl (chalSpec H) (SchemeComp S) :=
  ⟨fun hi => H.seedRead mu hi <$> (liftM (S.roSpec.query (H.chalIn mu hi)) : SchemeComp S _)⟩

/-- **The shape of the verifier.** The verifier asks the message hash of the pair it is given
under the value `tr` of the public key, and then runs `core` on the public key, the value read
and the signature; `core` asks only the challenge hash at that value. -/
structure VerifyShape (H : HashShape S) where
  /-- What the verifier does once the message hash is read. -/
  core : S.PK → H.Mu → S.Sig → OracleComp (chalSpec H) Bool
  /-- The verifier is the query of the message hash followed by `core`. -/
  verify_eq : ∀ pk msg ctx sig, S.mldsa.verify pk (msg, ctx) sig =
    (liftM (S.roSpec.query (H.muIn (S.trOf pk) msg ctx)) : SchemeComp S _) >>= fun a =>
      simulateQ (chalAsk H (H.muRead (S.trOf pk) msg ctx a))
        (core pk (H.muRead (S.trOf pk) msg ctx a) sig)

/-- **The commitment inputs of party `h` are no inputs of the message hash.** -/
def CmtMuApart (H : HashShape S) (h : Party) : Prop :=
  ∀ tr w tr' msg ctx, H.cmtIn tr h w ≠ H.muIn tr' msg ctx

/-- **A challenge input that is a message-hash input under `tr` is at the value `f tr`.** -/
def ChalMuTied (H : HashShape S) (f : B64 → H.Mu) : Prop :=
  ∀ mu hi tr msg ctx, H.chalIn mu hi = H.muIn tr msg ctx → mu = f tr

/-! ## The counter-scheme has no shape of the verifier -/

/-- The verifier of `ctrScheme` never asks the message hash of the message `true`. -/
theorem ctrVerify_no_true :
    ctrVerify.IsQueryBoundP
      (fun t : (unifSpec + ctrSpec).Domain => t = Sum.inr (CtrIn.mu default true)) 0 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + ctrSpec).query (Sum.inr (CtrIn.mu default false))) :
      OracleComp (unifSpec + ctrSpec) _) >>= fun a =>
      (liftM ((unifSpec + ctrSpec).query (Sum.inr (CtrIn.chal a 0))) :
        OracleComp (unifSpec + ctrSpec) _) >>= fun b => pure b) _ 0
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (fun h => by cases h), fun a => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (fun h => by cases h), fun _ => trivial⟩

/-- **The verifier of `ctrScheme` has no `VerifyShape`**: given the message `true` it does not
ask the message hash of that message. -/
theorem ctr_no_verifyShape : IsEmpty (VerifyShape ctrShape) := ⟨fun V => by
  have h := V.verify_eq () true () ()
  have hb := ctrVerify_no_true
  change ctrVerify = _ at h
  rw [h] at hb
  have key : ∀ f : B64 → OracleComp (unifSpec + ctrSpec) Bool,
      ¬ IsQueryBoundP
        ((liftM ((unifSpec + ctrSpec).query (Sum.inr (CtrIn.mu default true))) :
          OracleComp (unifSpec + ctrSpec) B64) >>= f)
        (fun t : (unifSpec + ctrSpec).Domain => t = Sum.inr (CtrIn.mu default true)) 0 :=
    fun f hf => by
      rw [isQueryBoundP_query_bind_iff] at hf
      exact hf.1.elim (fun h' => h' rfl) (Nat.lt_irrefl 0)
  exact key _ hb⟩

/-! ## A witness: the counter-scheme with a verifier bound to the message -/

/-- The verifier of the witness: the message hash of the message it is given, then the
challenge hash at the value read and the zero vector; it gives the bit read there. -/
def vsVerify (m : Bool) : OracleComp (unifSpec + ctrSpec) Bool :=
  (liftM (ctrSpec.query (CtrIn.mu default m)) : OracleComp (unifSpec + ctrSpec) B64) >>= fun a =>
  (liftM (ctrSpec.query (CtrIn.chal a 0)) : OracleComp (unifSpec + ctrSpec) Bool) >>= fun b =>
  pure b

/-- The witness scheme: `ctrScheme` with the verifier `vsVerify`. -/
@[reducible] def vsScheme : Scheme :=
  { ctrScheme with
    mldsa := ⟨pure ((), ()), fun _ _ _ => pure (), fun _ m _ => vsVerify m.1⟩ }

/-- The shape of the hash of the witness: that of `ctrScheme`. -/
@[reducible] def vsShape : HashShape vsScheme := { ctrShape with }

/-- The shape of the response of the witness: that of `ctrScheme`. -/
@[reducible] def vsRej : RejShape vsScheme := { ctrRej with }

/-- **The verifier of the witness has the shape**: `core` is one query, at the zero vector. -/
def vsVerifyShape : VerifyShape vsShape where
  core := fun _ _ _ =>
    (liftM ((chalSpec vsShape).query (0 : WideRk)) : OracleComp (chalSpec vsShape) Bool)
  verify_eq := fun _ msg _ _ => by
    change vsVerify msg = _
    unfold vsVerify
    refine bind_congr fun a => ?_
    exact (bind_pure_comp _ _)

/-- In the witness no commitment input is a message-hash input. -/
theorem vs_cmtMuApart (h : Party) : CmtMuApart vsShape h :=
  fun _ _ _ _ _ e => by cases e

/-- In the witness no challenge input is a message-hash input, so the tie holds with any
function. -/
theorem vs_chalMuTied : ChalMuTied vsShape (fun tr => tr) :=
  fun _ _ _ _ _ e => by cases e

/-- The verifier of the witness asks the oracle twice. -/
theorem vsVerify_bound (m : Bool) :
    (vsVerify m).IsQueryBoundP (fun t => isChooseSchemeHash vsScheme t = true) 2 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + ctrSpec).query (Sum.inr (CtrIn.mu default m))) :
      OracleComp (unifSpec + ctrSpec) _) >>= fun a =>
      (liftM ((unifSpec + ctrSpec).query (Sum.inr (CtrIn.chal a 0))) :
        OracleComp (unifSpec + ctrSpec) _) >>= fun b => pure b)
    (fun t => isChooseSchemeHash vsScheme t = true) 2
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by norm_num), fun a => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by split <;> omega), fun _ => trivial⟩

/-- The hash queries of the algorithms of the witness are bounded by `ctrCost`. -/
theorem hashCostBound_vsScheme : HashCostBound vsScheme ctrCost where
  keygen := trivial
  sign := fun _ _ _ => trivial
  verify := fun _ m _ => vsVerify_bound m.1
  hashCommit := hashCostBound_ctrScheme.hashCommit
  challenge := hashCostBound_ctrScheme.challenge
  combine := fun _ _ _ _ _ => trivial
  gate := fun _ msg _ _ => vsVerify_bound msg

/-- **The witness meets every premise that the target carries beside `SimTransfers`, and the
three premises of this file**: the shape of the verifier, the separation of the commitment
inputs of every party from the message-hash inputs, and the tie of the challenge inputs. -/
theorem vs_premises :
    SeedPieceLaw vsScheme ∧ HashCostBound vsScheme ctrCost ∧
      (∀ nC qS qRO : ℕ, ∃ qROm qROi : ℕ,
        IdealBudget vsScheme ctrCost nC qS qRO qROm ∧
          SimBudget vsScheme ctrCost qS qROm qROi) ∧
      RejLaw vsRej coinTerms (fun _ _ => True) ($ᵗ Bool : ProbComp Bool) ∧
      (∀ qS : ℕ, ShortLaw vsShape coinTerms (fun _ _ => True) (slotSessions vsScheme qS)) ∧
      EntropyLaw vsShape ∧ TermsSane coinTerms ∧ 0 < vsScheme.slots ∧ KeygenLaw vsScheme ∧
      Nonempty (VerifyShape vsShape) ∧ (∀ h, CmtMuApart vsShape h) ∧
      ChalMuTied vsShape (fun tr => tr) :=
  ⟨seedPieceLaw_ctrScheme, hashCostBound_vsScheme,
    fun nC qS qRO => ⟨_, _, idealBudget_double vsScheme ctrCost nC qS qRO,
      simBudget_exact vsScheme ctrCost qS _⟩,
    ⟨rejLaw_ctrScheme.coin_true, rejLaw_ctrScheme.ratio, rejLaw_ctrScheme.accept⟩,
    fun _ => shortLaw_ctrScheme _,
    ⟨entropyLaw_ctrScheme.rk_guess, entropyLaw_ctrScheme.high_guess,
      entropyLaw_ctrScheme.mu_guess⟩,
    termsSane_coinTerms, Nat.one_pos, keygenLaw_ctrScheme,
    ⟨vsVerifyShape⟩, vs_cmtMuApart, vs_chalMuTied⟩

end Group101Proof
