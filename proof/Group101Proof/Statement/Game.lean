/-
The statement, part 4: the adversary, the real game and what a forgery is.

Nothing is proven in this file. One party is honest. The adversary speaks for the two others, in
any number of ceremonies and any number of signing sessions, all open at once if it likes.
-/
import Group101Proof.Statement.Signing

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

variable (S : Scheme)

/-- **What the adversary may ask of the honest party in a ceremony.** The adversary speaks for the
two other parties, so it gives their messages of a round and is given the honest party's message
of the next round. `n` is a handle by which the adversary names the ceremony; it may run many.

* `start`: the caller's inputs (the ceremony specification, "Inputs of party i"); the answer is the
  honest `c_h` of round 1. The honest party uses its own long-term public key in its own place.
* `round2`: the two other commitments `c_j`; the answer is the honest `r_h`.
* `round3`: the two other random strings `r_j`; the answer is the honest `d_h`.
* `round4`: the two other commitments `d_j`; the answer is the honest `t_h` and `s_h`.
* `round5`: the two other partial public keys `t_j`, any vectors, and the two other transcript
  signatures; the answer is the public key the honest party computed, if every check passed. -/
inductive CerQuery
  | start (n : ℕ) (cid : B32) (group : S.Group) (lpk : Party → S.PK)
  | round2 (n : ℕ) (c : Party → B32)
  | round3 (n : ℕ) (r : Party → B32)
  | round4 (n : ℕ) (d : Party → B32)
  | round5 (n : ℕ) (t : Party → S.Rk) (s : Party → S.Sig)

/-- The answer to each ceremony query. An empty answer is a refusal or a fault. -/
def CerQuery.Out : CerQuery S → Type
  | .start .. => Option B32
  | .round2 .. => Option B32
  | .round3 .. => Option B32
  | .round4 .. => Option (S.Rk × S.Sig)
  | .round5 .. => Option S.PK

/-- The handle of the ceremony a query belongs to. -/
def CerQuery.handle : CerQuery S → ℕ
  | .start n .. => n
  | .round2 n .. => n
  | .round3 n .. => n
  | .round4 n .. => n
  | .round5 n .. => n

/-- The ceremony queries as an oracle. -/
def cerQuerySpec : OracleSpec.{0, 0} (CerQuery S) := CerQuery.Out S

/-- The refusal of a ceremony query. -/
def CerQuery.refuse : (q : CerQuery S) → CerQuery.Out S q
  | .start .. => none
  | .round2 .. => none
  | .round3 .. => none
  | .round4 .. => none
  | .round5 .. => none

/-- **Where the honest party stands in one ceremony.** After round 3 the secret `k_h` is no longer
held (the ceremony specification, round 3, step 5: "Then it overwrites `seed_i` and `k_i` with
zeros"). -/
inductive CerState
  /-- Not started. -/
  | idle
  /-- Round 1 sent: the long-term keys, the context, `k_h`, `r_h`, `c_h`. -/
  | sent1 (lpk : Party → S.PK) (ctx : B64) (k r c : B32)
  /-- Round 2 sent: all three commitments `c` are held. -/
  | sent2 (lpk : Party → S.PK) (ctx : B64) (k r : B32) (c : Party → B32)
  /-- Round 3 sent: all three `c` and `r`, and the party's own piece, are held. -/
  | sent3 (lpk : Party → S.PK) (ctx : B64) (c r : Party → B32) (o : Round3Out S)
  /-- Round 4 sent: the transcript and the party's own signature over it are held. -/
  | sent4 (lpk : Party → S.PK) (tr : Transcript) (o : Round3Out S) (s : S.Sig)
  /-- Round 5 passed: the party holds a key. -/
  | done (ctx : B64) (key : SigningKey S)
  /-- The ceremony ended with a fault, and the party holds nothing of it. -/
  | failed

/-- A ceremony query that does not fit where the ceremony stands ends the ceremony (the ceremony
specification: "a party ends the ceremony when it is given an envelope whose … round … is not
exactly what it expects at that moment"), unless the ceremony is finished already, which stays as it
is. -/
def CerState.afterRefusal : CerState S → CerState S
  | .done ctx key => .done ctx key
  | _ => .failed

/-- **The honest party in one ceremony.** Party `h` with the long-term key pair `(lpk, lsk)` answers
the ceremony queries as rounds 1 to 5 of the ceremony specification say. It uses its own values in
its own place, never what the adversary gives for that place (the ceremony specification: "A party
never takes its own message from the network: it keeps its own value when it makes it"). -/
def cerStep (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    (q : CerQuery S) → CerState S → OracleComp (World S) (CerQuery.Out S q × CerState S)
  | .start _ cid group lpks, .idle => do
    let lpks' := Function.update lpks h lpk
    let ctx ← ceremonyContext S ⟨cid, group, lpks'⟩
    let (k, r, c) ← round1 S ctx h
    pure (some c, .sent1 lpks' ctx k r c)
  | .round2 _ c, .sent1 lpks ctx k r cOwn =>
    pure (some r, .sent2 lpks ctx k r (Function.update c h cOwn))
  | .round3 _ r, .sent2 lpks ctx k rOwn c => do
    let r' := Function.update r h rOwn
    match ← round3 S ctx h k c r' with
    | some o => pure (some o.d, .sent3 lpks ctx c r' o)
    | none => pure (none, .failed)
  | .round4 _ d, .sent3 lpks ctx c r o => do
    let tr : Transcript := ⟨ctx, c, r, Function.update d h o.d⟩
    let s ← round4 S (lpks h) lsk tr h o.t
    pure (some (o.t, s), .sent4 lpks tr o s)
  | .round5 _ t s, .sent4 lpks tr o sOwn => do
    match ← round5 S lpks tr o.rho (Function.update t h o.t) (Function.update s h sOwn) with
    | some pk => pure (some pk, .done tr.ctx ⟨o.rho, S.trOf pk, pk, o.piece⟩)
    | none => pure (none, .failed)
  | q, st => pure (q.refuse, st.afterRefusal)

/-- The signing queries, each under the key of the ceremony with a given handle. A signing
session is bound to one key. -/
def keyedSignSpec : OracleSpec.{0, 0} (ℕ × SignQuery S) := fun q => SignQuery.Out S q.2

/-- **Everything the adversary may ask of the honest party.** A ceremony query, or a signing query
under the key of the ceremony with a given handle. -/
abbrev honestSpec : OracleSpec.{0, 0} (CerQuery S ⊕ (ℕ × SignQuery S)) :=
  cerQuerySpec S + keyedSignSpec S

/-- **Everything the honest party holds**: where each ceremony stands, and its signing sessions
under the key of each ceremony. -/
structure HonestState where
  /-- The ceremonies, by handle. -/
  cer : ℕ → CerState S
  /-- The signing sessions, by the handle of the ceremony that made the key. -/
  sign : ℕ → SignState S

/-- Nothing started. -/
def HonestState.init : HonestState S := ⟨fun _ => .idle, fun _ => SignState.init S⟩

/-- **The honest party.** Ceremony queries go to the ceremony with their handle. A signing query
under the handle `n` is answered once the ceremony `n` has passed round 5, with the key of that
ceremony, and is refused before. The trial signature of round 6 is a signing session like any
other, started by the adversary on the trial message; the honest party does not wait for it
before it signs other messages, which gives the adversary more than the engine gives it. -/
def honestImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    QueryImpl (honestSpec S) (StateT (HonestState S) (OracleComp (World S))) where
  toFun
    | .inl q => fun st => do
      let (a, c) ← cerStep S h lpk lsk q (st.cer q.handle)
      pure (a, { st with cer := Function.update st.cer q.handle c })
    | .inr (n, q) => fun st =>
      match st.cer n with
      | .done _ key => do
        let (a, s) ← liftS S ((signImpl S h key q).run (st.sign n))
        pure (a, { st with sign := Function.update st.sign n s })
      | _ => pure (q.refuse, st)

/-- **The adversary.** It names the honest party before anything starts, so it corrupts the two
others before the ceremony starts. It is given the honest party's long-term public key. It sees
everything the two corrupted parties see: every message of the honest party is an answer to one
of its queries, and it may query every hash oracle itself. It speaks for them as it likes: the
values it gives in a query are any values of the right shape. It runs ceremonies and signing
sessions in any order and number, all at once if it likes, and may make any run end early by not
asking the next query. It ends by naming a ceremony and giving a message, a context string and a
signature. -/
structure Adversary where
  /-- The party that stays honest. The two others are the adversary's. -/
  honest : Party
  /-- The run of the adversary, given the honest party's long-term public key. -/
  main : S.PK → OracleComp (World S + honestSpec S) (ℕ × S.Msg × S.Ctx × S.Sig)

/-- **What a forgery is.** A forgery is a signature that the standard verifier of ML-DSA-65
accepts under the public key the honest party took from the ceremony, on a message and context the
honest party never took part in signing. The ceremony is the one the adversary names. The honest
party took part in signing a pair when a session on it was started under that key, and the pair of
the trial message and the trial context string always counts as signed (the ceremony specification,
round 6). -/
def isForgery (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig) :
    OracleComp (World S) Bool :=
  match st.cer n with
  | .done cctx key => do
    let accepted ← liftS S (S.mldsa.verify key.pk (msg, ctx) sig)
    let trial ← trialMessage S cctx key.pk
    return accepted && !decide ((msg, ctx) ∈ (st.sign n).signed)
      && !decide ((msg, ctx) = (trial, S.ctxTrial))
  | _ => return false

/-- **The real game.** The honest party's long-term key pair is generated; the adversary runs
against the honest party; the game says whether the adversary's output is a forgery. -/
def realGame (A : Adversary S) : OracleComp (World S) Bool := do
  let (lpk, lsk) ← liftS S S.mldsa.keygen
  let ((n, msg, ctx, sig), st) ←
    (simulateQ ((World S).passthrough + honestImpl S A.honest lpk lsk) (A.main lpk)).run
      (HonestState.init S)
  isForgery S st n msg ctx sig

/-- **The advantage of the adversary against the scheme with the ceremony**: the probability that
the real game ends with a forgery, with every hash a random oracle. -/
noncomputable def realAdvantage (A : Adversary S) : ℝ≥0∞ :=
  (worldRuntime S).evalDist (realGame S A) {true}

/-- Whether a query of the adversary is a query to the hash `H` of the ceremony. -/
def isCeremonyHash : (World S + honestSpec S).Domain → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- Whether a query of the adversary starts a ceremony. -/
def isCeremonyStart : (World S + honestSpec S).Domain → Bool
  | .inr (.inl (.start ..)) => true
  | _ => false

/-- Whether a query of the adversary starts a signing attempt. -/
def isAttemptStart : (World S + honestSpec S).Domain → Bool
  | .inr (.inr (_, q)) => q.startsAttempt
  | _ => false

/-- Whether a query of the adversary is a query to a hash function of ML-DSA or of the threshold
scheme. The paper's Theorem G.1 counts these queries (its `Q_H` and `Q_Hcmt`). -/
def isSchemeHash : (World S + honestSpec S).Domain → Bool
  | .inl (.inr (.inl _)) => true
  | _ => false

/-- **The resources of an adversary.** On every path it makes at most `qH` queries to the hash `H`
of the ceremony, starts at most `nC` ceremonies, starts at most `qS` signing attempts, and makes at
most `qRO` queries to the hash functions of ML-DSA and of the threshold scheme. Its other queries
are not counted. -/
def Adversary.Bounded {S : Scheme} (A : Adversary S) (qH nC qS qRO : ℕ) : Prop :=
  ∀ lpk, (A.main lpk).IsQueryBoundP (fun t => isCeremonyHash S t = true) qH ∧
    (A.main lpk).IsQueryBoundP (fun t => isCeremonyStart S t = true) nC ∧
    (A.main lpk).IsQueryBoundP (fun t => isAttemptStart S t = true) qS ∧
    (A.main lpk).IsQueryBoundP (fun t => isSchemeHash S t = true) qRO

end Group101Proof.Statement
