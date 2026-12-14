/-
The statement, part 3: the signing protocol, at the level of its three rounds and its
slots, and the signing session of one party as the adversary meets it.

Nothing is proven in this file. The rounds are those of Figure 6 of the paper, with the algorithms
of the paper as parameters (`Scheme`). Three facts of the signing engine are
carried beside them: every candidate signature goes through the verification gate, all
three parties sign, and a session is bound to one key, one message and one context string.
-/
import Group101Proof.Statement.Ceremony

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

variable (S : Scheme)

/-- **What a party holds after round 1 of a signing attempt.** The paper, Figure 6, `ShareSign_1`,
line 4: "st_i := st_i ∪ {(cmt_i, w_i, r_i)}", for every slot. -/
structure Round1State where
  /-- The secret randomness of each slot. -/
  mask : Slot S → S.Mask
  /-- The commitment of each slot. -/
  w : Slot S → S.Rk
  /-- The commitment hash, which is what the party broadcasts in round 1. -/
  cmt : B32

/-- **Signing round 1.** The paper, Figure 6, `ShareSign_1`: "r_i ← χ_r", "w_i := [A I]·r_i",
"cmt_i = H_cmt(vk, i, w_i)", once for each of the `K` slots, with one hash over all of them. The
party broadcasts the hash. Nothing in this round depends on the key piece, on the message or on
what the other parties send. -/
def signRound1 (key : SigningKey S) (i : Party) : SchemeComp S (Round1State S) := do
  let mask ← finMapM S.slots (fun _ => (liftM S.sampleMask : SchemeComp S S.Mask))
  let w : Slot S → S.Rk := fun s => S.commit key.rho (mask s)
  let cmt ← S.hashCommit key.tr i w
  return ⟨mask, w, cmt⟩

/-- **The check of signing round 3.** The paper, Figure 6, `ShareSign_3`, line 4:
"assert{ ∀ j ∈ act, cmt_j = H_cmt(vk, j, w_j) }". -/
def commitmentsOpen (key : SigningKey S) (cmt : Party → B32) (w : Party → Slot S → S.Rk) :
    SchemeComp S Bool :=
  allParties fun j => do
    let h ← S.hashCommit key.tr j (w j)
    return decide (cmt j = h)

/-- **Signing round 3.** The paper, Figure 6, `ShareSign_3`: the check of the commitments, then in
each slot "w := Σ w_j", the challenge `c` from `tr`, the message and `w`, and the response
"z_i ← HRej(c·s_i, …; r_i)". All three parties sign, so the secret of party i is its own piece
(all three parties are required for every signature). A slot in which the party rejects
has no response; the other slots are answered. The result is empty when a commitment does not
open. Round 2 is not a function: in it the party sends the commitments `w` it made in round 1. -/
def signRound3 (key : SigningKey S) (msg : S.Msg) (ctx : S.Ctx) (mask : Slot S → S.Mask)
    (cmt : Party → B32) (w : Party → Slot S → S.Rk) :
    SchemeComp S (Option (Slot S → Option S.Resp)) := do
  if ← commitmentsOpen S key cmt w then
    let z ← finMapM S.slots fun s => do
      let c ← S.challenge key.tr msg ctx (w 0 s + w 1 s + w 2 s)
      (liftM (S.respond c key.piece (mask s)) : SchemeComp S (Option S.Resp))
    return some z
  else
    return none

/-- **The verification gate.** Every signature is verified by an independent implementation of
FIPS 204 before it is returned. The gate is the standard verifier of ML-DSA-65 on the
public key, the message and the context string. -/
def gate (pk : S.PK) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig) : SchemeComp S Bool :=
  S.mldsa.verify pk (msg, ctx) sig

/-- **Combination through the gate.** The slots are walked in order. A slot with a response of all
three parties is combined (the paper, Figure 7, `Combine`), and the candidate is given to the gate.
The first candidate the gate accepts is the signature. A slot that does not verify is
skipped. -/
def combineGated (pk : S.PK) (msg : S.Msg) (ctx : S.Ctx) (w : Party → Slot S → S.Rk)
    (z : Party → Slot S → Option S.Resp) : SchemeComp S (Option S.Sig) :=
  firstSomeM S.slots fun s =>
    match z 0 s, z 1 s, z 2 s with
    | some z0, some z1, some z2 => do
      match ← S.combine pk msg ctx (fun j => w j s) ![z0, z1, z2] with
      | some sig => do
        if ← gate S pk msg ctx sig then return some sig else return none
      | none => return none
    | _, _, _ => return none

/-- **One signing attempt with three honest parties.** The three parties run rounds 1 to 3 on the
same message and context and every message reaches every party; the result is the signature of the
attempt, or nothing. It shows the signing protocol as a protocol of three parties; the security
statement does not use it. -/
def honestAttempt (key : Party → SigningKey S) (msg : S.Msg) (ctx : S.Ctx) :
    SchemeComp S (Option S.Sig) := do
  let st ← finMapM 3 (fun i => signRound1 S (key i) i)
  let cmt : Party → B32 := fun i => (st i).cmt
  let w : Party → Slot S → S.Rk := fun i => (st i).w
  let z ← finMapM 3 (fun i => signRound3 S (key i) msg ctx (st i).mask cmt w)
  match z 0, z 1, z 2 with
  | some z0, some z1, some z2 => combineGated S (key 0).pk msg ctx w ![z0, z1, z2]
  | _, _, _ => return none

/-! ## The signing session of one party, as the adversary meets it -/

/-- **What the adversary may ask of the honest party in signing.** The adversary speaks for the two
other parties, so it gives their messages of a round and is given the honest party's message of
the next. `sid` is the session identifier.

* `start`: open a session on a message and a context string, and get the honest commitment hash of
  attempt 1. The session is bound to that message and context from here on.
* `next`: leave the current attempt and start the next one (an attempt that one party has
  left is left by all), and get its commitment hash.
* `round2`: give the two other commitment hashes, get the honest commitments of all slots.
* `round3`: give the two other parties' commitments, get the honest responses, slot by slot. A
  slot the honest party refused is visible as an empty slot.
* `finish`: give the two other parties' responses and get what the honest party returns, which is
  a signature only if the gate accepted it. -/
inductive SignQuery
  | start (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
  | next (sid : B32)
  | round2 (sid : B32) (cmt : Party → B32)
  | round3 (sid : B32) (w : Party → Slot S → S.Rk)
  | finish (sid : B32) (z : Party → Slot S → Option S.Resp)

/-- The answer to each signing query. An empty answer is a refusal. -/
def SignQuery.Out : SignQuery S → Type
  | .start .. => Option B32
  | .next .. => Option B32
  | .round2 .. => Option (Slot S → S.Rk)
  | .round3 .. => Option (Slot S → Option S.Resp)
  | .finish .. => Option S.Sig

/-- The signing queries as an oracle. -/
def signSpec : OracleSpec.{0, 0} (SignQuery S) := SignQuery.Out S

/-- The refusal of a signing query. -/
def SignQuery.refuse : (q : SignQuery S) → SignQuery.Out S q
  | .start .. => none
  | .next .. => none
  | .round2 .. => none
  | .round3 .. => none
  | .finish .. => none

/-- Whether a signing query starts an attempt. The number of such queries is the number of signing
attempts the honest party takes part in. -/
def SignQuery.startsAttempt : SignQuery S → Bool
  | .start .. => true
  | .next .. => true
  | _ => false

/-- **Where the honest party stands in an attempt.** The state of an attempt is single-use: each
round is answered once, and the secret randomness is dropped when round 3 has been answered or
refused. -/
inductive AttemptState
  /-- Round 1 sent. -/
  | committed (st : Round1State S)
  /-- Round 2 sent; the three commitment hashes are held. -/
  | revealed (st : Round1State S) (cmt : Party → B32)
  /-- Round 3 sent; the commitments of all three and the party's own responses are held. -/
  | responded (w : Party → Slot S → S.Rk) (z : Slot S → Option S.Resp)
  /-- The attempt is over. -/
  | closed

/-- **A signing session of the honest party.** A signing session is bound to one key, one
message and one context string. The key is that of the oracle; the message and the context
are fixed here when the session starts. -/
structure Session where
  /-- The message of the session. -/
  msg : S.Msg
  /-- The context string of the session. -/
  ctx : S.Ctx
  /-- The number of the current attempt, from 1. -/
  attempt : ℕ
  /-- Where the party stands in the current attempt. -/
  state : AttemptState S

/-- **Everything the honest party holds about signing under one key**: its sessions, by session
identifier, and the list of the pairs of a message and a context string it took part in signing.
Any number of sessions may be open at once. -/
structure SignState where
  /-- The sessions, by identifier. -/
  sessions : B32 → Option (Session S)
  /-- The pairs of a message and a context string of all sessions that were started. -/
  signed : List (S.Msg × S.Ctx)

/-- No session and nothing signed. -/
def SignState.init : SignState S := ⟨fun _ => none, []⟩

/-- **The honest party in signing.** Party `i` holds `key` and answers the signing queries as the
rounds above say. A query that does not fit where the session stands is refused and changes
nothing (the signing engine refuses and drops it, and the attempt goes on). A session identifier is
used once. The pair of the message and the context is recorded as signed when the session starts:
from then on the honest party has taken part in signing it. The honest party uses its own values
in the place of party `i`, never what the adversary gives for that place (the ceremony
specification: "A party never takes its own message from the network"). -/
def signImpl (i : Party) (key : SigningKey S) :
    QueryImpl (signSpec S) (StateT (SignState S) (SchemeComp S)) where
  toFun
    | .start sid msg ctx => fun st =>
      match st.sessions sid with
      | some _ => pure (none, st)
      | none => do
        let r1 ← signRound1 S key i
        pure (some r1.cmt,
          { sessions := Function.update st.sessions sid (some ⟨msg, ctx, 1, .committed r1⟩),
            signed := (msg, ctx) :: st.signed })
    | .next sid => fun st =>
      match st.sessions sid with
      | none => pure (none, st)
      | some sess =>
        if sess.attempt < S.maxAttempts then do
          let r1 ← signRound1 S key i
          pure (some r1.cmt, { st with sessions := Function.update st.sessions sid <|
            (some { sess with attempt := sess.attempt + 1, state := .committed r1 }) })
        else
          pure (none, { st with sessions := Function.update st.sessions sid <|
            (some { sess with state := .closed }) })
    | .round2 sid cmt => fun st =>
      match st.sessions sid with
      | some ⟨msg, ctx, n, .committed r1⟩ =>
        pure (some r1.w, { st with sessions := Function.update st.sessions sid <|
          (some ⟨msg, ctx, n, .revealed r1 (Function.update cmt i r1.cmt)⟩) })
      | _ => pure (none, st)
    | .round3 sid w => fun st =>
      match st.sessions sid with
      | some ⟨msg, ctx, n, .revealed r1 cmt⟩ => do
        let w' := Function.update w i r1.w
        let z ← signRound3 S key msg ctx r1.mask cmt w'
        let state' : AttemptState S :=
          match z with
          | some zs => .responded w' zs
          | none => .closed
        pure (z, { st with sessions := Function.update st.sessions sid <|
          (some ⟨msg, ctx, n, state'⟩) })
      | _ => pure (none, st)
    | .finish sid z => fun st =>
      match st.sessions sid with
      | some ⟨msg, ctx, n, .responded w zOwn⟩ => do
        let sig ← combineGated S key.pk msg ctx w (Function.update z i zOwn)
        pure (sig, { st with sessions := Function.update st.sessions sid <|
          (some ⟨msg, ctx, n, .closed⟩) })
      | _ => pure (none, st)

end Group101Proof.Statement
