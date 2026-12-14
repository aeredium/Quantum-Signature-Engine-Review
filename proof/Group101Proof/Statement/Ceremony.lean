/-
The statement, part 2: the ceremony of the specification, rounds 1 to 5, with the
transcript signature of round 4.

Nothing is proven in this file. Each round is what one party computes in that round. The same
functions serve all three parties; `honestCeremony` runs the three together when all are honest.

Not modelled here, and said so in `docs/statement.md`: the envelope, the byte layout, the fault
codes, timeouts, the record, the overwriting of secrets, and the trial signature of round 6 as a
condition of acceptance.
-/
import Group101Proof.Statement.Basic

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

variable (S : Scheme)

/-- **The public inputs of a ceremony.** The ceremony specification, "Inputs of party i": "`cid`: a
32-byte ceremony identifier", "`group`: the caller's group label", "`lpk_0`, `lpk_1`, `lpk_2`: the
long-term transcript public keys of the three parties, in party order". -/
structure CeremonyInput where
  /-- The ceremony identifier. -/
  cid : B32
  /-- The caller's group label. -/
  group : S.Group
  /-- The long-term public keys, in party order. -/
  lpk : Party → S.PK

/-- **The ceremony context.** The ceremony specification, "The ceremony context":
"`ctx64 = H("AER-G101-DKG-CTX-V1", 64, cid, group, lpk_0, lpk_1, lpk_2)`". -/
def ceremonyContext (inp : CeremonyInput S) : OracleComp (World S) B64 :=
  hCtx S inp.cid inp.group inp.lpk

/-- **Round 1, commit to randomness.** The ceremony specification, round 1: party i reads "`k_i`, 32
bytes. Private. Never sent." and "`r_i`, 32 bytes", "computes `c_i = H("AER-G101-DKG-COMMIT-R-V1",
32, ctx64, i, r_i)` and broadcasts the payload `c_i`". The result is `(k_i, r_i, c_i)`; only `c_i`
is sent. -/
def round1 (ctx : B64) (i : Party) : OracleComp (World S) (B32 × B32 × B32) := do
  let k ← ($ᵗ B32 : ProbComp B32)
  let r ← ($ᵗ B32 : ProbComp B32)
  let c ← hCommitR S ctx i r
  return (k, r, c)

/-- **The check of round 3, step 1.** The ceremony specification, round 3: "Checks for every j, its
own included, that `c_j == H("AER-G101-DKG-COMMIT-R-V1", 32, ctx64, j, r_j)`". -/
def commitROpens (ctx : B64) (c r : Party → B32) : OracleComp (World S) Bool :=
  allParties fun j => do
    let c' ← hCommitR S ctx j (r j)
    return decide (c j = c')

/-- What a party holds after round 3: the matrix seed, its key piece, its partial public key and
its commitment to the partial public key. -/
structure Round3Out where
  /-- The seed of the public matrix. -/
  rho : B32
  /-- The key piece of the party. It never leaves the party. -/
  piece : S.Piece
  /-- The partial public key of the party. -/
  t : S.Rk
  /-- The commitment to the partial public key. It is what the party broadcasts in round 3. -/
  d : B32

/-- **Round 3, derive the piece and commit to the partial public key.** The ceremony specification,
round 3, steps 1 to 7: the check of the commitments; "`rho = H("AER-G101-DKG-RHO-V1", 32, ctx64,
R)`"; "`seed_i = H("AER-G101-DKG-KEYGEN-V1", 64, ctx64, i, k_i, R)`"; "Derives its key piece from
`seed_i`"; "`t_i = A·s1 + s2`"; "`d_i = H("AER-G101-DKG-COMMIT-T-V1", 32, ctx64, i, t_i)` and
broadcasts the payload `d_i`". The result is empty when a commitment does not open (fault
`PQ-DKG-003`). -/
def round3 (ctx : B64) (i : Party) (k : B32) (c r : Party → B32) :
    OracleComp (World S) (Option (Round3Out S)) := do
  if ← commitROpens S ctx c r then
    let rho ← hRho S ctx r
    let seed ← hKeygen S ctx i k r
    let piece := S.expandPiece seed
    let t := S.partialKey rho piece
    let d ← hCommitT S ctx i t
    return some ⟨rho, piece, t, d⟩
  else
    return none

/-- **The message of the transcript signature.** The ceremony specification, round 4, step 2:
"`m_i = H("AER-G101-DKG-TRANSCRIPT-V1", 64, transcript, i, t_i)`". -/
def transcriptMessage (tr : Transcript) (j : Party) (t : S.Rk) : OracleComp (World S) S.Msg := do
  let m ← hTranscript S tr j t
  return S.msgOfHash m

/-- **Round 4, the transcript signature.** The ceremony specification, round 4, steps 2 to 4: "Sets
`s_i` to the long-term transcript signature over `m_i`", made "with the context string
`AER-G101-DKG`"; "Broadcasts the payload `t_i ‖ s_i`". The result is `s_i`. -/
def round4 (lpk : S.PK) (lsk : S.LSK) (tr : Transcript) (i : Party) (t : S.Rk) :
    OracleComp (World S) S.Sig := do
  let m ← transcriptMessage S tr i t
  liftS S (S.mldsa.sign lpk lsk (m, S.ctxDKG))

/-- **Round 5, aggregate.** The ceremony specification, round 5: for every j, "Verifies `s_j` over
`H("AER-G101-DKG-TRANSCRIPT-V1", 64, transcript, j, t_j)` under `lpk_j`" and "Checks
`d_j == H("AER-G101-DKG-COMMIT-T-V1", 32, ctx64, j, t_j)`"; then "sums the three partial public
keys coefficient by coefficient modulo q, rounds the sum as ML-DSA does … and packs `rho ‖ t1`".
The result is the public key, or nothing when a check fails (faults `PQ-DKG-005`, `PQ-DKG-004`).
The third check of the ceremony specification, the canonical encoding of `t_j` (`PQ-DKG-006`),
cannot fail here: a value of type `S.Rk` is a vector modulo q by its type. -/
def round5 (lpk : Party → S.PK) (tr : Transcript) (rho : B32) (t : Party → S.Rk)
    (s : Party → S.Sig) : OracleComp (World S) (Option S.PK) := do
  let ok ← allParties fun j => do
    let m ← transcriptMessage S tr j (t j)
    let sigOk ← liftS S (S.mldsa.verify (lpk j) (m, S.ctxDKG) (s j))
    let d' ← hCommitT S tr.ctx j (t j)
    return sigOk && decide (tr.d j = d')
  if ok then
    return some (S.publicKey rho (t 0 + t 1 + t 2))
  else
    return none

/-- **What a party holds for signing after round 5.** The ceremony specification, round 5: "It
builds its private key from `rho`, `tr` and its own piece". The public key is kept beside them for
the verification gate. -/
structure SigningKey where
  /-- The seed of the public matrix. -/
  rho : B32
  /-- The 64-byte hash `tr` of the public key. -/
  tr : B64
  /-- The public key the party computed. -/
  pk : S.PK
  /-- The key piece of the party. -/
  piece : S.Piece

/-- **The message of the trial signature.** The ceremony specification, round 6: "the message is
`H("AER-G101-DKG-TRIAL-V1", 64, ctx64, pk_bytes)`". -/
def trialMessage (ctx : B64) (pk : S.PK) : OracleComp (World S) S.Msg := do
  let m ← hTrial S ctx pk
  return S.msgOfHash m

/-- **Rounds 1 to 5 with three honest parties.** The three parties run the rounds above on the
same inputs and every message reaches every party. The result is, for each party, the key it holds
after round 5, or nothing. It shows the ceremony as a protocol of three parties; the security
statement does not use it. -/
def honestCeremony (inp : CeremonyInput S) (lsk : Party → S.LSK) :
    OracleComp (World S) (Party → Option (SigningKey S)) := do
  let ctx ← ceremonyContext S inp
  let o1 ← finMapM 3 (fun i => round1 S ctx i)
  let c : Party → B32 := fun i => (o1 i).2.2
  let r : Party → B32 := fun i => (o1 i).2.1
  let o3 ← finMapM 3 (fun i => round3 S ctx i (o1 i).1 c r)
  match o3 0, o3 1, o3 2 with
  | some a0, some a1, some a2 =>
    let o : Party → Round3Out S := ![a0, a1, a2]
    let tr : Transcript := ⟨ctx, c, r, fun i => (o i).d⟩
    let s ← finMapM 3 (fun i => round4 S (inp.lpk i) (lsk i) tr i (o i).t)
    let pk ← finMapM 3 (fun i => round5 S inp.lpk tr (o i).rho (fun j => (o j).t) s)
    return fun i => (pk i).map fun p => ⟨(o i).rho, S.trOf p, p, (o i).piece⟩
  | _, _, _ => return fun _ => none

end Group101Proof.Statement
