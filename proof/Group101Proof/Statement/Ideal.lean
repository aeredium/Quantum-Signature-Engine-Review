/-
The statement, part 5: the ideal key generation the ceremony is compared with, and the two games
that the simulation lemma and the lemma of the final step speak about.

Nothing is proven in this file. In the ideal world there is no ceremony and no long-term key: one
key is made, the honest piece by the dealer's draw, the two other partial public keys by the
adversary. In the simulated world the honest signer is replaced by a program that does not hold
the piece.
-/
import Group101Proof.Statement.Game

open OracleSpec OracleComp ENNReal

namespace Group101Proof.Statement

variable (S : Scheme)

/-- **The adversary of the ideal world.** It names the honest party. In a first stage it is given
the matrix seed and fixes the partial public keys of its two parties: `choose` returns one vector
for each party, and the vector in the honest party's place is not used. These are any vectors of
the right shape, and no short piece need stand behind them: the type `S.Rk` holds
every vector, and nothing is asked of them. In a second stage it is given the honest partial
public key in full and the public key, runs signing sessions with the honest party, and gives a
message, a context string and a signature. -/
structure IdealAdversary where
  /-- The party that stays honest. -/
  honest : Party
  /-- What the adversary keeps between its two stages. -/
  St : Type
  /-- First stage: from the matrix seed, the partial public keys of the adversary's parties. -/
  choose : B32 → SchemeComp S ((Party → S.Rk) × St)
  /-- Second stage: from the honest partial public key and the public key, a forgery attempt. -/
  main : St → S.Rk → S.PK →
    OracleComp ((unifSpec + S.roSpec) + signSpec S) (S.Msg × S.Ctx × S.Sig)

/-- **The ideal key generation.** The honest party's piece is drawn as the dealer of the
published scheme draws a piece, and the adversary fixes the partial public keys of its two
parties before it sees anything that depends on the honest piece. The matrix seed is uniform, as
in the paper, Figure 5, line 1 ("ρ ← {0,1}^256"), and the adversary sees it before it chooses, as
it does in the ceremony. The public key is that of the sum of the three partial public keys, as in
round 5 of the ceremony specification. The result is the adversary's state, the honest partial
public key in full, and what the honest party holds for signing. -/
def idealKeyGen (A : IdealAdversary S) : SchemeComp S (A.St × S.Rk × SigningKey S) := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let (t, st) ← A.choose rho
  let piece ← (liftM S.dealerPiece : SchemeComp S S.Piece)
  let th := S.partialKey rho piece
  let t' := Function.update t A.honest th
  let pk := S.publicKey rho (t' 0 + t' 1 + t' 2)
  return (st, th, ⟨rho, S.trOf pk, pk, piece⟩)

/-- **The ideal game.** The key is made by the ideal key generation. The adversary is given the
honest partial public key in full, low part included, and the public key, and runs signing
sessions with the honest party, which signs with its piece exactly as in the real game. The game
says whether the adversary's output is a signature the standard verifier accepts under the public
key on a pair the honest party never took part in signing. -/
def idealGame (A : IdealAdversary S) : SchemeComp S Bool := do
  let (st, th, key) ← idealKeyGen S A
  let ((msg, ctx, sig), ss) ←
    (simulateQ ((unifSpec + S.roSpec).passthrough + signImpl S A.honest key)
      (A.main st th key.pk)).run (SignState.init S)
  let accepted ← S.mldsa.verify key.pk (msg, ctx) sig
  return accepted && !decide ((msg, ctx) ∈ ss.signed)

/-- The advantage of an adversary in the ideal game, with the hash functions of the scheme as
random oracles. -/
noncomputable def idealAdvantage (A : IdealAdversary S) : ℝ≥0∞ :=
  (schemeRuntime S).evalDist (idealGame S A) {true}

/-- Whether a query of the ideal adversary starts a signing attempt. -/
def isIdealAttemptStart : ((unifSpec + S.roSpec) + signSpec S).Domain → Bool
  | .inr q => q.startsAttempt
  | _ => false

/-- Whether a query of the ideal adversary's second stage is a query to a hash function of the
scheme. -/
def isIdealSchemeHash : ((unifSpec + S.roSpec) + signSpec S).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Whether a query of the ideal adversary's first stage is a query to a hash function of the
scheme. -/
def isChooseSchemeHash : (unifSpec + S.roSpec).Domain → Bool
  | .inr _ => true
  | _ => false

/-- **The resources of an ideal adversary.** On every path it starts at most `qS` signing
attempts, and its two stages together make at most `qRO` queries to the hash functions of the
scheme. -/
def IdealAdversary.Bounded {S : Scheme} (A : IdealAdversary S) (qS qRO : ℕ) : Prop :=
  (∀ st th pk, (A.main st th pk).IsQueryBoundP (fun t => isIdealAttemptStart S t = true) qS) ∧
    ∃ a b : ℕ, a + b ≤ qRO ∧
      (∀ rho, (A.choose rho).IsQueryBoundP (fun t => isChooseSchemeHash S t = true) a) ∧
      (∀ st th pk, (A.main st th pk).IsQueryBoundP (fun t => isIdealSchemeHash S t = true) b)

/-! ## The simulated world -/

/-- **A simulator of the honest signer.** It is a program that answers the signing queries in the
place of the honest party, and answers every query to the hash functions of the scheme itself, so
that it may choose their answers. By its type it is never given the key piece. Before the
adversary's second stage it is told, through `setup`, the honest party's number, the matrix seed
`rho`, the honest partial public key `t_h` and the public key, and nothing else: not the partial
public keys of the two other parties. This is what the simulated signer of the paper's Games 7 to
11 (Appendix G) uses when all parties are required: the matrix, the partial public key of the
secret the honest signer signs with, and the verification key, which that signer holds
throughout. The 64-byte value `tr` under the hashes is `S.trOf` of the public key. The public key
is needed for the last signing query, where the honest party combines the three responses and
passes the candidate through the gate, both under the public key (`Sim/Plan.md`, D1).

The simulator may give the game up: `failed` reads its state at the end, and a run in which it
says `true` is lost by the adversary. It is the flag of the paper's Games 2 to 8, which is raised
when an answer of a hash must be chosen at an input already asked, or when two answers collide. -/
structure SignSimulator where
  /-- What the simulator keeps. -/
  St : Type
  /-- Its state at the start. -/
  init : St
  /-- Its answers to the hash functions of the scheme. -/
  ro : QueryImpl S.roSpec (StateT St ProbComp)
  /-- What it is told about the key: the honest party, `rho`, `t_h` and the public key. -/
  setup : Party → B32 → S.Rk → S.PK → StateT St ProbComp Unit
  /-- Its answers to the signing queries. -/
  sign : QueryImpl (signSpec S) (StateT St ProbComp)
  /-- Whether the simulator gave the game up (the flag of the paper's Games 2 to 8). -/
  failed : St → Bool

/-- What the simulated game records beside the simulator: the session identifiers used, and the
pairs of a message and a context string of the sessions that were started. It is the same record
the honest party keeps (`SignState.signed`), so that a forgery means the same in both worlds. -/
structure SimTrack where
  /-- The session identifiers used so far. -/
  used : List B32
  /-- The pairs of a message and a context string of the sessions started. -/
  signed : List (S.Msg × S.Ctx)

/-- The record after a signing query: a `start` on a new session identifier adds the identifier
and the pair; nothing else changes it. -/
def SimTrack.after {S : Scheme} (tr : SimTrack S) : SignQuery S → SimTrack S
  | .start sid msg ctx => if sid ∈ tr.used then tr else ⟨sid :: tr.used, (msg, ctx) :: tr.signed⟩
  | _ => tr

variable {S}

/-- Uniform sampling as it is, and the hash functions of the scheme as the simulator answers
them. -/
def SignSimulator.base (sim : SignSimulator S) :
    QueryImpl (unifSpec + S.roSpec) (StateT sim.St ProbComp) where
  toFun
    | .inl n => StateT.lift (liftM (unifSpec.query n) : ProbComp _)
    | .inr t => sim.ro t

/-- The oracles of the ideal adversary's second stage in the simulated world: sampling and hashing
as in `SignSimulator.base`, signing by the simulator, with the record kept beside. -/
def SignSimulator.tracked (sim : SignSimulator S) :
    QueryImpl ((unifSpec + S.roSpec) + signSpec S)
      (StateT (SimTrack S) (StateT sim.St ProbComp)) where
  toFun
    | .inl t => StateT.lift (sim.base t)
    | .inr q => fun tr => do
      let a ← sim.sign q
      pure (a, tr.after q)

variable (S)

/-- **The simulated game.** It is the ideal game with the honest signer replaced by the simulator.
The key is made as in the ideal key generation; the piece is used to compute the honest partial
public key and for nothing else. The simulator answers every hash query of the scheme, those of
the adversary's first stage and of the final verification included, and every signing query. The
game says whether the adversary's output verifies under the public key on a pair for which no
session was started, in a run the simulator did not give up. -/
def simGame (sim : SignSimulator S) (A : IdealAdversary S) : ProbComp Bool := do
  let (won, st) ← (do
    let rho ← (StateT.lift ($ᵗ B32 : ProbComp B32) : StateT sim.St ProbComp B32)
    let (t, st) ← simulateQ sim.base (A.choose rho)
    let piece ← (StateT.lift S.dealerPiece : StateT sim.St ProbComp S.Piece)
    let th := S.partialKey rho piece
    let t' := Function.update t A.honest th
    let pk := S.publicKey rho (t' 0 + t' 1 + t' 2)
    sim.setup A.honest rho th pk
    let ((msg, ctx, sig), tr) ← (simulateQ sim.tracked (A.main st th pk)).run ⟨[], []⟩
    let accepted ← simulateQ sim.base (S.mldsa.verify pk (msg, ctx) sig)
    return accepted && !decide ((msg, ctx) ∈ tr.signed) :
      StateT sim.St ProbComp Bool).run sim.init
  return won && !sim.failed st

/-- The advantage of an adversary in the simulated game. -/
noncomputable def simAdvantage (sim : SignSimulator S) (A : IdealAdversary S) : ℝ≥0∞ :=
  Pr{let b ← simGame S sim A}[b = true]

end Group101Proof.Statement
