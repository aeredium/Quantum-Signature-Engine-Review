import Group101Proof.Sim.Slots

/-!
# The simulator of the honest signer, as a program

`Sim/Plan.md`, section 2 (D1, D3) and section 4. This file gives the simulator of the paper's
Appendix G, Games 10 and 11, for three parties of three with `K` slots, as a term of the type
`SignSimulator S` of the statement. Nothing is proven of it in this file; the simulation lemma is
proven for it in `Sim/AsmChain.lean` (`lemmaSimulation_paperSim`). It is given so that its work can
be read off it (`Sim/Plan.md`, D2): for each attempt it draws `K` seeds, `K` responses, at most `K`
vectors and one rest of a commitment answer, writes at most `K + 1` answers into its table, and
looks two commitments up in the list of the inputs asked.

It needs two things that the abstract scheme does not have, and takes them as arguments. Both
are definitions of the statement (`Statement/Target.lean`):

* `HashShape S`: at which inputs the commitment hash and the challenge ask the oracle, and how
  their answers are read (D3). The simulator writes answers at these inputs. An input of the
  commitment hash may be an input of the message hash, and the commitment hash reads 32 bytes
  of an answer that may hold more: at such an input the simulator writes the 32 bytes it sent
  as the first message of the attempt, with a rest that it draws when it writes;
* `RejShape S`: how the commitment of an answered slot is computed back from the response (D4).

It is told the public key by `setup` (D1), keeps it, and takes the value `tr` under the hashes
from it. It answers the last query of an attempt as the honest party does, by the combination
and the gate under the public key, on its own table.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- Where the simulator stands in an attempt. -/
inductive SimPhase
  /-- The first message is sent: 32 uniform bytes. -/
  | committed (cmt : B32)
  /-- The vectors are sent. `found` holds the vectors of the three parties when those of the
  two others were found under their hashes, and nothing when the attempt will not be answered;
  `z` holds the full response of each answered slot. -/
  | revealed (cmts : Party → B32) (found : Option (Party → Slot S → S.Rk))
      (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
  /-- The responses are sent. -/
  | responded (w : Party → Slot S → S.Rk) (z : Slot S → Option S.Resp)
  /-- The attempt is over. -/
  | closed

/-- A session of the simulator. -/
structure SimSess where
  /-- The message of the session. -/
  msg : S.Msg
  /-- The context string of the session. -/
  ctx : S.Ctx
  /-- The number of the current attempt, from 1. -/
  attempt : ℕ
  /-- Where the simulator stands in the current attempt. -/
  phase : SimPhase S

/-- What the simulator is told of the key. It holds no piece. -/
structure SimKey where
  /-- The honest party. -/
  h : Party
  /-- The matrix seed. -/
  rho : B32
  /-- The honest partial public key. -/
  th : S.Rk
  /-- The 64-byte value of the public key. -/
  tr : B64
  /-- The public key. -/
  pk : S.PK

variable {S}

/-- **The state of the simulator.** -/
structure SimState (H : HashShape S) where
  /-- Its table of the oracle. -/
  tab : S.roSpec.QueryCache
  /-- The inputs the table holds, the latest first. -/
  asked : List S.ιRO
  /-- The commitment hashes seen: drawn, written, or given by the adversary. -/
  cmtSeen : List B32
  /-- The values of the message hash drawn. -/
  muSeen : List H.Mu
  /-- What it was told of the key. -/
  key : Option (SimKey S)
  /-- Its sessions, by identifier. -/
  sess : B32 → Option (SimSess S)
  /-- The flag: the run is given up. -/
  failed : Bool

variable (H : HashShape S)

/-- Nothing asked, nothing told, no session, the flag down. -/
def SimState.init : SimState H := ⟨∅, [], [], [], none, fun _ => none, false⟩

/-- **A hash query answered by the simulator.** Lazy sampling on its table. The flag is raised
when a fresh commitment hash repeats one already seen, or a fresh message hash repeats one
already drawn (the paper's Games 4 and 5). -/
def simHash (t : S.ιRO) : StateT (SimState H) ProbComp (S.roSpec.Range t) := fun st =>
  match st.tab t with
  | some u => pure (u, st)
  | none => do
    let u ← ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))
    let badC : Bool := match H.cmtVal t u with
      | some v => decide (v ∈ st.cmtSeen)
      | none => false
    let badM : Bool := match H.muVal t u with
      | some m => decide (m ∈ st.muSeen)
      | none => false
    pure (u, { st with
      tab := st.tab.cacheQuery t u
      asked := t :: st.asked
      cmtSeen := match H.cmtVal t u with
        | some v => v :: st.cmtSeen
        | none => st.cmtSeen
      muSeen := match H.muVal t u with
        | some m => m :: st.muSeen
        | none => st.muSeen
      failed := st.failed || badC || badM })

/-- Sampling as it is and hashing by the simulator: the oracles on which the simulator runs
the public operations of the scheme. -/
def simBase : QueryImpl (unifSpec + S.roSpec) (StateT (SimState H) ProbComp) where
  toFun
    | .inl n => StateT.lift (liftM (unifSpec.query n) : ProbComp _)
    | .inr t => simHash H t

/-- An answer written into the table. The flag is raised when the input was there (the paper's
Games 2 and 3). -/
def writeAt (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) : SimState H :=
  { st with
    tab := st.tab.cacheQuery t u
    asked := t :: st.asked
    failed := st.failed || (st.tab t).isSome }

/-- The commitments of party `j` under the hash `cmt`, looked up among the inputs asked. -/
def findVec (st : SimState H) (tr : B64) (j : Party) (cmt : B32) : Option (Slot S → S.Rk) :=
  st.asked.findSome? fun t =>
    match H.cmtOf t, st.tab t with
    | some (tr', j', w), some u =>
      if tr' = tr ∧ j' = j ∧ H.cmtVal t u = some cmt then some w else none
    | _, _ => none

/-- The first message of an attempt: 32 uniform bytes. The flag is raised when they repeat a
commitment hash already seen. -/
def freshCmt : StateT (SimState H) ProbComp B32 := fun st => do
  let c ← ($ᵗ B32 : ProbComp B32)
  pure (c, { st with cmtSeen := c :: st.cmtSeen, failed := st.failed || decide (c ∈ st.cmtSeen) })

variable (F : RejShape S) (coin : ProbComp Bool)

/-- What the simulator draws for one slot: a challenge seed, a response of the ideal sampler,
and a uniform vector, which is used only when the slot is refused. -/
def slotDraw : ProbComp (H.Seed × Option S.Mask × S.Rk) := do
  let seed ← ($ᵗ H.Seed : ProbComp H.Seed)
  let z ← idealRej S.sampleTarget coin
  let u ← ($ᵗ S.Rk : ProbComp S.Rk)
  pure (seed, z, u)

/-- **The signing queries answered by a simulator that draws its slots by `D`** (`Sim/Plan.md`,
section 4). `D s` gives, for the slot `s`, a challenge seed, a full response or nothing, and a
vector for the case of nothing. It is a parameter so that the simulator, which draws every
slot by `slotDraw`, and the signers of the games before it in the sequence, which draw with
the piece, are one program at several values of `D` (`Sim/Plan.md`, section 5, G6 to G9).
The draw may differ from slot to slot: the hybrid of G8 changes one slot at a time. -/
def simSignD (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) :
    QueryImpl (signSpec S) (StateT (SimState H) ProbComp) where
  toFun
    | .start sid msg ctx => fun st =>
      match st.sess sid with
      | some _ => pure (none, st)
      | none => do
        let (c, st1) ← (freshCmt H).run st
        pure (some c, { st1 with
          sess := Function.update st1.sess sid (some ⟨msg, ctx, 1, .committed c⟩) })
    | .next sid => fun st =>
      match st.sess sid with
      | none => pure (none, st)
      | some sess =>
        if sess.attempt < S.maxAttempts then do
          let (c, st1) ← (freshCmt H).run st
          pure (some c, { st1 with
            sess := Function.update st1.sess sid
              (some { sess with attempt := sess.attempt + 1, phase := .committed c }) })
        else
          pure (none, { st with
            sess := Function.update st.sess sid (some { sess with phase := .closed }) })
    | .round2 sid cmt => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .committed own⟩ =>
        let cmts := Function.update cmt k.h own
        let st0 : SimState H :=
          { st with cmtSeen := cmts (k.h + 1) :: cmts (k.h + 2) :: st.cmtSeen }
        match findVec H st k.tr (k.h + 1) (cmts (k.h + 1)),
            findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) with
        | some w1, some w2 => do
          let d ← finMapM S.slots D
          let ownW : Slot S → S.Rk := fun s =>
            match (d s).2.1 with
            | some z => S.commit k.rho z - F.mulc (H.ball (d s).1) k.th
            | none => (d s).2.2
          let ws : Party → Slot S → S.Rk :=
            Function.update (Function.update (fun _ => ownW) (k.h + 1) w1) (k.h + 2) w2
          let r ← ($ᵗ H.Rest : ProbComp H.Rest)
          let st1 := writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own r) st0
          let (a, st2) ← (simHash H (H.muIn k.tr msg ctx)).run st1
          let mu := H.muRead k.tr msg ctx a
          let st3 := (List.finRange S.slots).foldl (fun acc s =>
            writeAt H (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
              (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (d s).1) acc) st2
          pure (some ownW, { st3 with
            sess := Function.update st3.sess sid
              (some ⟨msg, ctx, n, .revealed cmts (some ws) ownW (fun s => (d s).2.1)⟩) })
        | _, _ => do
          let m ← finMapM S.slots (fun _ => S.sampleMask)
          let ownW : Slot S → S.Rk := fun s => S.commit k.rho (m s)
          let r ← ($ᵗ H.Rest : ProbComp H.Rest)
          let st1 := writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own r) st0
          pure (some ownW, { st1 with
            sess := Function.update st1.sess sid
              (some ⟨msg, ctx, n, .revealed cmts none ownW (fun _ => none)⟩) })
      | _, _ => pure (none, st)
    | .round3 sid w => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .revealed cmts found ownW z⟩ => do
        let w' := Function.update w k.h ownW
        let (ok, st1) ← (simulateQ (simBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (w' j)
          return decide (cmts j = hsh))).run st
        if ok then
          match found with
          | some ws =>
            if w' = ws then
              let zs : Slot S → Option S.Resp := fun s => (z s).map F.out
              pure (some zs, { st1 with
                sess := Function.update st1.sess sid (some ⟨msg, ctx, n, .responded w' zs⟩) })
            else
              pure (none, { st1 with
                failed := true
                sess := Function.update st1.sess sid (some ⟨msg, ctx, n, .closed⟩) })
          | none =>
            pure (none, { st1 with
              failed := true
              sess := Function.update st1.sess sid (some ⟨msg, ctx, n, .closed⟩) })
        else
          pure (none, { st1 with
            sess := Function.update st1.sess sid (some ⟨msg, ctx, n, .closed⟩) })
      | _, _ => pure (none, st)
    | .finish sid z => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ => do
        let (sig, st1) ← (simulateQ (simBase H)
          (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run st
        pure (sig, { st1 with
          sess := Function.update st1.sess sid (some ⟨msg, ctx, n, .closed⟩) })
      | _, _ => pure (none, st)

/-- **The signing queries answered by the simulator** (`Sim/Plan.md`, section 4): the slots
are drawn by `slotDraw`, without the piece. -/
def simSign : QueryImpl (signSpec S) (StateT (SimState H) ProbComp) :=
  simSignD H F (fun _ => slotDraw H coin)

/-- **The simulator.** Its setup records what it is told: the honest party, the matrix seed, the
honest partial public key and the public key, with the value `tr` of the public key. -/
def paperSim : SignSimulator S where
  St := SimState H
  init := SimState.init H
  ro := ⟨fun t => simHash H t⟩
  setup := fun h rho th pk => fun st =>
    pure ((), { st with key := some ⟨h, rho, th, S.trOf pk, pk⟩ })
  sign := simSign H F coin
  failed := fun st => st.failed

/-- The oracles of the simulated game are those on which the simulator runs the public
operations of the scheme. -/
theorem paperSim_base : (paperSim H F coin).base = simBase H := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- **A hash query at an input the table holds is answered from the table**, and changes
nothing: the simulator never draws an answer twice. -/
theorem simHash_of_some (t : S.ιRO) (st : SimState H) (u : S.roSpec.Range t)
    (h : st.tab t = some u) : (simHash H t).run st = pure (u, st) := by
  change (match st.tab t with
    | some u => pure (u, st)
    | none => _) = _
  rw [h]

end Group101Proof
