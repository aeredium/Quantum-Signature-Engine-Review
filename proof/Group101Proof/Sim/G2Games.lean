import Group101Proof.Sim.TableCount

/-!
# The games G2b and G2, and the honest signer beside them on one state

`Sim/Plan.md`, section 5, game G2, the route by a bad state, and section 8, goal 5. The game
G1' (`g1Run`) asks the commitment hash of the oracle when an attempt starts. The game G2 sends
32 uniform bytes and writes the answer when the vectors are revealed. Between them stands the
game G2b, which draws the masks, the 32 bytes and the rest when the attempt starts, keeps the
answer made of them, and writes it at `round2`. This file gives the three signers as programs
on one state, `G2St`:

* the state of the simulator (`SimState`), what the honest party holds after round 1 of each
  session (`Kept1`), the answers kept for the attempts that wait (`pend`, a second table), and
  the flag `bad`;
* `hash2`, `base2`: a hash query. The honest signer (`lz = true`) answers a query at the input
  of an attempt that waits with the answer kept for it; G2b (`lz = false`) draws a fresh
  answer. Both raise the flag there, and nowhere else;
* `openCmt`: the first message of an attempt. Both draw the masks. The honest signer asks the
  commitment hash of their commitments, as a query on the table and the answers kept; G2b
  draws 32 bytes and a rest. The flag is raised when the input is in the table or is the input
  of an attempt that waits;
* `revealKept`: at `round2` the answer kept is written into the table, where the table does
  not hold the input;
* `openLazy`, `revealLazy`, `hashPlain`: the game G2. Nothing but 32 bytes is drawn when an
  attempt starts; the masks and the rest are drawn at `round2`, and the flag is raised when
  the input written is in the table;
* `signWith`, `sim2`, `game2`: the signer, the signer of the simulated game and the game, for
  any of these; `simL`, `simB`, `simG` and `g1LRun`, `g2bRun`, `g2Run` are the three.

The bad state is the predicate `fun x => x.bad = true` of the state. Every step keeps a raised
flag raised, by the form of the step (`keepBad`). Nothing is proven of the games here but that.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The state of the games G2b and G2.** -/
structure G2St (H : HashShape S) where
  /-- The state of the simulator: the table, the list of the inputs asked, the key, the
  sessions. -/
  st : SimState H
  /-- What the honest party holds after round 1 of the current attempt of each session. -/
  kept : Kept1 S
  /-- The answers kept for the attempts that wait, by the input of their commitments. -/
  pend : S.roSpec.QueryCache
  /-- The flag of the bad state. -/
  bad : Bool

variable (H : HashShape S)

/-- Nothing asked, nothing kept, the flag down. -/
def G2St.init : G2St H := ⟨SimState.init H, fun _ => none, ∅, false⟩

variable {H}

/-- The session `sid` set to `v`. -/
def G2St.setSess (x : G2St H) (sid : B32) (v : Option (SimSess S)) : G2St H :=
  { x with st := { x.st with sess := Function.update x.st.sess sid v } }

/-- The key told to the signer. -/
def G2St.setKey (x : G2St H) (k : SimKey S) : G2St H :=
  { x with st := { x.st with key := some k } }

/-- **The table as the honest signer sees it**: the table, and beside it the answers kept for
the attempts that wait. -/
def tabL (x : G2St H) : S.roSpec.QueryCache := QueryCache.ofFn fun t =>
  match x.st.tab t with
  | some u => some u
  | none => x.pend t

/-- **A step that keeps a raised flag raised**, by its form. -/
def keepBad {α : Type} (m : G2St H → ProbComp (α × G2St H)) : StateT (G2St H) ProbComp α :=
  fun x => (fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> m x

/-- A step of the form `keepBad` keeps a raised flag raised. -/
theorem keepBad_mono {α : Type} (m : G2St H → ProbComp (α × G2St H)) (x : G2St H)
    (hx : x.bad = true) (z : α × G2St H) (hz : z ∈ support ((keepBad m).run x)) :
    z.2.bad = true := by
  change z ∈ support ((fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$>
    m x) at hz
  rw [support_map] at hz
  obtain ⟨r, -, rfl⟩ := hz
  change (x.bad || r.2.bad) = true
  rw [hx, Bool.true_or]

/-- From a state with the flag down a step of the form `keepBad` is the step itself. -/
theorem keepBad_of_not {α : Type} (m : G2St H → ProbComp (α × G2St H)) (x : G2St H)
    (hx : x.bad = false) : (keepBad m).run x = m x := by
  change (fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> m x = m x
  rw [hx]
  have e : (fun r : α × G2St H => (r.1, { r.2 with bad := false || r.2.bad })) = id := by
    funext r
    rcases r with ⟨a, ⟨st, kept, pend, bad⟩⟩
    rfl
  rw [e, id_map]

variable (H)

/-- **A hash query in the game of the honest signer (`lz = true`) and in G2b (`lz = false`).**
At an input the table does not hold and for which an answer is kept, the honest signer gives
the answer kept and G2b asks the table, which draws a fresh one; both raise the flag. At every
other input both ask the table. -/
def hash2 (lz : Bool) (t : S.ιRO) : StateT (G2St H) ProbComp (S.roSpec.Range t) :=
  keepBad fun x =>
    match x.st.tab t, x.pend t with
    | none, some u =>
      if lz then pure (u, { x with bad := true })
      else (fun r : S.roSpec.Range t × SimState H => (r.1, { x with st := r.2, bad := true })) <$>
        (simHash H t).run x.st
    | _, _ =>
      (fun r : S.roSpec.Range t × SimState H => (r.1, { x with st := r.2 })) <$>
        (simHash H t).run x.st

/-- **A hash query in the game G2**: the table is asked. -/
def hashPlain (t : S.ιRO) : StateT (G2St H) ProbComp (S.roSpec.Range t) :=
  keepBad fun x =>
    (fun r : S.roSpec.Range t × SimState H => (r.1, { x with st := r.2 })) <$>
      (simHash H t).run x.st

/-- Sampling as it is and hashing by `hsh`: the oracles on which a signer runs the public
operations of the scheme. -/
def baseOf (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t)) :
    QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp) where
  toFun
    | .inl n => StateT.lift (liftM (unifSpec.query n) : ProbComp _)
    | .inr t => hsh t

/-- **The first message of an attempt, for given masks**, in the game of the honest signer and
in G2b. The honest signer asks the commitment hash: where the table or the answers kept hold
the input it reads the answer there, and otherwise it draws a uniform answer and keeps it.
G2b draws 32 bytes and a rest and keeps the answer made of them. The flag is raised when the
input was in the table or among the answers kept. -/
def openAt (lz : Bool) (k : SimKey S) (sid : B32) (m : Slot S → S.Mask) (x : G2St H) :
    ProbComp (B32 × G2St H) :=
  if lz then
    match tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) with
    | some u =>
      pure (H.cmtRead k.tr k.h (fun s => S.commit k.rho (m s)) u,
        { x with
          kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s),
            H.cmtRead k.tr k.h (fun s => S.commit k.rho (m s)) u⟩)
          bad := true })
    | none => do
      let u ← ($ᵗ S.roSpec.Range (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) :
        ProbComp (S.roSpec.Range (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))))
      pure (H.cmtRead k.tr k.h (fun s => S.commit k.rho (m s)) u,
        { x with
          kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s),
            H.cmtRead k.tr k.h (fun s => S.commit k.rho (m s)) u⟩)
          pend := x.pend.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) u })
  else do
    let c ← ($ᵗ B32 : ProbComp B32)
    let u ← cmtFill H k.tr k.h (fun s => S.commit k.rho (m s)) c
    pure (c,
      { x with
        kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s), c⟩)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) u
        bad := x.bad ||
          (tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome })

/-- **The first message of an attempt**, in the game of the honest signer and in G2b: the
masks are drawn, then `openAt`. -/
def openCmt (lz : Bool) (k : SimKey S) (sid : B32) (x : G2St H) : ProbComp (B32 × G2St H) :=
  finMapM S.slots (fun _ => S.sampleMask) >>= fun m => openAt H lz k sid m x

/-- **The answer kept at an input written into the table**, where the table does not hold the
input and an answer is kept for it. Elsewhere nothing is written. -/
def writeKept (t : S.ιRO) (x : G2St H) : G2St H :=
  match x.st.tab t, x.pend t with
  | none, some u => { x with st := writeAt H t u x.st }
  | _, _ => x

/-- **The vectors revealed**, in the game of the honest signer and in G2b: they are the
commitments kept, and the answer kept at their input is written into the table
(`writeKept`). Nothing is written when the table holds the input or no answer is kept for it;
in G2b that is the case only where the flag was raised by an earlier step (the input was in
the table when the attempt started, or a hash query met it since), which this file does
not prove; `Sim/G2Inv.lean` does (`revealKept_of_inv`). -/
def revealKept (k : SimKey S) (sid : B32) (_c : B32) (x : G2St H) :
    ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H) :=
  match x.kept sid with
  | some r1 => pure (some (r1.w, r1.cmt), writeKept H (H.cmtIn k.tr k.h r1.w) x)
  | none => pure (none, x)

/-- **The first message of an attempt in the game G2**: 32 uniform bytes. Nothing else is
drawn and nothing is kept. -/
def openLazy (_k : SimKey S) (_sid : B32) (x : G2St H) : ProbComp (B32 × G2St H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun c => pure (c, x)

/-- **The vectors revealed in the game G2**: the masks are drawn, and the answer made of the
32 bytes sent and a fresh rest is written at the input of their commitments. The flag is
raised when the input was in the table. -/
def revealLazy (k : SimKey S) (sid : B32) (c : B32) (x : G2St H) :
    ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H) := do
  let m ← finMapM S.slots (fun _ => S.sampleMask)
  let u ← cmtFill H k.tr k.h (fun s => S.commit k.rho (m s)) c
  pure (some (fun s => S.commit k.rho (m s), c),
    { x with
      st := writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) u x.st
      kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s), c⟩)
      bad := x.bad || (x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome })

variable {H}

/-- **The signing queries answered on the state `G2St`**, with the oracles `B`, the first
message of an attempt by `op` and the reveal by `rv`. `round3` and `finish` are the rounds of
the statement (`signRound3`, `combineGated`) run on the oracles `B`, with the piece `p`, as in
the game G1'. -/
def signWith (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) : (q : SignQuery S) → G2St H → ProbComp ((signSpec S).Range q × G2St H)
  | .start sid msg ctx => fun x =>
    match x.st.key, x.st.sess sid with
    | some k, none =>
      op k sid x >>= fun r =>
        pure (some r.1, r.2.setSess sid (some ⟨msg, ctx, 1, .committed r.1⟩))
    | _, _ => pure (none, x)
  | .next sid => fun x =>
    match x.st.key, x.st.sess sid with
    | some k, some sess =>
      if sess.attempt < S.maxAttempts then
        op k sid x >>= fun r =>
          pure (some r.1, r.2.setSess sid
            (some { sess with attempt := sess.attempt + 1, phase := .committed r.1 }))
      else
        pure (none, x.setSess sid (some { sess with phase := .closed }))
    | _, _ => pure (none, x)
  | .round2 sid cmt => fun x =>
    match x.st.key, x.st.sess sid with
    | some k, some ⟨msg, ctx, n, .committed c⟩ =>
      rv k sid c x >>= fun r =>
        match r.1 with
        | some wc =>
          pure (some wc.1, r.2.setSess sid
            (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h wc.2) none wc.1
              (fun _ => none)⟩))
        | none => pure (none, x)
    | _, _ => pure (none, x)
  | .round3 sid w => fun x =>
    match x.st.key, x.st.sess sid, x.kept sid with
    | some k, some ⟨msg, ctx, n, .revealed cmts _ _ _⟩, some r1 =>
      (simulateQ B (signRound3 S (keyOf k p) msg ctx r1.mask cmts
          (Function.update w k.h r1.w))).run x >>= fun r =>
        pure (r.1, r.2.setSess sid (some ⟨msg, ctx, n,
          match r.1 with
          | some zs => .responded (Function.update w k.h r1.w) zs
          | none => .closed⟩))
    | _, _, _ => pure (none, x)
  | .finish sid z => fun x =>
    match x.st.key, x.st.sess sid with
    | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ =>
      (simulateQ B (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run x >>=
        fun r => pure (r.1, r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩))
    | _, _ => pure (none, x)

/-- **A signer of the simulated game on the state `G2St`**: it answers the hash queries by
`hsh` and the signing queries by `signWith` on the oracles of `hsh`. It is told the key by its
setup. Its flag is the flag of the bad state. It is marked reducible so that its state is seen
to be `G2St`. -/
@[reducible] def sim2 (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) : SignSimulator S where
  St := G2St H
  init := G2St.init H
  ro := ⟨hsh⟩
  setup := fun h rho th pk => fun x => pure ((), x.setKey ⟨h, rho, th, S.trOf pk, pk⟩)
  sign := ⟨fun q => keepBad (signWith (baseOf H hsh) op rv p q)⟩
  failed := fun x => x.bad

/-- **A game on the state `G2St`**, as one run: the first stage and the verification run on
the oracles of `hsh`, the second stage against the one handler `simRunImpl` of the signer
`sim2`. It gives whether the output verifies on a pair for which no session was started, and
the last state, of which the flag is read. -/
def game2 (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (A : IdealAdversary S) : ProbComp (Bool × G2St H) := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (baseOf H hsh) (A.choose rho)).run (G2St.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim2 hsh op rv piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, th, S.trOf pk, pk⟩)
  let v ← (simulateQ (baseOf H hsh) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

variable (H)

/-- **The honest signer on the state of G2b**: the signer of the game G1', with the answers
of the commitment hash of the attempts that wait kept beside the table. -/
@[reducible] def simL (p : S.Piece) : SignSimulator S :=
  sim2 (hash2 H true) (openCmt H true) (revealKept H) p

/-- **The signer of the game G2b.** -/
@[reducible] def simB (p : S.Piece) : SignSimulator S :=
  sim2 (hash2 H false) (openCmt H false) (revealKept H) p

/-- **The signer of the game G2.** -/
@[reducible] def simG (p : S.Piece) : SignSimulator S :=
  sim2 (hashPlain H) (openLazy H) (revealLazy H) p

/-- The game of the honest signer on the state of G2b. -/
def g1LRun (A : IdealAdversary S) : ProbComp (Bool × G2St H) :=
  game2 (hash2 H true) (openCmt H true) (revealKept H) A

/-- **The game G2b**: the run of the adversary against `simRunImpl (simB H piece)`. -/
def g2bRun (A : IdealAdversary S) : ProbComp (Bool × G2St H) :=
  game2 (hash2 H false) (openCmt H false) (revealKept H) A

/-- **The game G2**: the run of the adversary against `simRunImpl (simG H piece)`. -/
def g2Run (A : IdealAdversary S) : ProbComp (Bool × G2St H) :=
  game2 (hashPlain H) (openLazy H) (revealLazy H) A

end Group101Proof
