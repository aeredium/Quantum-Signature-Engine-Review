import Group101Proof.Sim.G2Uniform

/-!
# The game G3: the vectors of the two other parties are looked up, not taken

`Sim/Plan.md`, section 5, game G3 (the paper's Appendix G, Game 4). In the game G2 the honest
signer answers `round3` with the vectors that the two other parties send, once the three
commitment hashes open. In the game G3 it looks the vectors of the two other parties up at
`round2`, in the table, under the hashes they gave (`findVec` of the simulator), and at
`round3` it answers only where the vectors sent are the vectors found. The game is lost when
the flag is raised:

* a fresh commitment hash, drawn as an answer of the oracle or as the first message of an
  attempt, repeats a 32-byte value already seen: an earlier answer, an earlier first message,
  or a hash that the adversary gave at a `round2`;
* the three hashes open at `round3` with vectors that are not the ones found at `round2`, or
  with none found;
* the answer written at `round2` meets an input the table holds (the flag of G2).

This file gives the state and the signer:

* `G3St`: the state of G2 (`G2St`), the list `seen` of the 32-byte values seen, the vectors
  found at the `round2` of each session, and the flags. Two flags are for the games after G3
  and are raised by no step here;
* `hash3`, `base3`: a hash query: the hash query of G2, with a fresh 32-byte value put on the
  list `seen` and the flag `hit` raised when it was there;
* `sign3`: the signing queries. `start`, `next` and `round2` are the steps of G2 with what is
  noted beside; `round3` is the check of the three hashes, then the comparison with the
  vectors found, then the slots;
* `sim3`, `game3`: the signer of the simulated game and the game. `g3Run` is the game G3;
  `g3xRun` is the same game in which `round3` still answers where the vectors sent are not
  the vectors found (the flag is raised all the same), which is the game G2 with more written
  down beside its state.

Nothing is proven here but what the definitions unfold to.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **The state of the game G3.** -/
structure G3St (H : HashShape S) where
  /-- The state of the game G2. Its flag `bad` is the flag of G2: the answer written at a
  `round2` met an input the table held. -/
  g : G2St H
  /-- The 32-byte values seen, the latest first: those read off the fresh answers of the
  oracle, the first messages of the attempts, and the two hashes given at each `round2`. -/
  seen : List B32
  /-- The vectors of the three parties as found at the last `round2` of each session, when
  those of the two other parties were both found under their hashes. -/
  found : B32 → Option (Party → Slot S → S.Rk)
  /-- A fresh 32-byte value was on the list `seen`. -/
  hit : Bool
  /-- The three hashes opened at a `round3` with vectors that were not the ones found. -/
  late : Bool
  /-- For the game after G3 that writes the challenge seeds: a seed was written at an input
  the table held. No step of G3 raises it. -/
  seedBad : Bool
  /-- For the game after that: a fresh value of the message hash was drawn twice. No step of
  G3 raises it. -/
  muBad : Bool

variable (H : HashShape S)

/-- Nothing asked, nothing seen, the flags down. -/
def G3St.init : G3St H := ⟨G2St.init H, [], fun _ => none, false, false, false, false⟩

variable {H}

/-- **The flag of the game G3**: the flag of G2, a repeated 32-byte value, or hashes opened
with vectors that were not the ones found. -/
def G3St.flag (y : G3St H) : Bool := y.g.bad || y.hit || y.late

/-- The session `sid` set to `v`. -/
def G3St.setSess (y : G3St H) (sid : B32) (v : Option (SimSess S)) : G3St H :=
  { y with g := y.g.setSess sid v }

/-- The key told to the signer. -/
def G3St.setKey (y : G3St H) (k : SimKey S) : G3St H := { y with g := y.g.setKey k }

/-- **A 32-byte value noted**, with the state of G2 after the step: the value is put on the
list `seen`, and the flag `hit` is raised when it was there. Without a value only the state
of G2 changes. -/
def G3St.see (y : G3St H) (o : Option B32) (g' : G2St H) : G3St H :=
  match o with
  | some v => { y with g := g', seen := v :: y.seen, hit := y.hit || decide (v ∈ y.seen) }
  | none => { y with g := g' }

/-- The state with the flag of G2 of an earlier state kept. -/
def G3St.keep (y y' : G3St H) : G3St H :=
  { y' with g := { y'.g with bad := y.g.bad || y'.g.bad } }

/-- The flag `late` raised unless `ok`. -/
def G3St.mark (y : G3St H) (ok : Bool) : G3St H := { y with late := y.late || !ok }

variable (H)

/-- The 32-byte value of a fresh answer: the value read off the answer `u` at the input `t`,
when the table did not hold `t`. -/
def newVal (st : SimState H) (t : S.ιRO) (u : S.roSpec.Range t) : Option B32 :=
  if (st.tab t).isSome = true then none else H.cmtVal t u

/-- **A hash query in the game G3**: the hash query of G2, and the 32-byte value of a fresh
answer noted. -/
def hash3 (t : S.ιRO) : StateT (G3St H) ProbComp (S.roSpec.Range t) := fun y =>
  (fun r : S.roSpec.Range t × G2St H => (r.1, y.see (newVal H y.g.st t r.1) r.2)) <$>
    (hashPlain H t).run y.g

/-- Sampling as it is and hashing by `hash3`: the oracles on which the signer of G3 runs the
public operations of the scheme. -/
def base3 : QueryImpl (unifSpec + S.roSpec) (StateT (G3St H) ProbComp) where
  toFun
    | .inl n => StateT.lift (liftM (unifSpec.query n) : ProbComp _)
    | .inr t => hash3 H t

/-- **The vectors of the three parties as looked up at `round2`**: those of the two other
parties under the hashes they gave, by `findVec` on the table, with the honest party's own.
Nothing when one of the two is not found. -/
def lookup (st : SimState H) (k : SimKey S) (cmts : Party → B32) (ownW : Slot S → S.Rk) :
    Option (Party → Slot S → S.Rk) :=
  match findVec H st k.tr (k.h + 1) (cmts (k.h + 1)),
      findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) with
  | some w1, some w2 =>
    some (Function.update (Function.update (fun _ => ownW) (k.h + 1) w1) (k.h + 2) w2)
  | _, _ => none

variable {H}

/-- **What is noted at a `round2` that is answered**, with the state of G2 after the step:
the two hashes given are put on the list `seen`, and the vectors looked up in the table as it
was before the step are kept for the session. -/
def G3St.reveal (y : G3St H) (sid : B32) (cmt : Party → B32) (o : Option (Slot S → S.Rk))
    (g' : G2St H) : G3St H :=
  match o, y.g.st.key, y.g.st.sess sid with
  | some ownW, some k, some ⟨_, _, _, .committed c⟩ =>
    { y with
      g := g'
      seen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) ::
        y.seen
      found := Function.update y.found sid
        (lookup H y.g.st k (Function.update cmt k.h c) ownW) }
  | _, _, _ => { y with g := g' }

variable (H)

/-- **A signing query of the game G2**, as its signer answers it on the state `G2St`. -/
def signG (p : S.Piece) (q : SignQuery S) (x : G2St H) :
    ProbComp ((signSpec S).Range q × G2St H) :=
  (keepBad (signWith (baseOf H (hashPlain H)) (openLazy H) (revealLazy H) p q)).run x

variable {H}

/-- Whether the vectors `w` are the vectors found. -/
def agrees (fd : Option (Party → Slot S → S.Rk)) (w : Party → Slot S → S.Rk) : Bool :=
  match fd with
  | some ws => decide (w = ws)
  | none => false

/-- The vectors the signer answers with: in the game G3 the vectors found, and the vectors
sent where the game still answers with them. -/
def useVec (strict : Bool) (fd : Option (Party → Slot S → S.Rk))
    (w : Party → Slot S → S.Rk) : Party → Slot S → S.Rk :=
  if strict = true then
    match fd with
    | some ws => ws
    | none => w
  else w

/-- Where the game answers, the vectors it answers with are the vectors sent. -/
theorem useVec_eq (strict : Bool) (fd : Option (Party → Slot S → S.Rk))
    (w : Party → Slot S → S.Rk) (h : (strict && !agrees fd w) = false) :
    useVec strict fd w = w := by
  unfold useVec
  cases strict
  · rfl
  · rw [ite_eq_left rfl]
    rcases fd with _ | ws
    · cases h
    · change (true && !decide (w = ws)) = false at h
      by_cases e : w = ws
      · exact e.symm
      · rw [decide_eq_false e] at h
        cases h

variable (S) in
/-- **The slots of signing round 3**, after the check of the commitments: in each slot the
challenge, then the response. -/
def signSlots (key : SigningKey S) (msg : S.Msg) (ctx : S.Ctx) (mask : Slot S → S.Mask)
    (w : Party → Slot S → S.Rk) : SchemeComp S (Slot S → Option S.Resp) :=
  finMapM S.slots fun s => do
    let c ← S.challenge key.tr msg ctx (w 0 s + w 1 s + w 2 s)
    (liftM (S.respond c key.piece (mask s)) : SchemeComp S (Option S.Resp))

/-- Signing round 3 is the check of the commitments followed by the slots. -/
theorem signRound3_eq (key : SigningKey S) (msg : S.Msg) (ctx : S.Ctx)
    (mask : Slot S → S.Mask) (cmt : Party → B32) (w : Party → Slot S → S.Rk) :
    signRound3 S key msg ctx mask cmt w =
      commitmentsOpen S key cmt w >>= fun b =>
        if b = true then signSlots S key msg ctx mask w >>= fun z => pure (some z)
        else pure none := rfl

variable (H)

/-- **The signing queries of the game G3** (`strict = true`), and of the same game in which
`round3` still answers with the vectors sent (`strict = false`).

`start`, `next`: the step of G2, and the first message noted as a 32-byte value seen.
`round2`: the step of G2, the two hashes given noted, and the vectors looked up.
`round3`: the three hashes are checked on the oracles `base3`. If they open and the vectors
sent are not the vectors found, the flag `late` is raised, and the game G3 refuses and closes
the attempt. Otherwise the slots are answered with the vectors found, the piece and the masks
kept, as in G2.
`finish`: as in G2, on the oracles `base3`. -/
def sign3 (strict : Bool) (p : S.Piece) :
    (q : SignQuery S) → G3St H → ProbComp ((signSpec S).Range q × G3St H)
  | .start sid msg ctx => fun y =>
    (fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) y.g
  | .next sid => fun y =>
    (fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$> signG H p (.next sid) y.g
  | .round2 sid cmt => fun y =>
    (fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
      signG H p (.round2 sid cmt) y.g
  | .round3 sid w => fun y =>
    match y.g.st.key, y.g.st.sess sid, y.g.kept sid with
    | some k, some ⟨msg, ctx, n, .revealed cmts _ _ _⟩, some r1 =>
      (simulateQ (base3 H) (commitmentsOpen S (keyOf k p) cmts
          (Function.update w k.h r1.w))).run y >>= fun r =>
        if r.1 = true then
          if (strict && !agrees (y.found sid) (Function.update w k.h r1.w)) = true then
            pure (none, y.keep (((r.2.mark false).setSess sid (some ⟨msg, ctx, n, .closed⟩))))
          else
            (simulateQ (base3 H) (signSlots S (keyOf k p) msg ctx r1.mask
                (useVec strict (y.found sid) (Function.update w k.h r1.w)))).run
              (r.2.mark (agrees (y.found sid) (Function.update w k.h r1.w))) >>= fun z =>
            pure (some z.1, y.keep (z.2.setSess sid (some ⟨msg, ctx, n,
              .responded (useVec strict (y.found sid) (Function.update w k.h r1.w)) z.1⟩)))
        else
          pure (none, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
    | _, _, _ => pure (none, y.keep y)
  | .finish sid z => fun y =>
    match y.g.st.key, y.g.st.sess sid with
    | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ =>
      (simulateQ (base3 H) (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run y >>=
        fun r => pure (r.1, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
    | _, _ => pure (none, y.keep y)

/-- **The signer of the game G3** (`strict = true`), with the piece. It answers the hash
queries by `hash3` and the signing queries by `sign3`, is told the key by its setup, and its
flag is `G3St.flag`. It is marked reducible so that its state is seen to be `G3St`. -/
@[reducible] def sim3 (strict : Bool) (p : S.Piece) : SignSimulator S where
  St := G3St H
  init := G3St.init H
  ro := ⟨hash3 H⟩
  setup := fun h rho th pk => fun y => pure ((), y.setKey ⟨h, rho, th, S.trOf pk, pk⟩)
  sign := ⟨fun q => sign3 H strict p q⟩
  failed := fun y => y.flag

/-- **A game on the state `G3St`**, as one run: the first stage and the verification run on
the oracles `base3`, the second stage against the one handler `simRunImpl` of the signer
`sim3`. It gives whether the output verifies on a pair for which no session was started, and
the last state, of which the flag is read. -/
def game3 (strict : Bool) (A : IdealAdversary S) : ProbComp (Bool × G3St H) := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (base3 H) (A.choose rho)).run (G3St.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim3 H strict piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, th, S.trOf pk, pk⟩)
  let v ← (simulateQ (base3 H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- **The game G3** (`Sim/Plan.md`, G3; the paper's Game 4): the run of the adversary against
`simRunImpl (sim3 H true piece)`. Its flag is `G3St.flag` of the last state. -/
def g3Run (A : IdealAdversary S) : ProbComp (Bool × G3St H) := game3 H true A

/-- The game G3 in which `round3` still answers with the vectors sent: the run of the
adversary against `simRunImpl (sim3 H false piece)`. -/
def g3xRun (A : IdealAdversary S) : ProbComp (Bool × G3St H) := game3 H false A

/-! ## What the definitions unfold to -/

variable {H}

/-- A value noted leaves the state of G2 that it was given. -/
theorem G3St.see_g (y : G3St H) (o : Option B32) (g' : G2St H) : (y.see o g').g = g' := by
  cases o <;> rfl

/-- What is noted at a `round2` leaves the state of G2 that it was given. -/
theorem G3St.reveal_g (y : G3St H) (sid : B32) (cmt : Party → B32)
    (o : Option (Slot S → S.Rk)) (g' : G2St H) : (y.reveal sid cmt o g').g = g' := by
  unfold G3St.reveal
  split <;> rfl

variable (H)

/-- The oracles of the signer `sim3` are `base3`. -/
theorem sim3_base (strict : Bool) (p : S.Piece) : (sim3 H strict p).base = base3 H := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- A sampling or hash query of the adversary against the signer `sim3`, written out. -/
theorem sim3_run_inl (strict : Bool) (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : SimTrack S × G3St H) :
    (simRunImpl (sim3 H strict p) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × G3St H => (a.1, (s.1, a.2))) <$>
        (base3 H t).run s.2 := by
  change flatSt <$> (((sim3 H strict p).base t).run s.2 >>= fun a =>
    pure ((a.1, s.1), a.2)) = _
  rw [sim3_base, map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A signing query of the adversary against the signer `sim3`, written out. -/
theorem sim3_run_inr (strict : Bool) (p : S.Piece) (q : SignQuery S) (s : SimTrack S × G3St H) :
    (simRunImpl (sim3 H strict p) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × G3St H => (a.1, (s.1.after q, a.2))) <$>
        sign3 H strict p q s.2 := by
  change flatSt <$> (sign3 H strict p q s.2 >>= fun a => pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- What follows the first stage in a game `game3`, from its outcome `z`. -/
def tail3 (strict : Bool) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × G3St H) : ProbComp (Bool × G3St H) :=
  S.dealerPiece >>= fun piece =>
    (simulateQ (simRunImpl (sim3 H strict piece))
        (A.main z.1.2 (S.partialKey rho piece)
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
      (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) >>= fun y =>
    (simulateQ (base3 H)
        (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
    pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- A game `game3` is its first stage followed by `tail3`. -/
theorem game3_eq (strict : Bool) (A : IdealAdversary S) :
    game3 H strict A = (($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (simulateQ (base3 H) (A.choose rho)).run (G3St.init H) >>= fun z =>
        tail3 H strict A rho z) := rfl

end Group101Proof
