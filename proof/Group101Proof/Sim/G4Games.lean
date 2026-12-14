import Group101Proof.Sim.G3Pairs

/-!
# The game G4: the seed of each slot is drawn at round 2 and written at the challenge input

`Sim/Plan.md`, section 5, game G4 (the paper's Appendix G, Game 3, with its Figure 16). In
the game G3 the challenge of a slot is asked of the oracle at `round3`: the message hash at
the input of the message, then the challenge hash at the input made of its value and of the
high part of the sum of the three vectors. In the game G4 the signer of G3 is changed at one
query: at a `round2` that is answered and at which the vectors of the two other parties are
found,

* a seed is drawn for every slot, before anything else;
* the step of G3 is made (the masks, the rest, the answer written at the input of the
  commitments, the two hashes noted, the vectors looked up);
* the message hash is asked, by the hash query of G3 (`hash3`);
* for every slot the seed is written, as an answer, at the input of the challenge hash made
  of the value of the message hash and of the high part of the sum of the three vectors
  found; the flag `seedBad` is raised when the table held that input.

Every other query is the query of G3, `round3` included: where it answers, its challenge
reads the answer of the message hash and then the seed written, both from the table.

The message hash asked at `round2` is asked by `hash3`, so where its input is an input of
the commitment hash and the table did not hold it, the 32-byte value of the fresh answer is
put on the list `seen` and the flag `hit` is raised when it was there. That is the list and
the flag of G3 that the early value belongs to: the game the sequence must reach (`g5Run`)
asks the message hash at `round2` by the hash query of the simulator, which counts the value
among the commitment hashes seen and gives the run up when it repeats one, and the list
`seen` and the flag `hit` of G3 are that list and that part of the flag.

This file gives the game:

* `G3St.flag4`: the flag of G4: the flag of G3, or `seedBad`;
* `G3St.writeSeed`, `writeSeeds`: an answer written at an input of the challenge hash, and
  the seeds of the slots of an attempt written;
* `seedStep`: what G4 adds to the `round2` step of G3;
* `sign4`, `sim4`, `game4`, `g4Run`: the signing queries, the signer of the simulated game
  and the game. `g4Run` is the run of the adversary against `simRunImpl (sim4 H piece)` on
  the state `G3St`;
* `sign4_of_not_round2`, `sign4_round2`, `seedStep_none`, `seedStep_lost`, `sim4_base`,
  `sim4_run_inl`, `sim4_run_inr`, `tail4`, `game4_eq`: what the definitions unfold to;
* `G3St.writeSeed_frame`, `writeSeeds_frame`, `seedStep_frame`: what the writes of the seeds
  and the added step leave of a state of G3: the sessions, the key, what is kept, the
  vectors found, the flag of G2, the flag `late`; a raised flag `hit` or `seedBad` stays
  raised.

Nothing here compares two games, and nothing bounds a probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- **The flag of the game G4**: the flag of G3, or a seed written at an input the table
held. -/
def G3St.flag4 (y : G3St H) : Bool := y.flag || y.seedBad

/-- **An answer written at an input of the challenge hash**, in a state of G3: it is written
into the table and the input is put on the list of the inputs asked; the flag `seedBad` is
raised when the table held the input. -/
def G3St.writeSeed (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : G3St H :=
  { y with
    g := { y.g with st := writeAt H t u y.g.st }
    seedBad := y.seedBad || (y.g.st.tab t).isSome }

variable (H)

/-- **The seeds of the slots of an attempt written**: for each slot, in order, the seed is
written at the input of the challenge hash made of the value `mu` of the message hash and of
the high part of the sum of the three vectors `ws` of the slot. Two slots with one input
raise the flag at the second. -/
def writeSeeds (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) : G3St H :=
  (List.finRange S.slots).foldl (fun acc s =>
    acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
      (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y

/-- **What the game G4 adds to the `round2` step of G3**, for the seeds drawn, from the
answer `o` and the state `y` that the step of G3 gave. Where the step answered and the
vectors of the two other parties were found: the message hash of the session is asked by
`hash3`, and the seeds are written. Elsewhere nothing is done. -/
def seedStep (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    ProbComp (G3St H) :=
  match o, y.g.st.key, y.g.st.sess sid, y.found sid with
  | some _, some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩, some ws =>
    (hash3 H (H.muIn k.tr msg ctx)).run y >>= fun a =>
      pure (writeSeeds H (H.muRead k.tr msg ctx a.1) ws seed a.2)
  | _, _, _, _ => pure y

/-- **The signing queries of the game G4.** A `round2` draws a seed for every slot first,
makes the step of G3, and then `seedStep`. Every other query is the query of G3. -/
def sign4 (p : S.Piece) :
    (q : SignQuery S) → G3St H → ProbComp ((signSpec S).Range q × G3St H)
  | .round2 sid cmt => fun y =>
    finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
      sign3 H true p (.round2 sid cmt) y >>= fun r =>
        seedStep H seed sid r.1 r.2 >>= fun y' => pure (r.1, y')
  | .start sid msg ctx => fun y => sign3 H true p (.start sid msg ctx) y
  | .next sid => fun y => sign3 H true p (.next sid) y
  | .round3 sid w => fun y => sign3 H true p (.round3 sid w) y
  | .finish sid z => fun y => sign3 H true p (.finish sid z) y

/-- **The signer of the game G4**, with the piece. It answers the hash queries by `hash3`
and the signing queries by `sign4`, is told the key by its setup, and its flag is
`G3St.flag4`. It is marked reducible so that its state is seen to be `G3St`. -/
@[reducible] def sim4 (p : S.Piece) : SignSimulator S where
  St := G3St H
  init := G3St.init H
  ro := ⟨hash3 H⟩
  setup := fun h rho th pk => fun y => pure ((), y.setKey ⟨h, rho, th, S.trOf pk, pk⟩)
  sign := ⟨fun q => sign4 H p q⟩
  failed := fun y => y.flag4

/-- **The game G4 as one run**: the first stage and the verification run on the oracles
`base3`, the second stage against the one handler `simRunImpl` of the signer `sim4`. It
gives whether the output verifies on a pair for which no session was started, and the last
state, of which the flag `G3St.flag4` is read. -/
def game4 (A : IdealAdversary S) : ProbComp (Bool × G3St H) := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (base3 H) (A.choose rho)).run (G3St.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim4 H piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, th, S.trOf pk, pk⟩)
  let v ← (simulateQ (base3 H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- **The game G4** (`Sim/Plan.md`, G4; the paper's Game 3): the run of the adversary
against `simRunImpl (sim4 H piece)`. Its flag is `G3St.flag4` of the last state. -/
def g4Run (A : IdealAdversary S) : ProbComp (Bool × G3St H) := game4 H A

/-! ## What the definitions unfold to -/

/-- A query that is no `round2` is answered in G4 as in G3. -/
theorem sign4_of_not_round2 (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (hq : ∀ sid cmt, q ≠ .round2 sid cmt) : sign4 H p q y = sign3 H true p q y := by
  cases q with
  | round2 sid cmt => exact absurd rfl (hq sid cmt)
  | start sid msg ctx => rfl
  | next sid => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- A `round2` query of G4, written out. -/
theorem sign4_round2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) :
    sign4 H p (.round2 sid cmt) y =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        sign3 H true p (.round2 sid cmt) y >>= fun r =>
          seedStep H seed sid r.1 r.2 >>= fun y' => pure (r.1, y') := rfl

/-- Where the `round2` step of G3 did not answer, G4 adds nothing. -/
theorem seedStep_none (seed : Slot S → H.Seed) (sid : B32) (y : G3St H) :
    seedStep H seed sid none y = pure y := rfl

/-- Where the vectors of the two other parties were not found, G4 adds nothing. -/
theorem seedStep_lost (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (hf : y.found sid = none) : seedStep H seed sid o y = pure y := by
  unfold seedStep
  split
  · rename_i h
    rw [hf] at h
    cases h
  · rfl

/-- Where the step of G3 answered, the session has revealed and the vectors were found, G4
asks the message hash and writes the seeds. -/
theorem seedStep_found (seed : Slot S → H.Seed) (sid : B32) (ownW : Slot S → S.Rk) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (ws : Party → Slot S → S.Rk) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hf : y.found sid = some ws) :
    seedStep H seed sid (some ownW) y =
      (hash3 H (H.muIn k.tr msg ctx)).run y >>= fun a =>
        pure (writeSeeds H (H.muRead k.tr msg ctx a.1) ws seed a.2) := by
  unfold seedStep
  rw [hk, hs, hf]

/-- The oracles of the signer `sim4` are `base3`. -/
theorem sim4_base (p : S.Piece) : (sim4 H p).base = base3 H := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- A sampling or hash query of the adversary against the signer `sim4`, written out. -/
theorem sim4_run_inl (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : SimTrack S × G3St H) :
    (simRunImpl (sim4 H p) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × G3St H => (a.1, (s.1, a.2))) <$>
        (base3 H t).run s.2 := by
  change flatSt <$> (((sim4 H p).base t).run s.2 >>= fun a =>
    pure ((a.1, s.1), a.2)) = _
  rw [sim4_base, map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A signing query of the adversary against the signer `sim4`, written out. -/
theorem sim4_run_inr (p : S.Piece) (q : SignQuery S) (s : SimTrack S × G3St H) :
    (simRunImpl (sim4 H p) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × G3St H => (a.1, (s.1.after q, a.2))) <$>
        sign4 H p q s.2 := by
  change flatSt <$> (sign4 H p q s.2 >>= fun a => pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- What follows the first stage in the game G4, from its outcome `z`. -/
def tail4 (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × G3St H) :
    ProbComp (Bool × G3St H) :=
  S.dealerPiece >>= fun piece =>
    (simulateQ (simRunImpl (sim4 H piece))
        (A.main z.1.2 (S.partialKey rho piece)
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
      (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) >>= fun y =>
    (simulateQ (base3 H)
        (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
    pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- The game G4 is its first stage followed by `tail4`. -/
theorem game4_eq (A : IdealAdversary S) :
    game4 H A = (($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (simulateQ (base3 H) (A.choose rho)).run (G3St.init H) >>= fun z =>
        tail4 H A rho z) := rfl

/-! ## What the writes of the seeds leave -/

variable {H}

/-- **What a seed written leaves of a state of G3**: the sessions, the key, what is kept, the
answers kept, the flag of G2, the list `seen`, the vectors found and the flags `hit` and
`late` stay; a raised flag `seedBad` stays raised; the table holds the input afterwards and
loses no other answer; the list of the inputs asked has one input more. -/
theorem G3St.writeSeed_frame (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (y.writeSeed t u).g.kept = y.g.kept ∧ (y.writeSeed t u).g.pend = y.g.pend ∧
      (y.writeSeed t u).g.bad = y.g.bad ∧ (y.writeSeed t u).g.st.key = y.g.st.key ∧
      (y.writeSeed t u).g.st.sess = y.g.st.sess ∧ (y.writeSeed t u).seen = y.seen ∧
      (y.writeSeed t u).found = y.found ∧ (y.writeSeed t u).hit = y.hit ∧
      (y.writeSeed t u).late = y.late ∧
      (y.seedBad = true → (y.writeSeed t u).seedBad = true) ∧
      (y.writeSeed t u).g.st.tab t = some u ∧
      (∀ t', t' ≠ t → (y.writeSeed t u).g.st.tab t' = y.g.st.tab t') ∧
      (y.writeSeed t u).g.st.asked = t :: y.g.st.asked := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_, ?_, fun t' ht' => ?_, rfl⟩
  · change (y.seedBad || (y.g.st.tab t).isSome) = true
    rw [h]
    rfl
  · exact QueryCache.cacheQuery_self _ _ _
  · exact QueryCache.cacheQuery_of_ne _ _ ht'

/-- A seed written keeps every input of the table on the list of the inputs asked. -/
theorem G3St.writeSeed_listed (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t)
    (h : Listed H y.g.st) : Listed H (y.writeSeed t u).g.st :=
  (writeAt_listed H t u y.g.st h).1

variable (H)

/-- **What the seeds written leave of a state of G3**: the sessions, the key, what is kept,
the answers kept, the flag of G2, the list `seen`, the vectors found and the flags `hit` and
`late` stay; a raised flag `seedBad` stays raised; every input of the table stays on the
list of the inputs asked; and the list of the inputs asked has one input more for each
slot. -/
theorem writeSeeds_frame (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) :
    (writeSeeds H mu ws seed y).g.kept = y.g.kept ∧
      (writeSeeds H mu ws seed y).g.pend = y.g.pend ∧
      (writeSeeds H mu ws seed y).g.bad = y.g.bad ∧
      (writeSeeds H mu ws seed y).g.st.key = y.g.st.key ∧
      (writeSeeds H mu ws seed y).g.st.sess = y.g.st.sess ∧
      (writeSeeds H mu ws seed y).seen = y.seen ∧
      (writeSeeds H mu ws seed y).found = y.found ∧
      (writeSeeds H mu ws seed y).hit = y.hit ∧
      (writeSeeds H mu ws seed y).late = y.late ∧
      (y.seedBad = true → (writeSeeds H mu ws seed y).seedBad = true) ∧
      (Listed H y.g.st → Listed H (writeSeeds H mu ws seed y).g.st) ∧
      (writeSeeds H mu ws seed y).g.st.asked.length = y.g.st.asked.length + S.slots := by
  unfold writeSeeds
  have key : ∀ (l : List (Slot S)) (y : G3St H),
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.kept = y.g.kept ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.pend = y.g.pend ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.bad = y.g.bad ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st.key =
            y.g.st.key ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st.sess =
            y.g.st.sess ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).seen = y.seen ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).found = y.found ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).hit = y.hit ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).late = y.late ∧
      (y.seedBad = true → (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).seedBad = true) ∧
      (Listed H y.g.st → Listed H (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st) ∧
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st.asked.length =
            y.g.st.asked.length + l.length := by
    intro l
    induction l with
    | nil => exact fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    | cons s l ih =>
      intro y
      rw [List.foldl_cons]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
        ih (y.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s)))
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, -, -, b13⟩ :=
        y.writeSeed_frame (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))
      refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
        a7.trans b7, a8.trans b8, a9.trans b9, fun h => a10 (b10 h),
        fun h => a11 (y.writeSeed_listed _ _ h), ?_⟩
      rw [a12, b13, List.length_cons, List.length_cons]
      omega
  have h := key (List.finRange S.slots) y
  rw [List.length_finRange] at h
  exact h

/-- **What G4 adds at a `round2` leaves, of a state of G3**: the sessions, the key, what is
kept, the answers kept, the flag of G2, the vectors found and the flag `late`; a raised flag
`hit` or `seedBad` stays raised; the list `seen` only grows; and every input of the table
stays on the list of the inputs asked. -/
theorem seedStep_frame (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y y' : G3St H) (hy : y' ∈ support (seedStep H seed sid o y)) :
    y'.g.kept = y.g.kept ∧ y'.g.pend = y.g.pend ∧ y'.g.bad = y.g.bad ∧
      y'.g.st.key = y.g.st.key ∧ y'.g.st.sess = y.g.st.sess ∧ y'.found = y.found ∧
      y'.late = y.late ∧ (y.hit = true → y'.hit = true) ∧
      (y.seedBad = true → y'.seedBad = true) ∧ y.seen <:+ y'.seen ∧
      (Listed H y.g.st → Listed H y'.g.st) := by
  unfold seedStep at hy
  split at hy
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [mem_pure_eq hy]
    have b := hash3_base3 H _ y a ha
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
      writeSeeds_frame H (H.muRead k.tr msg ctx a.1) ws seed a.2
    have hsb : y.seedBad = true → a.2.seedBad = true := fun h => by
      rcases hash3_cases H _ y a ha with ⟨-, e⟩ | ⟨-, e⟩
      · rw [e]
        exact h
      · rw [e]
        unfold fresh3
        rcases H.cmtVal (H.muIn k.tr msg ctx) a.1 with _ | v
        · exact h
        · exact h
    exact ⟨c1.trans b.kept, c2.trans b.pend, c3.trans b.bad, c4.trans b.key, c5.trans b.sess,
      c7.trans b.found, c9.trans b.late, fun h => c8.trans (b.hit h), fun h => c10 (hsb h),
      by rw [c6]; exact b.seen, fun h => c11 (b.listed h)⟩
  · rw [mem_pure_eq hy]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, List.suffix_refl _, id⟩

end Group101Proof
