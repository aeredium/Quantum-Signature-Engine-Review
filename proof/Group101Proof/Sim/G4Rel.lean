import Group101Proof.Sim.G4aKept

/-!
# The relation of the game G4a and the game G4, and the game G4a with marks

`Sim/Plan.md`, section 5, game G4, goal E1. The game G4a keeps beside its table what the
game G4 puts into its table at a `round2`. This file gives the relation of a state of G4a
and a state of G4 that the two games keep while they make the same draws, the marks that
are carried beside the state of G4a for two of the events that end the agreement, and the
event of the state of G4a that stands for the two others.

* `G4Aux`: what is carried beside the state of G4a: the number of the attempts revealed
  (the `round2` queries answered), a mark for every slot of every such attempt, and a mark
  for every such attempt;
* `heldSlot`, `sideStepM`, `cmtKept`, `round2M`: the `round2` query of G4a with its marks.
  The mark of a slot is set when the input at which its seed is to be kept is held, in the
  table or among the answers kept (event (1) of the plan: the game G4 writes that seed at an
  input its table holds). The mark of the attempt is set when an answer is kept at the input
  at which the answer of the commitments is written (event (4): the game G4 writes that
  answer at an input its table holds);
* `liftAux`, `signM`, `implM`, `gameM`, `g4mRun`: the signer, the handler and the game G4a
  with marks; `sideStepM_found`, `sideStepM_else`, `round2M_proj`, `signM_proj`, `implM_proj`, `g4m_proj`: seen without the marks it is the
  game G4a;
* `ValClash`: the event of a state of G4a for the events (2) and (3) of the plan: an answer
  kept carries a 32-byte value that is on the list `seen`, or that another answer kept
  carries too. A value comes on the list `seen` as a fresh value or as a hash that the
  adversary gives at a `round2`, so the two events of the plan are one event of the state;
* `Bad4m`: the bad state of the game G4a with marks: its flag is raised, or `ValClash`
  holds, or a mark is set;
* `Vals4`: what holds of a state of G4a alone while no value has repeated: every input of
  the table is listed; the key names the honest party; the 32-byte values of the answers at
  the inputs of another party are on the list `seen`, and two such inputs have two values;
  and no answer is kept at an input of the table;
* `Rel4`: the relation. The table of G4 is the table of G4a with the answers kept; the key,
  the sessions, what is kept of round 1 and the vectors found are the same; the list of the
  inputs asked of G4 holds the inputs asked of G4a and the inputs at which an answer is
  kept; the list `seen` of G4 holds the values seen of G4a and the values of the answers
  kept; and the four flags of G4 are down;
* `Rel4.init`, `Rel4.setKey`, `Rel4.listedB`: the first states are related, the relation
  does not read the key when both are told it, and the table of G4 is listed.

Nothing here compares two programs.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **What is carried beside the state of the game G4a.** -/
structure G4Aux (S : Scheme) where
  /-- The number of the attempts revealed: the `round2` queries answered. -/
  n : ℕ
  /-- The mark of each slot of each attempt revealed: the input at which its seed was to be
  kept was held. -/
  seedMark : ℕ → Slot S → Bool
  /-- The mark of each attempt revealed: an answer was kept at the input at which the answer
  of its commitments was written. -/
  cmtMark : ℕ → Bool

/-- No attempt revealed, no mark. -/
def G4Aux.init : G4Aux S := ⟨0, fun _ _ => false, fun _ => false⟩

/-- A mark of a slot of an attempt revealed is set (event (1) of the plan). -/
def G4Aux.SeedMarked (a : G4Aux S) : Prop := ∃ i, i < a.n ∧ ∃ s, a.seedMark i s = true

/-- The mark of an attempt revealed is set (event (4) of the plan). -/
def G4Aux.CmtMarked (a : G4Aux S) : Prop := ∃ i, i < a.n ∧ a.cmtMark i = true

/-- What is beside the state after a `round2`: where it was answered, the attempt takes the
next number, with the marks of its slots and its own mark. -/
def G4Aux.reveal (a : G4Aux S) (o : Option (Slot S → S.Rk)) (bits : Slot S → Bool) (b : Bool) :
    G4Aux S :=
  match o with
  | some _ => ⟨a.n + 1, Function.update a.seedMark a.n bits, Function.update a.cmtMark a.n b⟩
  | none => a

variable (H : HashShape S)

/-- **Whether the input of the seed of the slot `s` is held when the seed is to be kept**,
along the slots of the list `l`, handled in order from the state `y`. -/
def heldSlot (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed) :
    List (Slot S) → G3St H → Slot S → Bool
  | [], _, _ => false
  | s0 :: l, y, s =>
    if s = s0 then y.heldAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
    else heldSlot mu ws seed l
      (y.keepAt (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
        (H.seedAns mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) (seed s0))) s

/-- **What G4a adds at a `round2`, with the marks of the slots.** It is `sideStepV` with,
beside the state, whether the input of each seed was held. -/
def sideStepM (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    ProbComp ((Slot S → Bool) × G3St H) :=
  match o, y.g.st.key, y.g.st.sess sid, y.found sid with
  | some _, some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩, some ws =>
    sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
      pure (heldSlot H (H.muRead k.tr msg ctx a.1) ws seed (List.finRange S.slots) a.2,
        keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2)
  | _, _, _, _ => pure (fun _ => false, y)

/-- Whether an answer is kept at the input at which the answer of the commitments `o` is
written, in the state `y` before the `round2`. -/
def cmtKept (o : Option (Slot S → S.Rk)) (y : G3St H) : Bool :=
  match o, y.g.st.key with
  | some ownW, some k => (y.g.pend (H.cmtIn k.tr k.h ownW)).isSome
  | _, _ => false

/-- **The `round2` query of the game G4a with its marks.** -/
def round2M (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (a : G4Aux S) :
    ProbComp (Option (Slot S → S.Rk) × (G3St H × G4Aux S)) :=
  finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
    sign3 H true p (.round2 sid cmt) y >>= fun r =>
      sideStepM H seed sid r.1 (dropWritten H r.1 r.2) >>= fun m =>
        pure (r.1, (m.2, a.reveal r.1 m.1 (cmtKept H r.1 y)))

/-- A step of G4a that leaves what is beside the state. -/
def liftAux (a : G4Aux S) {α : Type} (m : ProbComp (α × G3St H)) :
    ProbComp (α × (G3St H × G4Aux S)) :=
  (fun w : α × G3St H => (w.1, (w.2, a))) <$> m

theorem liftAux_proj (a : G4Aux S) {α : Type} (m : ProbComp (α × G3St H)) :
    (fun w : α × (G3St H × G4Aux S) => (w.1, w.2.1)) <$> liftAux H a m = m := by
  unfold liftAux
  rw [Functor.map_map]
  exact id_map _

/-- **The signing queries of the game G4a with marks.** A `round2` is `round2M`; every other
query is the query of G4a and leaves what is beside the state. -/
def signM (p : S.Piece) : (q : SignQuery S) → G3St H → G4Aux S →
    ProbComp ((signSpec S).Range q × (G3St H × G4Aux S))
  | .round2 sid cmt => fun y a => round2M H p sid cmt y a
  | .start sid msg ctx => fun y a => liftAux H a (sign4a H true p (.start sid msg ctx) y)
  | .next sid => fun y a => liftAux H a (sign4a H true p (.next sid) y)
  | .round3 sid w => fun y a => liftAux H a (sign4a H true p (.round3 sid w) y)
  | .finish sid z => fun y a => liftAux H a (sign4a H true p (.finish sid z) y)

/-- **The handler of the second stage of the game G4a with marks.** -/
def implM (p : S.Piece) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × G3St H) × G4Aux S) ProbComp) :=
  ⟨fun t s =>
    match t with
    | .inl t => (fun w : (unifSpec + S.roSpec).Range t × G3St H => (w.1, ((s.1.1, w.2), s.2))) <$>
        (base4a H t).run s.1.2
    | .inr q => (fun w : (signSpec S).Range q × (G3St H × G4Aux S) =>
        (w.1, ((s.1.1.after q, w.2.1), w.2.2))) <$> signM H p q s.1.2 s.2⟩

/-- **The game G4a with marks**, as one run. It gives the outcome, the last state and what
is beside it. -/
def gameM (A : IdealAdversary S) : ProbComp (Bool × G3St H × G4Aux S) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (base4a H) (A.choose rho)).run (G3St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        (simulateQ (implM H piece)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G4Aux.init) >>= fun y =>
        (simulateQ (base4a H)
            (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
              (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed), v.2, y.2.2)

/-- **The game G4a with marks** (`Sim/Plan.md`, G4, goal E1). -/
def g4mRun (A : IdealAdversary S) : ProbComp (Bool × G3St H × G4Aux S) := gameM H A

/-! ## Seen without the marks it is the game G4a -/

/-- What G4a adds at a `round2`, with the marks, where the step answered, the session has
revealed and the vectors were found. -/
theorem sideStepM_found (seed : Slot S → H.Seed) (sid : B32) (ownW : Slot S → S.Rk)
    (y : G3St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (ws : Party → Slot S → S.Rk) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hf : y.found sid = some ws) :
    sideStepM H seed sid (some ownW) y =
      sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
        pure (heldSlot H (H.muRead k.tr msg ctx a.1) ws seed (List.finRange S.slots) a.2,
          keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2) := by
  unfold sideStepM
  rw [hk, hs, hf]

/-- Elsewhere nothing is added and no mark is set. -/
theorem sideStepM_else (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws) :
    sideStepM H seed sid o y = pure (fun _ => false, y) := by
  unfold sideStepM
  split
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    exact absurd ⟨ownW, k, msg, ctx, n, cmts, fd, own, z, ws, rfl, hk, hs, hf⟩ hne
  · rfl

theorem sideStepM_proj (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) :
    (fun m : (Slot S → Bool) × G3St H => ((), m.2)) <$> sideStepM H seed sid o y =
      sideStepV H seed sid o y := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStepM_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf,
      sideStepV_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf, map_bind]
    refine bind_congr fun a => ?_
    rw [map_pure]
  · rw [sideStepM_else H seed sid o y hc, sideStepV_else H seed sid o y hc, map_pure]

/-- The `round2` query with marks, seen without them, is the `round2` query of G4a. -/
theorem round2M_proj (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (a : G4Aux S) :
    (fun w : Option (Slot S → S.Rk) × (G3St H × G4Aux S) => (w.1, w.2.1)) <$>
      round2M H p sid cmt y a = round2A H true p sid cmt y := by
  unfold round2M
  change _ = finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
    core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)
  rw [map_bind]
  refine bind_congr fun seed => ?_
  rw [core2_bind, map_bind]
  refine bind_congr fun r => ?_
  rw [← sideStepM_proj, map_bind, bind_map_left]
  refine bind_congr fun m => ?_
  rw [map_pure]

/-- A signing query with marks, seen without them, is the signing query of G4a. -/
theorem signM_proj (p : S.Piece) (q : SignQuery S) (y : G3St H) (a : G4Aux S) :
    (fun w : (signSpec S).Range q × (G3St H × G4Aux S) => (w.1, w.2.1)) <$> signM H p q y a =
      sign4a H true p q y := by
  cases q with
  | round2 sid cmt => exact round2M_proj H p sid cmt y a
  | start sid msg ctx => exact liftAux_proj H a _
  | next sid => exact liftAux_proj H a _
  | round3 sid w => exact liftAux_proj H a _
  | finish sid z => exact liftAux_proj H a _

/-- A sampling or hash query against the handler with marks, written out. -/
theorem implM_run_inl (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) :
    (implM H p (Sum.inl t)).run s =
      (fun w : (unifSpec + S.roSpec).Range t × G3St H => (w.1, ((s.1.1, w.2), s.2))) <$>
        (base4a H t).run s.1.2 := rfl

/-- A signing query against the handler with marks, written out. -/
theorem implM_run_inr (p : S.Piece) (q : SignQuery S) (s : (SimTrack S × G3St H) × G4Aux S) :
    (implM H p (Sum.inr q)).run s =
      (fun w : (signSpec S).Range q × (G3St H × G4Aux S) =>
        (w.1, ((s.1.1.after q, w.2.1), w.2.2))) <$> signM H p q s.1.2 s.2 := rfl

/-- **A query against the handler with marks, seen without them, is the query against the
signer of G4a.** -/
theorem implM_proj (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) :
    (fun w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S) => (w.1, w.2.1)) <$>
      (implM H p t).run s = (simRunImpl (sim4a H true p) t).run s.1 := by
  rcases t with t | q
  · rw [implM_run_inl, sim4a_run_inl, Functor.map_map]
  · rw [implM_run_inr, sim4a_run_inr, ← signM_proj H p q s.1.2 s.2, Functor.map_map,
      Functor.map_map]

/-- **The game G4a with marks, seen without them, is the game G4a** (`Sim/Plan.md`, G4,
goal E1). -/
theorem g4m_proj (A : IdealAdversary S) :
    (fun z : Bool × G3St H × G4Aux S => (z.1, z.2.1)) <$> g4mRun H A = g4aRun H A := by
  unfold g4mRun gameM g4aRun
  rw [game4a_eq]
  unfold tail4a
  rw [map_bind]
  refine bind_congr fun rho => ?_
  rw [map_bind]
  refine bind_congr fun z => ?_
  rw [map_bind]
  refine bind_congr fun piece => ?_
  have hrun := simulateQ_run_map_state (implM H piece) (simRunImpl (sim4a H true piece))
    Prod.fst (fun t s => implM_proj H piece t s)
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G4Aux.init)
  rw [map_bind]
  dsimp only at hrun
  rw [← hrun, bind_map_left]
  refine bind_congr fun y => ?_
  rw [map_bind]
  refine bind_congr fun v => ?_
  rw [map_pure]

/-! ## The events and the relation -/

variable {H}

/-- **An answer kept carries a 32-byte value that is seen, or that another answer kept
carries** (the events (2) and (3) of the plan, as one event of the state of G4a). -/
def ValClash (y : G3St H) : Prop :=
  ∃ (t : S.ιRO) (u : S.roSpec.Range t) (v : B32), y.g.pend t = some u ∧ H.cmtVal t u = some v ∧
    (v ∈ y.seen ∨ ∃ (t' : S.ιRO) (u' : S.roSpec.Range t'), t' ≠ t ∧ y.g.pend t' = some u' ∧
      H.cmtVal t' u' = some v)

/-- **The bad state of the game G4a with marks**: its flag is raised, or an answer kept
carries a value that is seen or kept twice, or a mark is set. -/
def Bad4m (y : G3St H) (a : G4Aux S) : Prop :=
  y.flag = true ∨ ValClash y ∨ a.SeedMarked ∨ a.CmtMarked

variable (H)

/-- **What holds of a state of G4a alone while no value has repeated.** -/
structure Vals4 (h : Party) (y : G3St H) : Prop where
  listed : Listed H y.g.st
  keyh : ∀ k, y.g.st.key = some k → k.h = h
  vals : ∀ t u v, y.g.st.tab t = some u → foreign H h t → H.cmtVal t u = some v → v ∈ y.seen
  inj : ∀ t t' u u' v, y.g.st.tab t = some u → y.g.st.tab t' = some u' → foreign H h t →
    foreign H h t' → H.cmtVal t u = some v → H.cmtVal t' u' = some v → t = t'
  disj : ∀ t, (y.g.st.tab t).isSome = true → y.g.pend t = none

/-- **The relation of a state `ya` of the game G4a and a state `yb` of the game G4**
(`Sim/Plan.md`, G4, goal E1). -/
structure Rel4 (h : Party) (ya yb : G3St H) : Prop where
  inv : Vals4 H h ya
  tab_some : ∀ t u, ya.g.st.tab t = some u → yb.g.st.tab t = some u
  tab_none : ∀ t, ya.g.st.tab t = none → yb.g.st.tab t = ya.g.pend t
  key : yb.g.st.key = ya.g.st.key
  sess : yb.g.st.sess = ya.g.st.sess
  kept : yb.g.kept = ya.g.kept
  found : yb.found = ya.found
  asked : ∀ t, t ∈ yb.g.st.asked ↔ (t ∈ ya.g.st.asked ∨ (ya.g.pend t).isSome = true)
  seen : ∀ v, v ∈ yb.seen ↔
    (v ∈ ya.seen ∨ ∃ (t : S.ιRO) (u : S.roSpec.Range t), ya.g.pend t = some u ∧
      H.cmtVal t u = some v)
  bad : yb.g.bad = false
  hit : yb.hit = false
  late : yb.late = false
  seedBad : yb.seedBad = false

variable {H}

/-- The table of G4 holds an input exactly when the table of G4a or its answers kept do. -/
theorem Rel4.tab_isSome {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (t : S.ιRO) :
    (yb.g.st.tab t).isSome = ya.heldAt t := by
  unfold G3St.heldAt
  rcases ht : ya.g.st.tab t with _ | u
  · rw [R.tab_none t ht]
    rfl
  · rw [R.tab_some t u ht]
    rfl

/-- Every input of the table of G4 is on its list of the inputs asked. -/
theorem Rel4.listedB {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) : Listed H yb.g.st := by
  intro t ht
  rw [R.tab_isSome t] at ht
  unfold G3St.heldAt at ht
  rcases Bool.or_eq_true_iff.mp ht with h1 | h2
  · exact (R.asked t).mpr (Or.inl (R.inv.listed t h1))
  · exact (R.asked t).mpr (Or.inr h2)

variable (H)

/-- **The first states are related.** -/
theorem Rel4.init (h : Party) : Rel4 H h (G3St.init H) (G3St.init H) :=
  { inv := ⟨listed_init H, (fun k hk => by cases hk), (fun t u v ht _ _ => by cases ht),
      (fun t t' u u' v ht _ _ _ _ _ => by cases ht), (fun t ht => by cases ht)⟩
    tab_some := fun t u ht => ht
    tab_none := fun t _ => rfl
    key := rfl
    sess := rfl
    kept := rfl
    found := rfl
    asked := fun t => ⟨fun ht => Or.inl ht, fun ht => by
      rcases ht with ht | ht
      · exact ht
      · cases ht⟩
    seen := fun v => ⟨fun hv => Or.inl hv, fun hv => by
      rcases hv with hv | ⟨t, u, ht, -⟩
      · exact hv
      · cases ht⟩
    bad := rfl
    hit := rfl
    late := rfl
    seedBad := rfl }

variable {H}

/-- **The relation when both signers are told the key**, the key of the honest party. -/
theorem Rel4.setKey {h : Party} {ya yb : G3St H} (R : Rel4 H h ya yb) (k : SimKey S)
    (hk : k.h = h) : Rel4 H h (ya.setKey k) (yb.setKey k) :=
  { inv := ⟨R.inv.listed, (fun k' hk' => by cases hk'; exact hk), R.inv.vals, R.inv.inj,
      R.inv.disj⟩
    tab_some := R.tab_some
    tab_none := R.tab_none
    key := rfl
    sess := R.sess
    kept := R.kept
    found := R.found
    asked := R.asked
    seen := R.seen
    bad := R.bad
    hit := R.hit
    late := R.late
    seedBad := R.seedBad }

end Group101Proof
