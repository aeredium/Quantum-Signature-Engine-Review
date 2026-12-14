import Group101Proof.Sim.G4Eager

/-!
# The game G4a: the answers of round 2 kept beside the table

`Sim/Plan.md`, section 5, game G4, the route for the comparison, step (i). The game G4 asks
the message hash and writes the seeds of the slots at `round2`. The game G4a of this file
stands between the game G3 and the game G4: it is the game G3 on the same state, and at a
`round2` that is answered and at which the vectors of the two other parties are found it
keeps, beside the table, what G4 would put into the table:

* an answer at the input of the message hash, drawn when neither the table nor the answers
  kept hold that input (`sideAsk`);
* for every slot, a seed, written as an answer at the input of the challenge hash made of
  the value of the message hash and of the high part of the sum of the three vectors, when
  neither the table nor the answers kept hold that input (`keepSeed`).

The answers kept are in the field `pend` of the state of G2 inside `G3St`, which no step of
G3 uses. A hash query at an input that the table does not hold and for which an answer is
kept is answered by the answer kept, which is then put into the table as a fresh answer is in
G3, and taken out of the answers kept (`hash4a`). The answer written at the input of the
commitments at `round2` takes an answer kept at that input out (`dropWritten`): the table
holds the input from then on.

The seeds of an attempt are drawn first, before the step of G3, one for every slot, as the
game G4 draws them (`round2A`, `sideStepV`, `keepSeedsV`). The same `round2` with each seed
drawn when its slot is handled (`sideStep`, `keepSeed`, `keepSeeds`, `sideTail`) is kept: it
has the same law, and the proofs go through it.

* `G3St.setP`, `putP`, `dropP`, `eraseP`, `heldAt`, `keepAt`: the answers kept;
* `sideAsk`, `hash4a`, `base4a`: the oracle with answers kept beside it;
* `keepSeedsV`, `sideStepV`, `round2A`: what G4a adds to a `round2`, for seeds drawn first,
  and the `round2` query;
* `keepSeed`, `keepSeeds`, `sideStep`, `sideTail`, `dropWritten`: the same with each seed
  drawn when its slot is handled;
* `round3B`, `finishB`: the `round3` and `finish` queries of G3 on given oracles;
* `sign4a`, `sim4a`, `game4a`, `g4aRun`: the signer and the game. With `side = false` the
  signer keeps nothing at `round2`; that game is used in the comparison with G3.

Nothing is proven here but what the definitions unfold to and how the answers kept behave.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## The answers kept -/

/-- The state with the answers kept replaced. -/
def G3St.setP (y : G3St H) (c : S.roSpec.QueryCache) : G3St H :=
  { y with g := { y.g with pend := c } }

/-- The state with the answer `u` kept at the input `t`. -/
def G3St.putP (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : G3St H :=
  y.setP (y.g.pend.cacheQuery t u)

/-- The state with no answer kept at the input `t`. -/
def G3St.dropP (y : G3St H) (t : S.ιRO) : G3St H :=
  y.setP (QueryCache.ofFn (Function.update y.g.pend t none))

/-- The state with no answer kept. -/
def G3St.eraseP (y : G3St H) : G3St H := y.setP ∅

/-- Whether the table or the answers kept hold the input `t`. -/
def G3St.heldAt (y : G3St H) (t : S.ιRO) : Bool :=
  (y.g.st.tab t).isSome || (y.g.pend t).isSome

/-- The answer `u` kept at the input `t`, unless the table or the answers kept hold it. -/
def G3St.keepAt (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : G3St H :=
  if y.heldAt t = true then y else y.putP t u

theorem cache_drop_put (c : S.roSpec.QueryCache) (t : S.ιRO) (u : S.roSpec.Range t) :
    QueryCache.ofFn (Function.update (c.cacheQuery t u) t none) =
      QueryCache.ofFn (Function.update c t none) := by
  refine QueryCache.ext fun t' => ?_
  change Function.update (c.cacheQuery t u) t none t' = Function.update c t none t'
  rcases eq_or_ne t' t with rfl | hne
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hne, Function.update_of_ne hne, QueryCache.cacheQuery_of_ne _ _ hne]

theorem cache_drop_none (c : S.roSpec.QueryCache) (t : S.ιRO) (h : c t = none) :
    QueryCache.ofFn (Function.update c t none) = c := by
  refine QueryCache.ext fun t' => ?_
  change Function.update c t none t' = c t'
  rcases eq_or_ne t' t with rfl | hne
  · rw [Function.update_self, h]
  · rw [Function.update_of_ne hne]

theorem cache_drop_put_ne (c : S.roSpec.QueryCache) {t t' : S.ιRO} (h : t ≠ t')
    (u : S.roSpec.Range t) :
    QueryCache.ofFn (Function.update (c.cacheQuery t u) t' none) =
      (QueryCache.ofFn (Function.update c t' none)).cacheQuery t u := by
  refine QueryCache.ext fun s => ?_
  change Function.update (c.cacheQuery t u) t' none s = _
  rcases eq_or_ne s t' with rfl | hne
  · rw [Function.update_self, QueryCache.cacheQuery_of_ne _ _ h.symm]
    exact (Function.update_self (β := fun t => Option (S.roSpec.Range t)) s none c).symm
  · rw [Function.update_of_ne hne]
    rcases eq_or_ne s t with rfl | hne'
    · rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hne', QueryCache.cacheQuery_of_ne _ _ hne']
      exact (Function.update_of_ne (β := fun t => Option (S.roSpec.Range t)) hne none c).symm

theorem cache_drop_apply_ne (c : S.roSpec.QueryCache) {t t' : S.ιRO} (h : t' ≠ t) :
    (QueryCache.ofFn (Function.update c t none)) t' = c t' :=
  Function.update_of_ne (β := fun t => Option (S.roSpec.Range t)) h none c

/-- An answer kept and taken out again, where none was kept before. -/
theorem G3St.dropP_putP (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t)
    (h : y.g.pend t = none) : (y.putP t u).dropP t = y :=
  (congrArg y.setP ((cache_drop_put y.g.pend t u).trans (cache_drop_none y.g.pend t h)) :)

/-- An answer kept and taken out again. -/
theorem G3St.dropP_putP_same (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (y.putP t u).dropP t = y.dropP t :=
  (congrArg y.setP (cache_drop_put y.g.pend t u) :)

/-- Where no answer is kept, none is taken out. -/
theorem G3St.dropP_of_none (y : G3St H) (t : S.ιRO) (h : y.g.pend t = none) : y.dropP t = y :=
  (congrArg y.setP (cache_drop_none y.g.pend t h) :)

/-- Answers kept at two inputs, in either order. -/
theorem G3St.putP_comm (y : G3St H) {t t' : S.ιRO} (h : t ≠ t') (u : S.roSpec.Range t)
    (u' : S.roSpec.Range t') : (y.putP t u).putP t' u' = (y.putP t' u').putP t u :=
  (congrArg y.setP (QueryCache.cacheQuery_comm y.g.pend h u u') :)

/-- An answer kept at one input and an answer taken out at another, in either order. -/
theorem G3St.dropP_putP_ne (y : G3St H) {t t' : S.ιRO} (h : t ≠ t') (u : S.roSpec.Range t) :
    (y.putP t u).dropP t' = (y.dropP t').putP t u :=
  (congrArg y.setP (cache_drop_put_ne y.g.pend h u) :)

theorem G3St.heldAt_putP_self (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (y.putP t u).heldAt t = true := by
  change ((y.g.st.tab t).isSome || ((y.g.pend.cacheQuery t u) t).isSome) = true
  rw [QueryCache.cacheQuery_self]
  exact Bool.or_true _

theorem G3St.heldAt_putP_ne (y : G3St H) {t t' : S.ιRO} (h : t' ≠ t) (u : S.roSpec.Range t) :
    (y.putP t u).heldAt t' = y.heldAt t' := by
  change ((y.g.st.tab t').isSome || ((y.g.pend.cacheQuery t u) t').isSome) = _
  rw [QueryCache.cacheQuery_of_ne _ _ h]
  rfl

theorem G3St.heldAt_dropP_ne (y : G3St H) {t t' : S.ιRO} (h : t' ≠ t) :
    (y.dropP t).heldAt t' = y.heldAt t' := by
  change ((y.g.st.tab t').isSome ||
    ((QueryCache.ofFn (Function.update y.g.pend t none)) t').isSome) = _
  rw [cache_drop_apply_ne _ h]
  rfl

/-- An input that is not held is neither in the table nor among the answers kept. -/
theorem G3St.not_held {y : G3St H} {t : S.ιRO} (h : y.heldAt t = false) :
    y.g.st.tab t = none ∧ y.g.pend t = none := by
  unfold G3St.heldAt at h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  exact ⟨Option.not_isSome_iff_eq_none.mp (by rw [h1]; exact Bool.false_ne_true),
    Option.not_isSome_iff_eq_none.mp (by rw [h2]; exact Bool.false_ne_true)⟩

variable (H)

/-! ## The oracle with answers kept beside it -/

/-- **An answer asked beside the table.** Where the table holds the input, its answer; where
an answer is kept, that answer; otherwise a uniform answer, which is kept. The table does not
change. -/
def sideAsk (t : S.ιRO) (y : G3St H) : ProbComp (S.roSpec.Range t × G3St H) :=
  match y.g.st.tab t with
  | some u => pure (u, y)
  | none =>
    match y.g.pend t with
    | some u => pure (u, y)
    | none => ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u => pure (u, y.putP t u)

/-- **A hash query in the game G4a.** At an input that the table does not hold and for which
an answer is kept, the answer kept is given, put into the table as a fresh answer is in G3,
and taken out of the answers kept. At every other input it is the hash query of G3. -/
def hash4a (t : S.ιRO) : StateT (G3St H) ProbComp (S.roSpec.Range t) := fun y =>
  match y.g.st.tab t, y.g.pend t with
  | none, some u => pure (u, fresh3 H (y.dropP t) t u)
  | _, _ => (hash3 H t).run y

/-- Sampling as it is and hashing by `hash4a`: the oracles on which the signer of G4a runs
the public operations of the scheme. -/
def base4a : QueryImpl (unifSpec + S.roSpec) (StateT (G3St H) ProbComp) where
  toFun
    | .inl n => StateT.lift (liftM (unifSpec.query n) : ProbComp _)
    | .inr t => hash4a H t

/-! ## What the game G4a adds to a `round2` -/

/-- **The seed of one slot kept**: a seed is drawn and, written as an answer, kept at the
input of the challenge hash made of `mu` and `hi`, unless that input is held. -/
def keepSeed (mu : H.Mu) (hi : H.High) (y : G3St H) : ProbComp (Unit × G3St H) :=
  ($ᵗ H.Seed : ProbComp H.Seed) >>= fun sd =>
    pure ((), y.keepAt (H.chalIn mu hi) (H.seedAns mu hi sd))

/-- **The seeds of the slots of a list kept**, one after the other. -/
def keepSeeds (mu : H.Mu) (ws : Party → Slot S → S.Rk) :
    List (Slot S) → G3St H → ProbComp (Unit × G3St H)
  | [], y => pure ((), y)
  | s :: l, y =>
    keepSeed H mu (H.high (ws 0 s + ws 1 s + ws 2 s)) y >>= fun r => keepSeeds mu ws l r.2

/-- **What the game G4a adds to the `round2` step of G3**, from the answer `o` and the state
`y` that the step gave. Where the step answered and the vectors of the two other parties were
found: an answer of the message hash of the session is asked beside the table, and the seeds
of the slots are kept. Elsewhere nothing is done. -/
def sideStep (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) : ProbComp (Unit × G3St H) :=
  match o, y.g.st.key, y.g.st.sess sid, y.found sid with
  | some _, some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩, some ws =>
    sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
      keepSeeds H (H.muRead k.tr msg ctx a.1) ws (List.finRange S.slots) a.2
  | _, _, _, _ => pure ((), y)

/-- **The answer kept at the input written at `round2` taken out.** The `round2` step of G3,
where it answers with the vectors `ownW`, writes an answer at the input of the commitment
hash of those vectors; from then on the table holds that input. -/
def dropWritten (o : Option (Slot S → S.Rk)) (y : G3St H) : G3St H :=
  match o, y.g.st.key with
  | some ownW, some k => y.dropP (H.cmtIn k.tr k.h ownW)
  | _, _ => y

/-- The `round2` step of G3 followed by `dropWritten`. -/
def core2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) :
    ProbComp (Option (Slot S → S.Rk) × G3St H) :=
  sign3 H true p (.round2 sid cmt) y >>= fun r => pure (r.1, dropWritten H r.1 r.2)

/-- What follows `core2` at a `round2`: with `side = true` the answers of G4a are kept. -/
def sideTail (side : Bool) (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    ProbComp (Option (Slot S → S.Rk) × G3St H) :=
  if side = true then sideStep H sid o y >>= fun r => pure (o, r.2) else pure (o, y)

/-- **The seeds of the slots kept, for seeds drawn before**: for each slot, in order, the
seed of the slot, written as an answer, is kept at the input of the challenge hash made of
`mu` and of the high part of the sum of the three vectors, unless that input is held. -/
def keepSeedsV (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) : G3St H :=
  (List.finRange S.slots).foldl (fun acc s =>
    acc.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
      (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y

/-- **What the game G4a adds to the `round2` step of G3, for the seeds drawn before**, from
the answer `o` and the state `y` that the step gave. Where the step answered and the vectors
of the two other parties were found: an answer of the message hash of the session is asked
beside the table, and the seeds are kept. Elsewhere nothing is done. -/
def sideStepV (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    ProbComp (Unit × G3St H) :=
  match o, y.g.st.key, y.g.st.sess sid, y.found sid with
  | some _, some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩, some ws =>
    sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
      pure ((), keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2)
  | _, _, _, _ => pure ((), y)

/-- **The `round2` query of the game G4a.** With `side = true`: a seed is drawn for every
slot first, as the game G4 draws them; then the step of G3 with the answer kept at the input
written taken out; then the answers of G4a are kept. With `side = false` nothing is drawn
beyond the step of G3 and nothing is kept. -/
def round2A : Bool → S.Piece → B32 → (Party → B32) → G3St H →
    ProbComp (Option (Slot S → S.Rk) × G3St H)
  | true, p, sid, cmt, y =>
    finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
      core2 H p sid cmt y >>= fun w =>
        sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)
  | false, p, sid, cmt, y => core2 H p sid cmt y >>= fun w => sideTail H false sid w.1 w.2

variable {H}

/-- **The `round3` query of G3, on given oracles.** It is the `round3` query of `sign3` with
the oracles `B` in the place of `base3`. -/
def round3B (B : QueryImpl (unifSpec + S.roSpec) (StateT (G3St H) ProbComp)) (strict : Bool)
    (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H) :
    ProbComp (Option (Slot S → Option S.Resp) × G3St H) :=
  match y.g.st.key, y.g.st.sess sid, y.g.kept sid with
  | some k, some ⟨msg, ctx, n, .revealed cmts _ _ _⟩, some r1 =>
    (simulateQ B (commitmentsOpen S (keyOf k p) cmts
        (Function.update w k.h r1.w))).run y >>= fun r =>
      if r.1 = true then
        if (strict && !agrees (y.found sid) (Function.update w k.h r1.w)) = true then
          pure (none, y.keep (((r.2.mark false).setSess sid (some ⟨msg, ctx, n, .closed⟩))))
        else
          (simulateQ B (signSlots S (keyOf k p) msg ctx r1.mask
              (useVec strict (y.found sid) (Function.update w k.h r1.w)))).run
            (r.2.mark (agrees (y.found sid) (Function.update w k.h r1.w))) >>= fun z =>
          pure (some z.1, y.keep (z.2.setSess sid (some ⟨msg, ctx, n,
            .responded (useVec strict (y.found sid) (Function.update w k.h r1.w)) z.1⟩)))
      else
        pure (none, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
  | _, _, _ => pure (none, y.keep y)

/-- **The `finish` query of G3, on given oracles.** -/
def finishB (B : QueryImpl (unifSpec + S.roSpec) (StateT (G3St H) ProbComp))
    (sid : B32) (z : Party → Slot S → Option S.Resp) (y : G3St H) :
    ProbComp (Option S.Sig × G3St H) :=
  match y.g.st.key, y.g.st.sess sid with
  | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ =>
    (simulateQ B (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run y >>=
      fun r => pure (r.1, y.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
  | _, _ => pure (none, y.keep y)

variable (H)

/-- On the oracles of G3 it is the `round3` query of G3. -/
theorem round3B_base3 (strict : Bool) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (y : G3St H) :
    round3B (base3 H) strict p sid w y = sign3 H strict p (.round3 sid w) y := rfl

/-- On the oracles of G3 it is the `finish` query of G3. -/
theorem finishB_base3 (strict : Bool) (p : S.Piece) (sid : B32)
    (z : Party → Slot S → Option S.Resp) (y : G3St H) :
    finishB (base3 H) sid z y = sign3 H strict p (.finish sid z) y := rfl

/-- **The signing queries of the game G4a.** `start` and `next` are the queries of G3.
`round2` is `round2A`: with `side = true` the seeds of the slots drawn first, the step of G3,
the answer kept at the input written taken out, and the answers of G4a kept; with
`side = false` the step of G3 only. `round3` and `finish` are the queries of G3 on the
oracles `base4a`. -/
def sign4a (side : Bool) (p : S.Piece) :
    (q : SignQuery S) → G3St H → ProbComp ((signSpec S).Range q × G3St H)
  | .round2 sid cmt => fun y => round2A H side p sid cmt y
  | .start sid msg ctx => fun y => sign3 H true p (.start sid msg ctx) y
  | .next sid => fun y => sign3 H true p (.next sid) y
  | .round3 sid w => fun y => round3B (base4a H) true p sid w y
  | .finish sid z => fun y => finishB (base4a H) sid z y

/-- **The signer of the game G4a**, with the piece. It answers the hash queries by `hash4a`
and the signing queries by `sign4a`, is told the key by its setup, and its flag is the flag
of G3. It is marked reducible so that its state is seen to be `G3St`. -/
@[reducible] def sim4a (side : Bool) (p : S.Piece) : SignSimulator S where
  St := G3St H
  init := G3St.init H
  ro := ⟨hash4a H⟩
  setup := fun h rho th pk => fun y => pure ((), y.setKey ⟨h, rho, th, S.trOf pk, pk⟩)
  sign := ⟨fun q => sign4a H side p q⟩
  failed := fun y => y.flag

/-- **A game on the state `G3St` with answers kept beside the table**, as one run: the first
stage and the verification run on the oracles `base4a`, the second stage against the one
handler `simRunImpl` of the signer `sim4a`. -/
def game4a (side : Bool) (A : IdealAdversary S) : ProbComp (Bool × G3St H) := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (base4a H) (A.choose rho)).run (G3St.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim4a H side piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, th, S.trOf pk, pk⟩)
  let v ← (simulateQ (base4a H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- **The game G4a** (`Sim/Plan.md`, G4, step (i) of the route): the run of the adversary
against `simRunImpl (sim4a H true piece)`. Its flag is `G3St.flag` of the last state. -/
def g4aRun (A : IdealAdversary S) : ProbComp (Bool × G3St H) := game4a H true A

/-! ## What the definitions unfold to -/

/-- The oracles of the signer `sim4a` are `base4a`. -/
theorem sim4a_base (side : Bool) (p : S.Piece) : (sim4a H side p).base = base4a H := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- A sampling or hash query of the adversary against the signer `sim4a`, written out. -/
theorem sim4a_run_inl (side : Bool) (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : SimTrack S × G3St H) :
    (simRunImpl (sim4a H side p) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × G3St H => (a.1, (s.1, a.2))) <$>
        (base4a H t).run s.2 := by
  change flatSt <$> (((sim4a H side p).base t).run s.2 >>= fun a =>
    pure ((a.1, s.1), a.2)) = _
  rw [sim4a_base, map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A signing query of the adversary against the signer `sim4a`, written out. -/
theorem sim4a_run_inr (side : Bool) (p : S.Piece) (q : SignQuery S) (s : SimTrack S × G3St H) :
    (simRunImpl (sim4a H side p) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × G3St H => (a.1, (s.1.after q, a.2))) <$>
        sign4a H side p q s.2 := by
  change flatSt <$> (sign4a H side p q s.2 >>= fun a => pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- What follows the first stage in a game `game4a`, from its outcome `z`. -/
def tail4a (side : Bool) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × G3St H) : ProbComp (Bool × G3St H) :=
  S.dealerPiece >>= fun piece =>
    (simulateQ (simRunImpl (sim4a H side piece))
        (A.main z.1.2 (S.partialKey rho piece)
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
      (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) >>= fun y =>
    (simulateQ (base4a H)
        (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
    pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- A game `game4a` is its first stage followed by `tail4a`. -/
theorem game4a_eq (side : Bool) (A : IdealAdversary S) :
    game4a H side A = (($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (simulateQ (base4a H) (A.choose rho)).run (G3St.init H) >>= fun z =>
        tail4a H side A rho z) := rfl

/-- An answer asked beside the table, where the table holds the input. -/
theorem sideAsk_tab (t : S.ιRO) (y : G3St H) (u : S.roSpec.Range t)
    (h : y.g.st.tab t = some u) : sideAsk H t y = pure (u, y) := by
  unfold sideAsk
  rw [h]

/-- An answer asked beside the table, where an answer is kept. -/
theorem sideAsk_pend (t : S.ιRO) (y : G3St H) (u : S.roSpec.Range t)
    (h1 : y.g.st.tab t = none) (h2 : y.g.pend t = some u) : sideAsk H t y = pure (u, y) := by
  unfold sideAsk
  rw [h1]
  dsimp only
  rw [h2]

/-- An answer asked beside the table, where the input is not held. -/
theorem sideAsk_fresh (t : S.ιRO) (y : G3St H) (h1 : y.g.st.tab t = none)
    (h2 : y.g.pend t = none) :
    sideAsk H t y = ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
      pure (u, y.putP t u) := by
  unfold sideAsk
  rw [h1]
  dsimp only
  rw [h2]

/-- A hash query of G4a at an input the table holds is the hash query of G3. -/
theorem hash4a_tab (t : S.ιRO) (y : G3St H) (u : S.roSpec.Range t)
    (h : y.g.st.tab t = some u) : (hash4a H t).run y = (hash3 H t).run y := by
  change (match y.g.st.tab t, y.g.pend t with
    | none, some u => pure (u, fresh3 H (y.dropP t) t u)
    | _, _ => (hash3 H t).run y) = _
  rw [h]

/-- A hash query of G4a at an input for which no answer is kept is the hash query of G3. -/
theorem hash4a_none (t : S.ιRO) (y : G3St H) (h : y.g.pend t = none) :
    (hash4a H t).run y = (hash3 H t).run y := by
  change (match y.g.st.tab t, y.g.pend t with
    | none, some u => pure (u, fresh3 H (y.dropP t) t u)
    | _, _ => (hash3 H t).run y) = _
  rw [h]
  rcases y.g.st.tab t with _ | v <;> rfl

/-- A hash query of G4a at an input the table does not hold and for which an answer is
kept. -/
theorem hash4a_pend (t : S.ιRO) (y : G3St H) (u : S.roSpec.Range t)
    (h1 : y.g.st.tab t = none) (h2 : y.g.pend t = some u) :
    (hash4a H t).run y = pure (u, fresh3 H (y.dropP t) t u) := by
  change (match y.g.st.tab t, y.g.pend t with
    | none, some u => pure (u, fresh3 H (y.dropP t) t u)
    | _, _ => (hash3 H t).run y) = _
  rw [h1, h2]

end Group101Proof
