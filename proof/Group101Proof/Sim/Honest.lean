import Group101Proof.Sim.Round2
import Group101Proof.Sim.RunEq

/-!
# The honest signer on the state of the simulator

`Sim/Plan.md`, section 5, game G1', and section 8, goal 5, step (a). The game G1 (`idealRun`
of `Sim/RunEq.lean`) runs the adversary against the honest signer with the lazily sampled
table: its state is the signing state of the statement and the table. The games from G5 on
run it against a signer whose state is the state of the simulator (`SimState`). Here the
honest signer is written on that state, so that every game of the sequence after G1 is the
run `simRunImpl` of a signer:

* `simBase_tab`: a public operation of the scheme, run on the simulator's oracles, is the
  operation run with the lazily sampled table, the table read off the state. The record of
  the inputs asked, the lists of values seen and the flag are kept beside and are not read;
* `Kept1`, `sign1`, `sim1`: the honest signer on the state of the simulator. Beside that
  state it keeps, for each session, what the honest party holds after round 1 of the current
  attempt: the masks, their commitments and the commitment hash. Its rounds are the rounds
  of the statement (`signRound1`, `signRound3`, `combineGated`), run on the simulator's
  oracles;
* `g1Run`: the game G1' as one run. The flag of the state is not read at its end;
* `proj1`, `sim1_step`, `idealRun_eq_g1Run`, `idealAdvantage_eq_g1Run`: a state of G1' is
  mapped onto a state of G1, each step commutes with the map, and the two games are one
  program. No probability changes.

Nothing is assumed of the scheme or of the shape of its hash: the shape is used only as the
data of the state.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A run seen through a map on its state, on the states of an invariant of the run
itself.** As `simulateQ_run_map_state_inv`, with the invariant asked of the states of `impl'`
and kept by its steps. -/
theorem simulateQ_run_map_state_src {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ' σ : Type}
    (impl' : QueryImpl spec (StateT σ' ProbComp)) (impl : QueryImpl spec (StateT σ ProbComp))
    (f : σ' → σ) (I : σ' → Prop)
    (hstep : ∀ t s, I s →
      (fun w : spec.Range t × σ' => (w.1, f w.2)) <$> (impl' t).run s = (impl t).run (f s))
    (hI : ∀ t s, I s → ∀ w ∈ support ((impl' t).run s), I w.2)
    {α : Type} (oa : OracleComp spec α) (s : σ') (hs : I s) :
    (fun z : α × σ' => (z.1, f z.2)) <$> (simulateQ impl' oa).run s =
      (simulateQ impl oa).run (f s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, map_bind, ← hstep t s hs,
      bind_map_left]
    exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw => ih w.1 w.2 (hI t s hs w hw)

variable {S : Scheme} (H : HashShape S)

/-- **A hash query answered by the simulator is the lazily sampled oracle on its table.** -/
theorem simHash_tab (t : S.ιRO) (st : SimState H) :
    (fun r : S.roSpec.Range t × SimState H => (r.1, r.2.tab)) <$> (simHash H t).run st =
      (S.roSpec.randomOracle t).run st.tab := by
  change (fun r : S.roSpec.Range t × SimState H => (r.1, r.2.tab)) <$>
    (match st.tab t with
      | some u => pure (u, st)
      | none => _) = _
  cases ht : st.tab t with
  | some u =>
    rw [QueryImpl.withCaching_run_some _ ht]
    rfl
  | none =>
    rw [QueryImpl.withCaching_run_none _ ht]
    dsimp only
    rw [map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    rw [map_pure]
    rfl

/-- **A public operation of the scheme, run on the simulator's oracles, is the operation run
with the lazily sampled table**, the table read off the state. -/
theorem simBase_tab {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H) :
    (fun r : α × SimState H => (r.1, r.2.tab)) <$> (simulateQ (simBase H) oa).run st =
      schemeRun S oa st.tab :=
  simulateQ_run_map_state (simBase H) (unifFwdImpl S.roSpec + S.roSpec.randomOracle)
    (fun st => st.tab) (fun t s => by
      rcases t with n | t
      · change (fun r : _ × SimState H => (r.1, r.2.tab)) <$> ((fun a => (a, s)) <$>
          (liftM (unifSpec.query n) : ProbComp _)) =
          (liftM (unifSpec.query n) : ProbComp _) >>= fun u => pure (u, s.tab)
        rw [Functor.map_map, map_eq_bind_pure_comp]
        rfl
      · exact simHash_tab H t s) oa st

/-! ## The honest signer on the state of the simulator -/

variable (S) in
/-- What the honest signer keeps beside the state of the simulator: for each session, what
the honest party holds after round 1 of the current attempt (`Round1State`: the masks, their
commitments and the commitment hash). -/
abbrev Kept1 : Type := B32 → Option (Round1State S)

/-- The key the honest party signs with, from what the signer was told and the piece. -/
def keyOf (k : SimKey S) (p : S.Piece) : SigningKey S := ⟨k.rho, k.tr, k.pk, p⟩

/-- **The signing queries answered by the honest signer, on the state of the simulator**
(`Sim/Plan.md`, G1'). The rounds are those of the statement, run on the simulator's oracles:
`start` and `next` run `signRound1` (the masks are drawn, and the commitment hash of their
commitments is asked of the oracle), `round2` gives the commitments, `round3` runs
`signRound3` (the check of the three hashes, then the challenge and the response of each
slot), `finish` runs `combineGated`. What the party holds after round 1 is kept beside the
state. A phase `revealed` records no vectors found and no full response: this signer does not
use them. -/
def sign1 (p : S.Piece) : QueryImpl (signSpec S) (StateT (SimState H × Kept1 S) ProbComp) where
  toFun
    | .start sid msg ctx => fun x =>
      match x.1.key, x.1.sess sid with
      | some k, none => do
        let r ← (simulateQ (simBase H) (signRound1 S (keyOf k p) k.h)).run x.1
        pure (some r.1.cmt, ({ r.2 with
          sess := Function.update x.1.sess sid (some ⟨msg, ctx, 1, .committed r.1.cmt⟩) },
          Function.update x.2 sid (some r.1)))
      | _, _ => pure (none, x)
    | .next sid => fun x =>
      match x.1.key, x.1.sess sid with
      | some k, some sess =>
        if sess.attempt < S.maxAttempts then do
          let r ← (simulateQ (simBase H) (signRound1 S (keyOf k p) k.h)).run x.1
          pure (some r.1.cmt, ({ r.2 with
            sess := Function.update x.1.sess sid
              (some { sess with attempt := sess.attempt + 1, phase := .committed r.1.cmt }) },
            Function.update x.2 sid (some r.1)))
        else
          pure (none, ({ x.1 with
            sess := Function.update x.1.sess sid (some { sess with phase := .closed }) }, x.2))
      | _, _ => pure (none, x)
    | .round2 sid cmt => fun x =>
      match x.1.key, x.1.sess sid, x.2 sid with
      | some k, some ⟨msg, ctx, n, .committed _⟩, some r1 =>
        let cmts := Function.update cmt k.h r1.cmt
        pure (some r1.w, ({ x.1 with
          cmtSeen := cmts (k.h + 1) :: cmts (k.h + 2) :: x.1.cmtSeen
          sess := Function.update x.1.sess sid
            (some ⟨msg, ctx, n, .revealed cmts none r1.w (fun _ => none)⟩) }, x.2))
      | _, _, _ => pure (none, x)
    | .round3 sid w => fun x =>
      match x.1.key, x.1.sess sid, x.2 sid with
      | some k, some ⟨msg, ctx, n, .revealed cmts _ _ _⟩, some r1 => do
        let w' := Function.update w k.h r1.w
        let r ← (simulateQ (simBase H) (signRound3 S (keyOf k p) msg ctx r1.mask cmts w')).run x.1
        let ph : SimPhase S :=
          match r.1 with
          | some zs => .responded w' zs
          | none => .closed
        pure (r.1, ({ r.2 with
          sess := Function.update x.1.sess sid (some ⟨msg, ctx, n, ph⟩) }, x.2))
      | _, _, _ => pure (none, x)
    | .finish sid z => fun x =>
      match x.1.key, x.1.sess sid with
      | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ => do
        let r ← (simulateQ (simBase H)
          (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run x.1
        pure (r.1, ({ r.2 with
          sess := Function.update x.1.sess sid (some ⟨msg, ctx, n, .closed⟩) }, x.2))
      | _, _ => pure (none, x)

/-- **The honest signer as a signer of the simulated game** (`Sim/Plan.md`, G1'), with the
piece: its state is the state of the simulator and what the honest party holds after round 1
of each session. It answers the hash queries by lazy sampling on the table of the first, and
the signing queries by `sign1`. It is marked reducible so that its state is seen to be that
pair. -/
@[reducible] def sim1 (p : S.Piece) : SignSimulator S where
  St := SimState H × Kept1 S
  init := (SimState.init H, fun _ => none)
  ro := ⟨fun t x => (fun r => (r.1, (r.2, x.2))) <$> (simHash H t).run x.1⟩
  setup := fun h rho th pk => fun x =>
    pure ((), ({ x.1 with key := some ⟨h, rho, th, S.trOf pk, pk⟩ }, x.2))
  sign := sign1 H p
  failed := fun x => x.1.failed

/-- **The game G1'** (`Sim/Plan.md`, G1'), as one run: the ideal game with the honest signer
written on the state of the simulator. The first stage and the verification run on the
simulator's oracles, the second stage against the one handler `simRunImpl` of the signer
`sim1`. The flag of the state is not read: the adversary wins when its output verifies on a
pair for which no session was started. -/
def g1Run (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim1 H piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, ({ z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ }, fun _ => none))
  let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2.1
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed))

/-! ## The map onto the state of the ideal game -/

/-- Where the honest party stands in an attempt, read off the phase of the signer and what it
keeps of round 1. -/
def attOf : SimPhase S → Option (Round1State S) → AttemptState S
  | .committed _, some r1 => .committed r1
  | .revealed cmts _ _ _, some r1 => .revealed r1 cmts
  | .responded w z, _ => .responded w z
  | _, _ => .closed

/-- A session of the honest party, read off a session of the signer. -/
def sessOf (g : Option (SimSess S)) (a : Option (Round1State S)) : Option (Session S) :=
  g.map fun s => ⟨s.msg, s.ctx, s.attempt, attOf s.phase a⟩

/-- The sessions of the honest party, read off the state of the signer. -/
def sessFn (x : SimState H × Kept1 S) : B32 → Option (Session S) :=
  fun sid => sessOf (x.1.sess sid) (x.2 sid)

/-- **The state of the game G1 for a state of the game G1'**: the sessions of the honest
party with the pairs recorded as signed, and the table. -/
def proj1 (s : SimTrack S × (SimState H × Kept1 S)) : SignState S × S.roSpec.QueryCache :=
  (⟨sessFn H s.2, s.1.signed⟩, s.2.1.tab)

/-- A change of one session and of what is kept for it, seen through the map. -/
theorem sessFn_update (x x' : SimState H × Kept1 S) (sid : B32) (v : Option (SimSess S))
    (b : Option (Round1State S)) (hs : x'.1.sess = Function.update x.1.sess sid v)
    (ha : x'.2 = Function.update x.2 sid b) :
    sessFn H x' = Function.update (sessFn H x) sid (sessOf v b) := by
  funext sid'
  unfold sessFn
  rw [hs, ha]
  rcases eq_or_ne sid' sid with h | h
  · subst h
    rw [Function.update_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]

/-- The pairs recorded as signed after a signing query: a `start` on a session identifier
that has no session adds its pair. -/
def signedAfter (q : SignQuery S) (g : B32 → Option (SimSess S)) (l : List (S.Msg × S.Ctx)) :
    List (S.Msg × S.Ctx) :=
  match q with
  | .start sid msg ctx => if (g sid).isSome then l else (msg, ctx) :: l
  | _ => l

/-- **A `start` query of the honest signer, on the two states.** -/
theorem sign1_start (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (x : SimState H × Kept1 S) (l : List (S.Msg × S.Ctx)) (k : SimKey S)
    (hk : x.1.key = some k) :
    (fun r : Option B32 × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter (.start sid msg ctx) x.1.sess l⟩ : SignState S)),
          r.2.1.tab)) <$> (sign1 H p (.start sid msg ctx)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.start sid msg ctx)).run ⟨sessFn H x, l⟩)
        x.1.tab := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (sign1 H p (.start sid msg ctx)) _ = schemeRun S
    ((signImpl S k.h (keyOf k p) (.start sid msg ctx)) _) _
  unfold sign1 signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ss
  · dsimp only [Option.map_none, Option.isSome_none]
    rw [schemeRun_bind, ← simBase_tab H _ ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩,
      bind_map_left]
    erw [map_bind]
    refine bind_congr fun r => ?_
    erw [map_pure]
    exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
      (sessFn_update H _ _ sid (some ⟨msg, ctx, 1, .committed r.1.cmt⟩) (some r.1) rfl rfl)
      rfl)) rfl)
  · rfl

/-- **A `next` query of the honest signer, on the two states.** -/
theorem sign1_next (p : S.Piece) (sid : B32) (x : SimState H × Kept1 S)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.1.key = some k) :
    (fun r : Option B32 × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter (.next sid) x.1.sess l⟩ : SignState S)),
          r.2.1.tab)) <$> (sign1 H p (.next sid)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.next sid)).run ⟨sessFn H x, l⟩) x.1.tab := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (sign1 H p (.next sid)) _ = schemeRun S
    ((signImpl S k.h (keyOf k p) (.next sid)) _) _
  unfold sign1 signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ss
  · rfl
  · dsimp only [Option.map_some]
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [ite_eq_left hlt, ite_eq_left hlt, schemeRun_bind,
        ← simBase_tab H _ ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        (sessFn_update H _ _ sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed r.1.cmt }) (some r.1)
          rfl rfl) rfl)) rfl)
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      erw [map_pure]
      refine congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        ((sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, aux) _ sid
          (some { ss with phase := .closed }) (aux sid) rfl
          (Function.update_eq_self sid aux).symm).trans ?_) rfl)) rfl)
      cases aux sid <;> rfl

/-- **A `round2` query of the honest signer, on the two states.** -/
theorem sign1_round2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : SimState H × Kept1 S)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.1.key = some k) :
    (fun r : Option (Slot S → S.Rk) × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter (.round2 sid cmt) x.1.sess l⟩ : SignState S)),
          r.2.1.tab)) <$> (sign1 H p (.round2 sid cmt)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.round2 sid cmt)).run ⟨sessFn H x, l⟩)
        x.1.tab := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (sign1 H p (.round2 sid cmt)) _ = schemeRun S
    ((signImpl S k.h (keyOf k p) (.round2 sid cmt)) _) _
  unfold sign1 signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ha : aux sid with _ | r1
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _
      · dsimp only [Option.map_some, attOf]
        erw [map_pure]
        have hau : aux = Function.update aux sid (some r1) := by
          rw [← ha, Function.update_eq_self]
        exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
          (sessFn_update H _ _ sid
            (some ⟨m', c', n', .revealed (Function.update cmt k.h r1.cmt) none r1.w
              (fun _ => none)⟩) (some r1) rfl hau) rfl)) rfl)
      · rfl
      · rfl
      · rfl

/-- **A `round3` query of the honest signer, on the two states.** -/
theorem sign1_round3 (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (x : SimState H × Kept1 S) (l : List (S.Msg × S.Ctx)) (k : SimKey S)
    (hk : x.1.key = some k) :
    (fun r : Option (Slot S → Option S.Resp) × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter (.round3 sid w) x.1.sess l⟩ : SignState S)),
          r.2.1.tab)) <$> (sign1 H p (.round3 sid w)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.round3 sid w)).run ⟨sessFn H x, l⟩)
        x.1.tab := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (sign1 H p (.round3 sid w)) _ = schemeRun S
    ((signImpl S k.h (keyOf k p) (.round3 sid w)) _) _
  unfold sign1 signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ha : aux sid with _ | r1
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _ <;> rfl
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _
      · rfl
      · dsimp only [Option.map_some, attOf]
        rw [schemeRun_bind,
          ← simBase_tab H _ ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, bind_map_left]
        erw [map_bind]
        refine bind_congr fun r => ?_
        erw [map_pure]
        have hau : aux = Function.update aux sid (some r1) := by
          rw [← ha, Function.update_eq_self]
        rcases r with ⟨_ | zs, st1⟩
        · exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
            (sessFn_update H _ _ sid (some ⟨m', c', n', .closed⟩) (some r1) rfl hau) rfl)) rfl)
        · exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
            (sessFn_update H _ _ sid
              (some ⟨m', c', n', .responded (Function.update w k.h r1.w) zs⟩) (some r1) rfl hau)
            rfl)) rfl)
      · rfl
      · rfl

/-- **A `finish` query of the honest signer, on the two states.** -/
theorem sign1_finish (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (x : SimState H × Kept1 S) (l : List (S.Msg × S.Ctx)) (k : SimKey S)
    (hk : x.1.key = some k) :
    (fun r : Option S.Sig × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter (.finish sid zz) x.1.sess l⟩ : SignState S)),
          r.2.1.tab)) <$> (sign1 H p (.finish sid zz)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.finish sid zz)).run ⟨sessFn H x, l⟩)
        x.1.tab := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (sign1 H p (.finish sid zz)) _ = schemeRun S
    ((signImpl S k.h (keyOf k p) (.finish sid zz)) _) _
  unfold sign1 signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _
    · cases aux sid <;> rfl
    · cases aux sid <;> rfl
    · dsimp only [Option.map_some, attOf]
      rw [schemeRun_bind,
        ← simBase_tab H _ ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      refine congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        ((sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, aux) _ sid
          (some ⟨m', c', n', .closed⟩) (aux sid) rfl
          (Function.update_eq_self sid aux).symm).trans ?_) rfl)) rfl)
      cases aux sid <;> rfl
    · cases aux sid <;> rfl

/-- **A signing query of the honest signer, on the two states**, when the signer was told a
key: the step of G1', with the sessions read by `sessFn` and the table read off the state,
is the step of the honest party of the statement with the lazily sampled table. -/
theorem sign1_step (p : S.Piece) (q : SignQuery S) (x : SimState H × Kept1 S)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.1.key = some k) :
    (fun r : (signSpec S).Range q × (SimState H × Kept1 S) =>
        ((r.1, (⟨sessFn H r.2, signedAfter q x.1.sess l⟩ : SignState S)), r.2.1.tab)) <$>
        (sign1 H p q).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) q).run ⟨sessFn H x, l⟩) x.1.tab := by
  cases q with
  | start sid msg ctx => exact sign1_start H p sid msg ctx x l k hk
  | next sid => exact sign1_next H p sid x l k hk
  | round2 sid cmt => exact sign1_round2 H p sid cmt x l k hk
  | round3 sid w => exact sign1_round3 H p sid w x l k hk
  | finish sid z => exact sign1_finish H p sid z x l k hk

/-! ## What a step keeps -/

/-- The session identifier of a signing query. -/
def qsid : SignQuery S → B32
  | .start sid _ _ => sid
  | .next sid => sid
  | .round2 sid _ => sid
  | .round3 sid _ => sid
  | .finish sid _ => sid

/-- Whether a signing query is a `start`. -/
def isStartQ : SignQuery S → Bool
  | .start .. => true
  | _ => false

/-- The session identifiers used after a signing query: a `start` adds its own. -/
theorem after_used (tr : SimTrack S) (q : SignQuery S) (sid' : B32) :
    sid' ∈ (tr.after q).used ↔ sid' ∈ tr.used ∨ (isStartQ q = true ∧ sid' = qsid q) := by
  cases q with
  | start sid msg ctx =>
    unfold SimTrack.after
    dsimp only [isStartQ, qsid]
    by_cases h : sid ∈ tr.used
    · rw [ite_eq_left h]
      constructor
      · exact Or.inl
      · rintro (h' | ⟨-, rfl⟩)
        · exact h'
        · exact h
    · rw [ite_eq_right h, List.mem_cons]
      constructor
      · rintro (rfl | h')
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl h'
      · rintro (h' | ⟨-, rfl⟩)
        · exact Or.inr h'
        · exact Or.inl rfl
  | next sid => exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 Bool.false_ne_true⟩
  | round2 sid cmt => exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 Bool.false_ne_true⟩
  | round3 sid w => exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 Bool.false_ne_true⟩
  | finish sid z => exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 Bool.false_ne_true⟩

/-- The pairs recorded as signed by the record of the game are those the honest party
records, when the identifiers used are those that have a session. -/
theorem after_signed (tr : SimTrack S) (q : SignQuery S) (g : B32 → Option (SimSess S))
    (hI : ∀ sid, sid ∈ tr.used ↔ (g sid).isSome = true) :
    (tr.after q).signed = signedAfter q g tr.signed := by
  cases q with
  | start sid msg ctx =>
    unfold SimTrack.after signedAfter
    dsimp only
    by_cases h : sid ∈ tr.used
    · rw [ite_eq_left h, ite_eq_left ((hI sid).1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hI sid).2 h'))]
  | next sid => rfl
  | round2 sid cmt => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- **What a signing query of the honest signer does to the key and to the sessions.** The
key stays. Either the session of the query is written, and then it existed or the query is a
`start`; or the sessions stay, and then a `start` was refused: no key was told, or the session
existed. -/
theorem sign1_keeps (p : S.Piece) (q : SignQuery S) (x : SimState H × Kept1 S)
    (a : (signSpec S).Range q × (SimState H × Kept1 S))
    (ha : a ∈ support ((sign1 H p q).run x)) :
    a.2.1.key = x.1.key ∧
      ((∃ v, a.2.1.sess = Function.update x.1.sess (qsid q) (some v) ∧
          ((x.1.sess (qsid q)).isSome = true ∨ isStartQ q = true)) ∨
        (a.2.1.sess = x.1.sess ∧
          (isStartQ q = true → x.1.key = none ∨ (x.1.sess (qsid q)).isSome = true))) := by
  cases q with
  | start sid msg ctx =>
    change a ∈ support ((sign1 H p (.start sid msg ctx)) x) at ha
    unfold sign1 at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨simBase_key H _ _ _ hr, Or.inl ⟨_, rfl, Or.inr rfl⟩⟩
    · rename_i hne
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      refine ⟨rfl, Or.inr ⟨rfl, fun _ => ?_⟩⟩
      rcases hk : x.1.key with _ | k
      · exact Or.inl rfl
      · rcases hs : x.1.sess sid with _ | ss
        · exact absurd hs (hne k hk)
        · exact Or.inr (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)
  | next sid =>
    change a ∈ support ((sign1 H p (.next sid)) x) at ha
    unfold sign1 at ha
    dsimp only at ha
    split at ha
    · rename_i k ss hk hs
      split at ha
      · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ⟨simBase_key H _ _ _ hr, Or.inl ⟨_, rfl, Or.inl (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)⟩⟩
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ⟨rfl, Or.inl ⟨_, rfl, Or.inl (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | round2 sid cmt =>
    change a ∈ support ((sign1 H p (.round2 sid cmt)) x) at ha
    unfold sign1 at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n c0 r1 hk hs hau
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inl ⟨_, rfl, Or.inl (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | round3 sid w =>
    change a ∈ support ((sign1 H p (.round3 sid w)) x) at ha
    unfold sign1 at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n cm fd own z r1 hk hs hau
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨simBase_key H _ _ _ hr, Or.inl ⟨_, rfl, Or.inl (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | finish sid zz =>
    change a ∈ support ((sign1 H p (.finish sid zz)) x) at ha
    unfold sign1 at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n w zOwn hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨simBase_key H _ _ _ hr, Or.inl ⟨_, rfl, Or.inl (by change (x.1.sess sid).isSome = true; rw [hs]; rfl)⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩

/-- One query on the simulator's oracles leaves the sessions and the key as they are. -/
theorem simBase_step_keeps (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (r : (unifSpec + S.roSpec).Range t × SimState H) (hr : r ∈ support ((simBase H t).run st)) :
    r.2.sess = st.sess ∧ r.2.key = st.key := by
  rcases t with n | t
  · change r ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact ⟨rfl, rfl⟩
  · exact ⟨simHash_sess H t st r hr, simHash_key H t st r hr⟩

/-- One query on the simulator's oracles is the query with the lazily sampled table. -/
theorem simBase_query_tab (t : (unifSpec + S.roSpec).Domain) (st : SimState H) :
    (fun r : (unifSpec + S.roSpec).Range t × SimState H => (r.1, r.2.tab)) <$>
        (simBase H t).run st =
      schemeRun S (liftM ((unifSpec + S.roSpec).query t) : SchemeComp S _) st.tab := by
  rw [← simBase_tab]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

/-- The oracles of the game G1' are the simulator's oracles, with what is kept beside. -/
theorem sim1_base (p : S.Piece) (t : (unifSpec + S.roSpec).Domain) (x : SimState H × Kept1 S) :
    ((sim1 H p).base t).run x = (fun r => (r.1, (r.2, x.2))) <$> (simBase H t).run x.1 := by
  rcases t with n | t
  · change (fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _) =
      (fun r => (r.1, (r.2, x.2))) <$> ((fun a => (a, x.1)) <$>
        (liftM (unifSpec.query n) : ProbComp _))
    rw [Functor.map_map]
  · rfl

/-- **The invariant of the game G1'**: the signer was told the key `k₀`, and the session
identifiers the record of the game holds as used are those that have a session. -/
def Inv1 (k₀ : SimKey S) (s : SimTrack S × (SimState H × Kept1 S)) : Prop :=
  s.2.1.key = some k₀ ∧ ∀ sid, sid ∈ s.1.used ↔ (s.2.1.sess sid).isSome = true

/-- **Every query of the adversary keeps the invariant of G1'.** -/
theorem sim1_inv (p : S.Piece) (k₀ : SimKey S) (t : (IdealSpec S).Domain)
    (s : SimTrack S × (SimState H × Kept1 S)) (hs : Inv1 H k₀ s)
    (w : (IdealSpec S).Range t × (SimTrack S × (SimState H × Kept1 S)))
    (hw : w ∈ support ((simRunImpl (sim1 H p) t).run s)) : Inv1 H k₀ w.2 := by
  rcases t with t | q
  · change w ∈ support (flatSt <$> (((sim1 H p).base t).run s.2 >>= fun a =>
      pure ((a.1, s.1), a.2))) at hw
    rw [support_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [sim1_base, support_map] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨h1, h2⟩ := simBase_step_keeps H t s.2.1 r hr
    rw [hy]
    refine ⟨h2.trans hs.1, fun sid => ?_⟩
    change sid ∈ s.1.used ↔ (r.2.sess sid).isSome = true
    rw [h1]
    exact hs.2 sid
  · change w ∈ support (flatSt <$> ((sign1 H p q).run s.2 >>= fun a =>
      pure ((a.1, s.1.after q), a.2))) at hw
    rw [support_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨hkey, hsess⟩ := sign1_keeps H p q s.2 a ha
    rw [hy]
    refine ⟨hkey.trans hs.1, fun sid => ?_⟩
    change sid ∈ (s.1.after q).used ↔ (a.2.1.sess sid).isSome = true
    rw [after_used]
    rcases hsess with ⟨v, hv, hor⟩ | ⟨hv, hst⟩
    · rw [hv]
      rcases eq_or_ne sid (qsid q) with h | h
      · subst h
        rw [Function.update_self]
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        rcases hor with h' | h'
        · exact Or.inl ((hs.2 _).2 h')
        · exact Or.inr ⟨h', rfl⟩
      · rw [Function.update_of_ne h]
        exact ⟨fun h' => h'.elim (hs.2 sid).1 fun h'' => absurd h''.2 h,
          fun h' => Or.inl ((hs.2 sid).2 h')⟩
    · rw [hv]
      refine ⟨fun h' => h'.elim (hs.2 sid).1 fun h'' => ?_, fun h' => Or.inl ((hs.2 sid).2 h')⟩
      rcases hst h''.1 with hn | hsome
      · rw [hs.1] at hn
        cases hn
      · rw [h''.2]
        exact hsome

/-- **One query of the adversary in G1' and in G1**, on the states of the invariant: the step
of G1', seen through `proj1`, is the step of the honest signer with the lazily sampled
table. -/
theorem sim1_step (p : S.Piece) (k₀ : SimKey S) (t : (IdealSpec S).Domain)
    (s : SimTrack S × (SimState H × Kept1 S)) (hs : Inv1 H k₀ s) :
    (fun w : (IdealSpec S).Range t × (SimTrack S × (SimState H × Kept1 S)) =>
        (w.1, proj1 H w.2)) <$> (simRunImpl (sim1 H p) t).run s =
      (idealRunImpl S k₀.h (keyOf k₀ p) t).run (proj1 H s) := by
  rcases t with t | q
  · have e : (idealImpl S k₀.h (keyOf k₀ p) (Sum.inl t)).run (proj1 H s).1 =
        (liftM ((unifSpec + S.roSpec).query t) : SchemeComp S _) >>= fun u =>
          pure (u, (proj1 H s).1) := rfl
    change _ <$> (flatSt <$> (((sim1 H p).base t).run s.2 >>= fun a =>
      pure ((a.1, s.1), a.2))) = flatSt <$> schemeRun S
        ((idealImpl S k₀.h (keyOf k₀ p) (Sum.inl t)).run (proj1 H s).1) s.2.1.tab
    rw [e, schemeRun_bind, ← simBase_query_tab, sim1_base]
    simp only [map_bind, bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
    obtain ⟨h1, -⟩ := simBase_step_keeps H t s.2.1 r hr
    rw [schemeRun_pure, map_pure, map_pure]
    refine congrArg pure (Prod.ext rfl (Prod.ext (congrArg₂ SignState.mk ?_ rfl) rfl))
    funext sid
    change sessOf (r.2.sess sid) (s.2.2 sid) = sessOf (s.2.1.sess sid) (s.2.2 sid)
    rw [h1]
  · have e := sign1_step H p q s.2 s.1.signed k₀ hs.1
    change _ <$> (flatSt <$> ((sign1 H p q).run s.2 >>= fun a =>
      pure ((a.1, s.1.after q), a.2))) = flatSt <$> schemeRun S
        ((signImpl S k₀.h (keyOf k₀ p) q).run ⟨sessFn H s.2, s.1.signed⟩) s.2.1.tab
    rw [← e]
    simp only [Functor.map_map, map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun a => ?_
    refine congrArg pure (Prod.ext rfl (Prod.ext (congrArg₂ SignState.mk rfl ?_) rfl))
    exact after_signed s.1 q s.2.1.sess hs.2

/-- **The second stage and the verification, in G1 and in G1'**, from a state of the
simulator with no session, whatever the key the signer is told. -/
theorem g1_tail (A : IdealAdversary S) (th : S.Rk) (pk : S.PK) (k₀ : SimKey S) (piece : S.Piece)
    (st : A.St) (z : SimState H) (hsess : z.sess = fun _ => none) :
    ((simulateQ (idealRunImpl S k₀.h (keyOf k₀ piece)) (A.main st th pk)).run
        (SignState.init S, z.tab) >>= fun y =>
      schemeRun S (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed))) =
    ((simulateQ (simRunImpl (sim1 H piece)) (A.main st th pk)).run
        (⟨[], []⟩, ({ z with key := some k₀ }, fun _ => none)) >>= fun y =>
      (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2.1 >>=
        fun v => pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed))) := by
  have hI : Inv1 H k₀ (⟨[], []⟩, ({ z with key := some k₀ }, fun _ => none)) :=
    ⟨rfl, fun sid => by
      change sid ∈ ([] : List B32) ↔ (z.sess sid).isSome = true
      rw [hsess]
      exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h Bool.false_ne_true⟩⟩
  have hinit : proj1 H (⟨[], []⟩, ({ z with key := some k₀ }, fun _ => none)) =
      (SignState.init S, z.tab) := by
    refine Prod.ext (congrArg₂ SignState.mk ?_ rfl) rfl
    funext sid
    change sessOf (z.sess sid) none = none
    rw [hsess]
    rfl
  have hrun := simulateQ_run_map_state_src (simRunImpl (sim1 H piece))
    (idealRunImpl S k₀.h (keyOf k₀ piece)) (proj1 H) (Inv1 H k₀)
    (fun t s hs => sim1_step H piece k₀ t s hs)
    (fun t s hs w hw => sim1_inv H piece k₀ t s hs w hw)
    (A.main st th pk) _ hI
  rw [hinit] at hrun
  rw [← hrun, bind_map_left]
  refine bind_congr fun y => ?_
  have hv := simBase_tab H (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2.1
  change (schemeRun S (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2.1.tab >>= _) = _
  rw [← hv, bind_map_left]
  rfl

/-- **The game G1 is the game G1'** (`Sim/Plan.md`, G1'): the run of the adversary against
the honest signer of the statement with the lazily sampled table, and its run against the
honest signer written on the state of the simulator, are one program. No hypothesis. -/
theorem idealRun_eq_g1Run (A : IdealAdversary S) : idealRun S A = g1Run H A := by
  unfold idealRun g1Run
  refine bind_congr fun rho => ?_
  rw [show (∅ : S.roSpec.QueryCache) = (SimState.init H).tab from rfl, ← simBase_tab,
    bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
  refine bind_congr fun piece => ?_
  exact g1_tail H A (S.partialKey rho piece)
    (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
    ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ piece z.1.2 z.2
    (simBase_sess H _ _ z hz)

/-- **The ideal advantage is the probability of `true` in the game G1'** (`Sim/Plan.md`,
G1'). -/
theorem idealAdvantage_eq_g1Run (A : IdealAdversary S) :
    idealAdvantage S A = Pr{let b ← g1Run H A}[b = true] := by
  rw [idealAdvantage_eq_idealRun, idealRun_eq_g1Run H]

end Group101Proof
