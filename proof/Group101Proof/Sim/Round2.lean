import Group101Proof.Sim.Games
import Group101Proof.Proof.LogGame

/-!
# The response at round 2

`Sim/Plan.md`, section 5, hop G6 (the paper's Appendix G, Games 6 and 7). The game before the
hop, `g5Run`, is the run of the adversary against the signer `sim5`, which holds the piece:
at `round2` it draws a seed and a mask for each slot, gives the commitment of the mask as the
vector of the slot, and keeps the seeds and the masks; at `round3` it computes the full
response from the challenge of the seed, the piece and the mask, tests it, and sends its
part. The game after the hop is `g6Run` of `Sim/Games.lean`: the full response is computed
at `round2` and the vector is computed back from it.

* `simulateQ_run_map_state_inv`: a run seen through a map on its state, on the states of an
  invariant;
* `simSignD_key`, `drawSim_key`: no query changes the key the signer was told;
* `sign5`, `sim5`, `g5Run`: the signer and the game before the hop;
* `fillState`: the state of G6 for a state of G5, the tested full responses computed from
  the seeds and masks kept;
* `sign5_start`, `sign5_next`, `sign5_round2`, `sign5_round3`, `sign5_finish`, `sign5_fill`,
  `sim5_step`: each step of G5, seen through `fillState`, is the step of G6. The `round2`
  step needs that the key the signer was told is the key of the piece, and uses the
  linearity of the commitment (`RejShape.commit_zOf`);
* `g5Run_eq_g6Run`: the two games are one program.

The hop is not taken from `slot_real_eq` of `Sim/Slots.lean`, which is the same fact for one
slot whose response is computed where its mask is drawn: here the response is computed at a
later query than the mask, so the fact is proven for the states.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A run seen through a map on its state, on the states of an invariant.** `f` maps the
states of `impl'` onto the states of `impl`. On the states whose image satisfies `J`, which
every step of `impl` keeps, a step of `impl'` with `f` applied to the state it ends in is the
step of `impl` from the mapped state. Then the run of `impl'`, mapped, is the run of `impl`. -/
theorem simulateQ_run_map_state_inv {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ' σ : Type}
    (impl' : QueryImpl spec (StateT σ' ProbComp)) (impl : QueryImpl spec (StateT σ ProbComp))
    (f : σ' → σ) (J : σ → Prop)
    (hstep : ∀ t s, J (f s) →
      (fun w : spec.Range t × σ' => (w.1, f w.2)) <$> (impl' t).run s = (impl t).run (f s))
    (hJ : ∀ t k, J k → ∀ w ∈ support ((impl t).run k), J w.2)
    {α : Type} (oa : OracleComp spec α) (s : σ') (hs : J (f s)) :
    (fun z : α × σ' => (z.1, f z.2)) <$> (simulateQ impl' oa).run s =
      (simulateQ impl oa).run (f s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, map_bind, ← hstep t s hs,
      bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun w hw => ih w.1 w.2 ?_
    refine hJ t (f s) hs (w.1, f w.2) ?_
    rw [← hstep t s hs, support_map]
    exact ⟨w, hw, rfl⟩

variable {S : Scheme} (H : HashShape S) (F : RejShape S)

/-- The first message of an attempt leaves the key as it is. -/
theorem freshCmt_key (st : SimState H) (z : B32 × SimState H)
    (hz : z ∈ support ((freshCmt H).run st)) : z.2.key = st.key := by
  obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

/-- A hash query leaves the key as it is. -/
theorem simHash_key (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : z.2.key = st.key := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

/-- A public operation of the scheme, run on the simulator's oracles, leaves the key as it
is. -/
theorem simBase_key {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) :
    z.2.key = st.key := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [ih w.1 w.2 hz]
    rcases t with n | t
    · change w ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      rfl
    · exact simHash_key H t st w hw

/-- Answers written into the table leave the key as it is. -/
theorem foldl_writeAt_key {β : Type} (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) :
    (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st).key = st.key := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih]; rfl

/-- **A signing query leaves the key as it is**, for every slot draw. -/
theorem simSignD_key (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (q : SignQuery S)
    (st : SimState H) (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSignD H F D q).run st)) : z.2.key = st.key := by
  cases q with
  | start sid msg ctx =>
    change z ∈ support ((simSignD H F D (.start sid msg ctx)) st) at hz
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · obtain ⟨⟨c, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact freshCmt_key H st _ hw
  | next sid =>
    change z ∈ support ((simSignD H F D (.next sid)) st) at hz
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · split at hz
      · obtain ⟨⟨c, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        exact freshCmt_key H st _ hw
      · rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
  | round2 sid cmt =>
    change z ∈ support ((simSignD H F D (.round2 sid cmt)) st) at hz
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · split at hz
      · obtain ⟨d, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨⟨a, st2⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have h2 := simHash_key H _ _ _ hw
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        exact (foldl_writeAt_key H _ _ _ _).trans h2
      · obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        rfl
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  | round3 sid w =>
    change z ∈ support ((simSignD H F D (.round3 sid w)) st) at hz
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · obtain ⟨⟨ok, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 := simBase_key H _ st _ hw
      dsimp only at hz
      repeat' split at hz
      all_goals
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        exact h1
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  | finish sid zz =>
    change z ∈ support ((simSignD H F D (.finish sid zz)) st) at hz
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · obtain ⟨⟨sig, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 := simBase_key H _ st _ hw
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact h1
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

/-- **A query of the adversary leaves the key as it is**, against a signer with any slot
draw. -/
theorem drawSim_key (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (drawSim H F D) t).run s)) : z.2.2.key = s.2.key := by
  rcases t with (n | t) | q
  · change z ∈ support (flatSt <$> ((fun a => (a, s.2)) <$>
      (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [support_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    rw [hy]
    rfl
  · change z ∈ support (flatSt <$> ((simHash H t).run s.2 >>= fun a =>
      pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact simHash_key H t s.2 w hw
  · change z ∈ support (flatSt <$> ((simSignD H F D q).run s.2 >>=
      fun a => pure ((a.1, s.1.after q), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact simSignD_key H F _ q s.2 w hw

/-! ## The signer that keeps the mask until round 3 -/

/-- What the signer of the game G5 keeps of an attempt between its rounds 2 and 3, for each
session: the seed and the mask of each slot. -/
abbrev Kept (H : HashShape S) : Type := B32 → Option (Slot S → H.Seed × S.Mask)

/-- The full response of a slot to the challenge of its seed, with the piece and the mask,
tested. -/
def testZ (p : S.Piece) (a : H.Seed × S.Mask) : Option S.Mask :=
  if F.acc (F.zOf (H.ball a.1) p a.2) then some (F.zOf (H.ball a.1) p a.2) else none

/-- A session with the tested full responses computed from what is kept, where the session
waits for its round 3 with the vectors of the two other parties found. -/
def fillSess (p : S.Piece) (a : Option (Slot S → H.Seed × S.Mask)) :
    Option (SimSess S) → Option (SimSess S)
  | some ⟨msg, ctx, n, .revealed cmts (some ws) own _⟩ =>
    some ⟨msg, ctx, n, .revealed cmts (some ws) own
      (fun s => a.bind fun a => testZ H F p (a s))⟩
  | x => x

/-- The sessions with the tested full responses computed from what is kept. -/
def fillFn (p : S.Piece) (aux : Kept H) (g : B32 → Option (SimSess S)) :
    B32 → Option (SimSess S) :=
  fun sid => fillSess H F p (aux sid) (g sid)

/-- A state with its sessions changed by `φ`. -/
def mapSess (φ : (B32 → Option (SimSess S)) → B32 → Option (SimSess S)) (st : SimState H) :
    SimState H :=
  { st with sess := φ st.sess }

/-- **The state of the game G6 for a state of the game G5**: the tested full responses are
computed from the seeds and masks kept. -/
def fillState (p : S.Piece) (x : SimState H × Kept H) : SimState H :=
  mapSess H (fillFn H F p x.2) x.1

/-- A slot draw for the queries that draw no slot. -/
def nullDraw : ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  (fun seed => (seed, none, 0)) <$> ($ᵗ H.Seed : ProbComp H.Seed)

/-- The draw of one slot in the game G5: a seed and a mask. -/
def maskDraw : ProbComp (H.Seed × S.Mask) := do
  let seed ← ($ᵗ H.Seed : ProbComp H.Seed)
  let m ← S.sampleMask
  pure (seed, m)

/-- **The signing queries in the game G5** (`Sim/Plan.md`, G5): the signer holds the piece.
At `round2`, where the vectors of the two other parties are found, it draws a seed and a
mask for each slot, gives the commitment of the mask as the vector of the slot, and keeps
the seeds and the masks. At `round3` it computes the full response of each slot from the
challenge of the seed kept, the piece and the mask kept, tests it, and sends its part. Every
other step is the step of `simSignD`, which draws no slot there. -/
def sign5 (p : S.Piece) : QueryImpl (signSpec S) (StateT (SimState H × Kept H) ProbComp) where
  toFun
    | .round2 sid cmt => fun x =>
      match x.1.key, x.1.sess sid with
      | some k, some ⟨_, _, _, .committed own⟩ =>
        match findVec H x.1 k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)),
            findVec H x.1 k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) with
        | some _, some _ => do
          let d ← finMapM S.slots (fun _ => maskDraw H)
          let r ← (simSignD H F (fun s => pure ((d s).1, none, S.commit k.rho (d s).2))
            (.round2 sid cmt)).run x.1
          pure (r.1, (r.2, Function.update x.2 sid (some d)))
        | _, _ => (fun r => (r.1, (r.2, x.2))) <$>
          (simSignD H F (fun _ => nullDraw H) (.round2 sid cmt)).run x.1
      | _, _ => (fun r => (r.1, (r.2, x.2))) <$>
        (simSignD H F (fun _ => nullDraw H) (.round2 sid cmt)).run x.1
    | .round3 sid w => fun x => (fun r => (r.1, (r.2, x.2))) <$>
      (simSignD H F (fun _ => nullDraw H) (.round3 sid w)).run
        (mapSess H (fun g => Function.update g sid (fillSess H F p (x.2 sid) (g sid))) x.1)
    | .start sid msg ctx => fun x => (fun r => (r.1, (r.2, x.2))) <$>
      (simSignD H F (fun _ => nullDraw H) (.start sid msg ctx)).run x.1
    | .next sid => fun x => (fun r => (r.1, (r.2, x.2))) <$>
      (simSignD H F (fun _ => nullDraw H) (.next sid)).run x.1
    | .finish sid z => fun x => (fun r => (r.1, (r.2, x.2))) <$>
      (simSignD H F (fun _ => nullDraw H) (.finish sid z)).run x.1

/-- A change of one session, seen through the tested full responses. -/
theorem fillFn_update (p : S.Piece) (aux : Kept H) (g : B32 → Option (SimSess S)) (sid : B32)
    (v : Option (SimSess S)) :
    fillFn H F p aux (Function.update g sid v) =
      Function.update (fillFn H F p aux g) sid (fillSess H F p (aux sid) v) := by
  funext sid'
  unfold fillFn
  rcases eq_or_ne sid' sid with h | h
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- A change of one session and of what is kept for it, seen through the tested full
responses. -/
theorem fillFn_update_both (p : S.Piece) (aux : Kept H) (g : B32 → Option (SimSess S))
    (sid : B32) (a : Option (Slot S → H.Seed × S.Mask)) (v : Option (SimSess S)) :
    fillFn H F p (Function.update aux sid a) (Function.update g sid v) =
      Function.update (fillFn H F p aux g) sid (fillSess H F p a v) := by
  funext sid'
  unfold fillFn
  rcases eq_or_ne sid' sid with h | h
  · subst h
    rw [Function.update_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]

/-- A session that waits for its `round2` is one that did so before the responses were
computed. -/
theorem fillSess_eq_committed (p : S.Piece) (a : Option (Slot S → H.Seed × S.Mask))
    (v : Option (SimSess S)) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (h : fillSess H F p a v = some ⟨msg, ctx, n, .committed c⟩) :
    v = some ⟨msg, ctx, n, .committed c⟩ := by
  rcases v with _ | ⟨m', c', n', ph⟩
  · exact h
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _
    · exact h
    · exact h
    · cases h
    · exact h
    · exact h

/-- The first message of an attempt does not read the sessions. -/
theorem freshCmt_mapSess (φ : (B32 → Option (SimSess S)) → B32 → Option (SimSess S))
    (st : SimState H) :
    (freshCmt H).run (mapSess H φ st) =
      (fun r => (r.1, mapSess H φ r.2)) <$> (freshCmt H).run st := by
  change (($ᵗ B32 : ProbComp B32) >>= fun c => pure (c, _)) =
    (fun r => (r.1, mapSess H φ r.2)) <$> (($ᵗ B32 : ProbComp B32) >>= fun c => pure (c, _))
  rw [map_bind]
  rfl

/-- A hash query does not read the sessions. -/
theorem simHash_mapSess (φ : (B32 → Option (SimSess S)) → B32 → Option (SimSess S))
    (t : S.ιRO) (st : SimState H) :
    (fun r : S.roSpec.Range t × SimState H => (r.1, mapSess H φ r.2)) <$> (simHash H t).run st =
      (simHash H t).run (mapSess H φ st) := by
  change (fun r : S.roSpec.Range t × SimState H => (r.1, mapSess H φ r.2)) <$>
    (match st.tab t with
      | some u => pure (u, st)
      | none => _) = (match st.tab t with
      | some u => pure (u, mapSess H φ st)
      | none => _)
  cases st.tab t with
  | some u => rfl
  | none =>
    dsimp only
    rw [map_bind]
    rfl

/-- A public operation of the scheme, run on the simulator's oracles, does not read the
sessions. -/
theorem simBase_mapSess (φ : (B32 → Option (SimSess S)) → B32 → Option (SimSess S))
    {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H) :
    (fun r : α × SimState H => (r.1, mapSess H φ r.2)) <$> (simulateQ (simBase H) oa).run st =
      (simulateQ (simBase H) oa).run (mapSess H φ st) :=
  simulateQ_run_map_state (simBase H) (simBase H) (mapSess H φ) (fun t s => by
    rcases t with n | t
    · change (fun r => (r.1, mapSess H φ r.2)) <$> ((fun a => (a, s)) <$>
        (liftM (unifSpec.query n) : ProbComp _)) = (fun a => (a, mapSess H φ s)) <$>
        (liftM (unifSpec.query n) : ProbComp _)
      rw [Functor.map_map]
    · exact simHash_mapSess H φ t s) oa st

/-! ### The queries, one by one -/

/-- **A `start` query in G5 and in G6.** -/
theorem sign5_start (rho : B32) (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (x : SimState H × Kept H) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p (.start sid msg ctx)).run x =
      (simSignD H F (fun _ => draw6 H F rho p) (.start sid msg ctx)).run (fillState H F p x) := by
  change (fun r => (r.1, fillState H F p r.2)) <$> ((fun r => (r.1, (r.2, x.2))) <$>
    (simSignD H F (fun _ => nullDraw H) (.start sid msg ctx)) x.1) =
    (simSignD H F (fun _ => draw6 H F rho p) (.start sid msg ctx)) (fillState H F p x)
  unfold simSignD
  dsimp only
  change _ = match fillSess H F p (x.2 sid) (x.1.sess sid) with
    | some _ => _
    | none => _
  rcases hs : x.1.sess sid with _ | ⟨m', c', n', ph⟩
  · dsimp only [fillSess]
    change _ = ((freshCmt H).run (mapSess H _ x.1) >>= _)
    rw [freshCmt_mapSess, bind_map_left, Functor.map_map, map_bind]
    refine bind_congr fun r => ?_
    rw [map_pure]
    refine congrArg pure (Prod.ext rfl ?_)
    dsimp only [fillState, mapSess]
    rw [fillFn_update]
    rfl
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _ <;> rfl

/-- **A `next` query in G5 and in G6.** -/
theorem sign5_next (rho : B32) (p : S.Piece) (sid : B32) (x : SimState H × Kept H) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p (.next sid)).run x =
      (simSignD H F (fun _ => draw6 H F rho p) (.next sid)).run (fillState H F p x) := by
  change (fun r => (r.1, fillState H F p r.2)) <$> ((fun r => (r.1, (r.2, x.2))) <$>
    (simSignD H F (fun _ => nullDraw H) (.next sid)) x.1) =
    (simSignD H F (fun _ => draw6 H F rho p) (.next sid)) (fillState H F p x)
  unfold simSignD
  dsimp only
  change _ = match fillSess H F p (x.2 sid) (x.1.sess sid) with
    | none => _
    | some _ => _
  rcases hs : x.1.sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _ <;>
    · dsimp only [fillSess]
      by_cases hlt : n' < S.maxAttempts
      · rw [if_pos hlt, if_pos hlt]
        change _ = ((freshCmt H).run (mapSess H _ x.1) >>= _)
        rw [freshCmt_mapSess, bind_map_left, Functor.map_map, map_bind]
        refine bind_congr fun r => ?_
        rw [map_pure]
        refine congrArg pure (Prod.ext rfl ?_)
        dsimp only [fillState, mapSess]
        rw [fillFn_update]
        rfl
      · rw [if_neg hlt, if_neg hlt, map_pure, map_pure]
        refine congrArg pure (Prod.ext rfl ?_)
        dsimp only [fillState, mapSess]
        rw [fillFn_update]
        rfl

/-- Computing the tested full responses of a session twice is computing them once. -/
theorem fillFn_patch (p : S.Piece) (aux : Kept H) (g : B32 → Option (SimSess S)) (sid : B32)
    (v : Option (SimSess S)) (hv : g sid = v) :
    fillFn H F p aux (Function.update g sid (fillSess H F p (aux sid) v)) =
      fillFn H F p aux g := by
  funext sid'
  unfold fillFn
  rcases eq_or_ne sid' sid with h | h
  · subst h
    rw [Function.update_self, hv]
    rcases v with _ | ⟨m', c', n', ph⟩
    · rfl
    · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rw [Function.update_of_ne h]

/-- **A `finish` query in G5 and in G6.** -/
theorem sign5_finish (rho : B32) (p : S.Piece) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) (x : SimState H × Kept H) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p (.finish sid zz)).run x =
      (simSignD H F (fun _ => draw6 H F rho p) (.finish sid zz)).run (fillState H F p x) := by
  change (fun r => (r.1, fillState H F p r.2)) <$> ((fun r => (r.1, (r.2, x.2))) <$>
    (simSignD H F (fun _ => nullDraw H) (.finish sid zz)) x.1) =
    (simSignD H F (fun _ => draw6 H F rho p) (.finish sid zz)) (fillState H F p x)
  unfold simSignD
  dsimp only
  change _ = match x.1.key, fillSess H F p (x.2 sid) (x.1.sess sid) with
    | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ => _
    | _, _ => _
  rcases hk : x.1.key with _ | k <;> rcases hs : x.1.sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w, z⟩ | _
    · rfl
    · rfl
    · rfl
    · dsimp only [fillSess]
      change _ = ((simulateQ (simBase H) _).run (mapSess H _ x.1) >>= _)
      rw [← simBase_mapSess, bind_map_left, Functor.map_map, map_bind]
      refine bind_congr fun r => ?_
      rw [map_pure]
      refine congrArg pure (Prod.ext rfl ?_)
      dsimp only [fillState, mapSess]
      rw [fillFn_update]
      rfl
    · rfl

/-- **A `round3` query in G5 and in G6.** In G5 the tested full responses of the session are
computed at this query, from the seeds and the masks kept. -/
theorem sign5_round3 (rho : B32) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (x : SimState H × Kept H) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p (.round3 sid w)).run x =
      (simSignD H F (fun _ => draw6 H F rho p) (.round3 sid w)).run (fillState H F p x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  change (fun r => (r.1, fillState H F p r.2)) <$> ((fun r => (r.1, (r.2, aux))) <$>
    (simSignD H F (fun _ => nullDraw H) (.round3 sid w))
      (mapSess H (fun g => Function.update g sid (fillSess H F p (aux sid) (g sid)))
        ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩)) =
    (simSignD H F (fun _ => draw6 H F rho p) (.round3 sid w))
      (fillState H F p (⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux))
  unfold simSignD
  dsimp only [mapSess, fillState, fillFn]
  rw [Function.update_self]
  have hdef : ∀ v : Option (SimSess S), sess sid = v →
      (fun r : Option (Slot S → Option S.Resp) × SimState H × Kept H =>
          (r.1, fillState H F p r.2)) <$>
        ((fun r : Option (Slot S → Option S.Resp) × SimState H => (r.1, (r.2, aux))) <$>
          (pure (none, ⟨tab, asked, cmtSeen, muSeen, key,
            Function.update sess sid (fillSess H F p (aux sid) v), failed⟩) : ProbComp _)) =
        pure (none, ⟨tab, asked, cmtSeen, muSeen, key,
          fun sid => fillSess H F p (aux sid) (sess sid), failed⟩) := by
    intro v hv
    rw [map_pure, map_pure]
    refine congrArg pure (Prod.ext rfl ?_)
    dsimp only [fillState, mapSess]
    rw [fillFn_patch H F p aux sess sid v hv]
    rfl
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · exact hdef _ hs
  · rcases ph with c0 | ⟨cm, (_ | ws), own, z⟩ | ⟨w0, z⟩ | _ <;> exact hdef _ hs
  · exact hdef _ hs
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w0, z⟩ | _
    · exact hdef _ hs
    · have hfs : ∃ z', fillSess H F p (aux sid) (some ⟨m', c', n', .revealed cm found own z⟩) =
          some ⟨m', c', n', .revealed cm found own z'⟩ := by
        rcases found with _ | ws
        · exact ⟨z, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨z', hz'⟩ := hfs
      rw [hz']
      dsimp only
      change (fun r : Option (Slot S → Option S.Resp) × SimState H × Kept H =>
          (r.1, fillState H F p r.2)) <$>
        ((fun r : Option (Slot S → Option S.Resp) × SimState H => (r.1, (r.2, aux))) <$>
        ((simulateQ (simBase H) _).run (mapSess H (fun g => Function.update g sid _)
          ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩) >>= _)) =
        ((simulateQ (simBase H) _).run (mapSess H (fillFn H F p aux)
          ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩) >>= _)
      rw [← simBase_mapSess, ← simBase_mapSess]
      erw [bind_map_left, bind_map_left]
      rw [Functor.map_map]
      erw [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨ok, st1⟩
      dsimp only [mapSess]
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]
        erw [map_pure]
        refine congrArg pure (Prod.ext rfl ?_)
        dsimp only [fillState, mapSess]
        rw [Function.update_idem, fillFn_update]
        rfl
      · simp only [↓reduceIte]
        rcases found with _ | ws
        · dsimp only
          erw [map_pure]
          refine congrArg pure (Prod.ext rfl ?_)
          dsimp only [fillState, mapSess]
          rw [Function.update_idem, fillFn_update]
          rfl
        · dsimp only
          by_cases hw : Function.update w k.h own = ws
          · rw [if_pos hw, if_pos hw]
            erw [map_pure]
            refine congrArg pure (Prod.ext rfl ?_)
            dsimp only [fillState, mapSess]
            rw [Function.update_idem, fillFn_update]
            rfl
          · rw [if_neg hw, if_neg hw]
            erw [map_pure]
            refine congrArg pure (Prod.ext rfl ?_)
            dsimp only [fillState, mapSess]
            rw [Function.update_idem, fillFn_update]
            rfl
    · exact hdef _ hs
    · exact hdef _ hs

/-! ### The `round2` query -/

/-- Draws that are given values are the values. -/
theorem finMapM_pure {α : Type} : ∀ (n : ℕ) (f : Fin n → α),
    finMapM n (fun i => (pure (f i) : ProbComp α)) = pure f
  | 0, f => by
    change (pure Fin.elim0 : ProbComp _) = pure f
    exact congrArg pure (funext fun i => i.elim0)
  | n + 1, f => by
    change (pure (f 0) >>= fun a => finMapM n (fun i => (pure (f i.succ) : ProbComp α)) >>=
      fun rest => pure (Fin.cons (α := fun _ => α) a rest)) = pure f
    rw [pure_bind, finMapM_pure n (fun i => f i.succ), pure_bind]
    exact congrArg pure (Fin.cons_self_tail f)

/-- Draws seen through a function are the draws, seen through it slot by slot. -/
theorem finMapM_map {α β : Type} (g : α → β) : ∀ (n : ℕ) (f : Fin n → ProbComp α),
    finMapM n (fun i => g <$> f i) = (fun d i => g (d i)) <$> finMapM n f
  | 0, f => by
    change (pure Fin.elim0 : ProbComp _) = (fun d i => g (d i)) <$> (pure Fin.elim0 : ProbComp _)
    rw [map_pure]
    exact congrArg pure (funext fun i => i.elim0)
  | n + 1, f => by
    change (g <$> f 0 >>= fun a => finMapM n (fun i => g <$> f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => β) a rest)) =
      (fun d i => g (d i)) <$> (f 0 >>= fun a => finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))
    rw [bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [finMapM_map g n, bind_map_left, map_bind]
    refine bind_congr fun rest => ?_
    rw [map_pure]
    refine congrArg pure (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The vector of each slot, as `simSignD` takes it from the draws: computed back from the
full response where there is one, and the vector drawn beside where there is none. -/
def ownOf (k : SimKey S) (d : Slot S → H.Seed × Option S.Mask × S.Rk) : Slot S → S.Rk := fun s =>
  match (d s).2.1 with
  | some z => S.commit k.rho z - F.mulc (H.ball (d s).1) k.th
  | none => (d s).2.2

/-- **What a `round2` query does once the slots are drawn**, where the session waits for it
and the vectors `w1` and `w2` of the two other parties are found: from the seeds, the vectors
and the full responses of the slots. It is the body of `simSignD` there. -/
def round2Found (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (st : SimState H)
    (seed : Slot S → H.Seed) (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask) :
    ProbComp (Option (Slot S → S.Rk) × SimState H) :=
  let cmts := Function.update cmt k.h own
  let st0 : SimState H :=
    { st with cmtSeen := cmts (k.h + 1) :: cmts (k.h + 2) :: st.cmtSeen }
  let ws : Party → Slot S → S.Rk :=
    Function.update (Function.update (fun _ => ownW) (k.h + 1) w1) (k.h + 2) w2
  ($ᵗ H.Rest : ProbComp H.Rest) >>= fun rest =>
  let st1 := writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own rest) st0
  (simHash H (H.muIn k.tr msg ctx)).run st1 >>= fun r =>
    let mu := H.muRead k.tr msg ctx r.1
    let st3 := (List.finRange S.slots).foldl (fun acc s =>
      writeAt H (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
        (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s)) acc) r.2
    pure (some ownW, { st3 with
      sess := Function.update st3.sess sid
        (some ⟨msg, ctx, n, .revealed cmts (some ws) ownW zf⟩) })

/-- **A `round2` query that draws its slots**: the draws, then `round2Found`. -/
theorem simSignD_round2_found (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (sid : B32) (cmt : Party → B32) (st : SimState H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (w1 w2 : Slot S → S.Rk) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (h1 : findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1)
    (h2 : findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (simSignD H F D (.round2 sid cmt)).run st =
      finMapM S.slots D >>= fun d =>
        round2Found H k msg ctx n own cmt sid w1 w2 st (fun s => (d s).1) (ownOf H F k d)
          (fun s => (d s).2.1) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (simSignD H F D (.round2 sid cmt)) _ = _
  unfold simSignD
  dsimp only
  simp only [hs, h1, h2]
  rfl

/-- Answers written into the table do not read the sessions. -/
theorem foldl_writeAt_mapSess (φ : (B32 → Option (SimSess S)) → B32 → Option (SimSess S))
    {β : Type} (l : List β) (g : β → S.ιRO) (u : (b : β) → S.roSpec.Range (g b))
    (st : SimState H) :
    l.foldl (fun acc b => writeAt H (g b) (u b) acc) (mapSess H φ st) =
      mapSess H φ (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st) := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (writeAt H (g b) (u b) st)

/-- **The body of a `round2` query in G5 and in G6**, for the same seeds and vectors: in G5
no full response is recorded and the seeds and masks are kept; in G6 the tested full
responses are recorded. -/
theorem round2Found_fill (p : S.Piece) (aux : Kept H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk)
    (st : SimState H) (seed : Slot S → H.Seed) (ownW : Slot S → S.Rk)
    (d : Slot S → H.Seed × S.Mask) :
    (fun r : Option (Slot S → S.Rk) × SimState H =>
        (r.1, fillState H F p (r.2, Function.update aux sid (some d)))) <$>
      round2Found H k msg ctx n own cmt sid w1 w2 st seed ownW (fun _ => none) =
    round2Found H k msg ctx n own cmt sid w1 w2 (fillState H F p (st, aux)) seed ownW
      (fun s => testZ H F p (d s)) := by
  unfold round2Found
  dsimp only
  rw [map_bind]
  refine bind_congr fun rest => ?_
  change _ = ((simHash H (H.muIn k.tr msg ctx)).run (mapSess H (fillFn H F p aux)
    (writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own rest)
      { st with cmtSeen := Function.update cmt k.h own (k.h + 1) ::
        Function.update cmt k.h own (k.h + 2) :: st.cmtSeen })) >>= _)
  rw [← simHash_mapSess, bind_map_left, map_bind]
  refine bind_congr fun r => ?_
  rw [map_pure]
  dsimp only
  rw [foldl_writeAt_mapSess]
  refine congrArg pure (Prod.ext rfl ?_)
  dsimp only [fillState, mapSess]
  rw [fillFn_update_both]
  rfl

/-- The seed and the mask of a slot as the draw of G6 for the slot. -/
def conv6 (rho : B32) (p : S.Piece) (a : H.Seed × S.Mask) : H.Seed × Option S.Mask × S.Rk :=
  (a.1, testZ H F p a,
    S.commit rho (F.zOf (H.ball a.1) p a.2) - F.mulc (H.ball a.1) (S.partialKey rho p))

/-- The draw of a slot in G6 is the draw of a seed and a mask, seen through `conv6`. -/
theorem draw6_eq_map (rho : B32) (p : S.Piece) :
    draw6 H F rho p = conv6 H F rho p <$> maskDraw H := by
  unfold draw6 shortSlot maskDraw
  rw [map_bind]
  refine bind_congr fun seed => ?_
  rw [map_bind]
  refine bind_congr fun m => ?_
  rw [map_pure]
  rfl

/-- **The vector computed back from the full response is the commitment of the mask**, when
the key the signer was told is the key of the piece: its matrix seed is that of the game and
its honest partial public key is that of the piece. This is where the linearity of the
commitment is used (`RejShape.commit_zOf`). -/
theorem ownOf_conv6 (rho : B32) (p : S.Piece) (k : SimKey S) (hrho : k.rho = rho)
    (hth : k.th = S.partialKey rho p) (d : Slot S → H.Seed × S.Mask) :
    ownOf H F k (fun s => conv6 H F rho p (d s)) = fun s => S.commit k.rho (d s).2 := by
  subst hrho
  funext s
  unfold ownOf conv6 testZ
  dsimp only
  by_cases hacc : F.acc (F.zOf (H.ball (d s).1) p (d s).2) = true
  · simp only [hacc, ↓reduceIte]
    rw [hth, F.commit_zOf, add_sub_cancel_right]
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
    rw [F.commit_zOf, add_sub_cancel_right]

/-- **A `round2` query of G5 that draws its slots.** -/
theorem sign5_round2_found (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (x : SimState H × Kept H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (w1 w2 : Slot S → S.Rk) (hk : x.1.key = some k)
    (hs : x.1.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (h1 : findVec H x.1 k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1)
    (h2 : findVec H x.1 k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (sign5 H F p (.round2 sid cmt)).run x =
      finMapM S.slots (fun _ => maskDraw H) >>= fun d =>
        (simSignD H F (fun s => pure ((d s).1, none, S.commit k.rho (d s).2))
          (.round2 sid cmt)).run x.1 >>= fun r =>
        pure (r.1, (r.2, Function.update x.2 sid (some d))) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  dsimp only at hk hs
  subst hk
  change (sign5 H F p (.round2 sid cmt)) _ = _
  unfold sign5
  dsimp only
  simp only [hs, h1, h2]

/-- **What a `round2` query does where the session waits for it and the vectors of the two
other parties are not both found**: fresh masks, their commitments, and the mark that the
attempt will not be answered. It is the body of `simSignD` there. -/
def round2Lost (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (st : SimState H) :
    ProbComp (Option (Slot S → S.Rk) × SimState H) :=
  let cmts := Function.update cmt k.h own
  let st0 : SimState H :=
    { st with cmtSeen := cmts (k.h + 1) :: cmts (k.h + 2) :: st.cmtSeen }
  finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
    let ownW : Slot S → S.Rk := fun s => S.commit k.rho (m s)
    ($ᵗ H.Rest : ProbComp H.Rest) >>= fun rest =>
    let st1 := writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own rest) st0
    pure (some ownW, { st1 with
      sess := Function.update st1.sess sid
        (some ⟨msg, ctx, n, .revealed cmts none ownW (fun _ => none)⟩) })

/-- **A `round2` query on a session that waits for it, where the vectors of the two other
parties are not both found**, draws no slot. -/
theorem simSignD_round2_lost (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (sid : B32) (cmt : Party → B32) (st : SimState H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (hnf : ¬ ∃ w1 w2,
      findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
      findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (simSignD H F D (.round2 sid cmt)).run st = round2Lost H k msg ctx n own cmt sid st := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (simSignD H F D (.round2 sid cmt)) _ = _
  unfold simSignD
  dsimp only
  simp only [hs]
  rcases h1 : findVec H ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩ k.tr (k.h + 1)
      (Function.update cmt k.h own (k.h + 1)) with _ | w1 <;>
    rcases h2 : findVec H ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩ k.tr (k.h + 2)
      (Function.update cmt k.h own (k.h + 2)) with _ | w2
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨w1, w2, h1, h2⟩ hnf

/-- **A `round2` query where the signer is not set up or the session does not wait for it**
is refused and changes nothing. -/
theorem simSignD_round2_none (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (sid : B32) (cmt : Party → B32) (st : SimState H)
    (hc : ¬ ∃ k msg ctx n own, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .committed own⟩) :
    (simSignD H F D (.round2 sid cmt)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (simSignD H F D (.round2 sid cmt)) _ = _
  unfold simSignD
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _
    · exact absurd ⟨k, m', c', n', c0, rfl, hs⟩ hc
    · rfl
    · rfl
    · rfl

/-- **A `round2` query of G5 that draws no slot** is the step of `simSignD`. -/
theorem sign5_round2_else (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (x : SimState H × Kept H)
    (hf : ¬ ∃ k msg ctx n own w1 w2, x.1.key = some k ∧
      x.1.sess sid = some ⟨msg, ctx, n, .committed own⟩ ∧
      findVec H x.1 k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
      findVec H x.1 k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (sign5 H F p (.round2 sid cmt)).run x =
      (fun r => (r.1, (r.2, x.2))) <$>
        (simSignD H F (fun _ => nullDraw H) (.round2 sid cmt)).run x.1 := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, aux⟩ := x
  change (sign5 H F p (.round2 sid cmt)) _ = _
  unfold sign5
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _
    · dsimp only
      rcases h1 : findVec H ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩ k.tr (k.h + 1)
          (Function.update cmt k.h c0 (k.h + 1)) with _ | w1 <;>
        rcases h2 : findVec H ⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩ k.tr (k.h + 2)
          (Function.update cmt k.h c0 (k.h + 2)) with _ | w2
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨k, m', c', n', c0, w1, w2, rfl, hs, h1, h2⟩ hf
    · rfl
    · rfl
    · rfl

/-- **The body of a `round2` query that will not be answered, in G5 and in G6.** -/
theorem round2Lost_fill (p : S.Piece) (aux : Kept H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (cmt : Party → B32) (sid : B32) (st : SimState H) :
    (fun r : Option (Slot S → S.Rk) × SimState H => (r.1, fillState H F p (r.2, aux))) <$>
      round2Lost H k msg ctx n own cmt sid st =
    round2Lost H k msg ctx n own cmt sid (fillState H F p (st, aux)) := by
  unfold round2Lost
  dsimp only
  rw [map_bind]
  refine bind_congr fun m => ?_
  rw [map_bind]
  refine bind_congr fun rest => ?_
  rw [map_pure]
  refine congrArg pure (Prod.ext rfl ?_)
  dsimp only [fillState, mapSess, writeAt]
  rw [fillFn_update]
  rfl

/-- **A `round2` query in G5 and in G6**, when the key the signer was told is the key of the
piece. In G5 the vector of a slot is the commitment of its mask; in G6 it is computed back
from the full response. -/
theorem sign5_round2 (rho : B32) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (x : SimState H × Kept H)
    (hkey : ∀ k, x.1.key = some k → k.rho = rho ∧ k.th = S.partialKey rho p) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p (.round2 sid cmt)).run x =
      (simSignD H F (fun _ => draw6 H F rho p) (.round2 sid cmt)).run (fillState H F p x) := by
  by_cases hf : ∃ k msg ctx n own w1 w2, x.1.key = some k ∧
      x.1.sess sid = some ⟨msg, ctx, n, .committed own⟩ ∧
      findVec H x.1 k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
      findVec H x.1 k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
  · obtain ⟨k, msg, ctx, n, own, w1, w2, hk, hs, h1, h2⟩ := hf
    have hs' : (fillState H F p x).sess sid = some ⟨msg, ctx, n, .committed own⟩ := by
      change fillSess H F p (x.2 sid) (x.1.sess sid) = _
      rw [hs]
      rfl
    have hin : ∀ d : Slot S → H.Seed × S.Mask,
        (simSignD H F (fun s => pure ((d s).1, none, S.commit k.rho (d s).2))
          (.round2 sid cmt)).run x.1 =
        round2Found H k msg ctx n own cmt sid w1 w2 x.1 (fun s => (d s).1)
          (fun s => S.commit k.rho (d s).2) (fun _ => none) := fun d => by
      rw [simSignD_round2_found H F _ sid cmt x.1 k msg ctx n own w1 w2 hk hs h1 h2,
        finMapM_pure, pure_bind]
      rfl
    have hd : (fun _ : Slot S => draw6 H F rho p) = fun _ => conv6 H F rho p <$> maskDraw H :=
      funext fun _ => draw6_eq_map H F rho p
    rw [sign5_round2_found H F p sid cmt x k msg ctx n own w1 w2 hk hs h1 h2,
      simSignD_round2_found H F _ sid cmt (fillState H F p x) k msg ctx n own w1 w2 hk hs' h1 h2,
      hd, finMapM_map, bind_map_left, map_bind]
    refine bind_congr fun d => ?_
    rw [ownOf_conv6 H F rho p k (hkey k hk).1 (hkey k hk).2 d, hin d]
    refine Eq.trans ?_ (round2Found_fill H F p x.2 k msg ctx n own cmt sid w1 w2 x.1
      (fun s => (d s).1) (fun s => S.commit k.rho (d s).2) d)
    erw [map_bind, ← bind_pure_comp]
    rfl
  · by_cases hc : ∃ k msg ctx n own, x.1.key = some k ∧
        x.1.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
      have hnf : ¬ ∃ w1 w2,
          findVec H x.1 k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H x.1 k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2 :=
        fun ⟨w1, w2, h1, h2⟩ => hf ⟨k, msg, ctx, n, own, w1, w2, hk, hs, h1, h2⟩
      have hs' : (fillState H F p x).sess sid = some ⟨msg, ctx, n, .committed own⟩ := by
        change fillSess H F p (x.2 sid) (x.1.sess sid) = _
        rw [hs]
        rfl
      rw [sign5_round2_else H F p sid cmt x hf,
        simSignD_round2_lost H F _ sid cmt x.1 k msg ctx n own hk hs hnf,
        simSignD_round2_lost H F _ sid cmt (fillState H F p x) k msg ctx n own hk hs' hnf]
      exact (Functor.map_map _ _ _).trans
        (round2Lost_fill H F p x.2 k msg ctx n own cmt sid x.1)
    · have hc' : ¬ ∃ k msg ctx n own, (fillState H F p x).key = some k ∧
          (fillState H F p x).sess sid = some ⟨msg, ctx, n, .committed own⟩ :=
        fun ⟨k, msg, ctx, n, own, hk, hs⟩ =>
          hc ⟨k, msg, ctx, n, own, hk, fillSess_eq_committed H F p _ _ msg ctx n own hs⟩
      rw [sign5_round2_else H F p sid cmt x hf, simSignD_round2_none H F _ sid cmt x.1 hc,
        simSignD_round2_none H F _ sid cmt (fillState H F p x) hc']
      rfl

/-! ## The two games -/

/-- **A signing query in G5 and in G6**, when the key the signer was told is the key of the
piece: the step of G5, with the tested full responses computed from what is kept, is the step
of G6. -/
theorem sign5_fill (rho : B32) (p : S.Piece) (q : SignQuery S) (x : SimState H × Kept H)
    (hkey : ∀ k, x.1.key = some k → k.rho = rho ∧ k.th = S.partialKey rho p) :
    (fun r => (r.1, fillState H F p r.2)) <$> (sign5 H F p q).run x =
      (simSignD H F (fun _ => draw6 H F rho p) q).run (fillState H F p x) := by
  cases q with
  | start sid msg ctx => exact sign5_start H F rho p sid msg ctx x
  | next sid => exact sign5_next H F rho p sid x
  | round2 sid cmt => exact sign5_round2 H F rho p sid cmt x hkey
  | round3 sid w => exact sign5_round3 H F rho p sid w x
  | finish sid z => exact sign5_finish H F rho p sid z x

/-- **The signer of the game G5** (`Sim/Plan.md`, G5), with the piece: its state is the state
of the simulator and the seeds and masks kept between rounds 2 and 3. It answers the hash
queries by lazy sampling on the table of the first, and the signing queries by `sign5`. -/
def sim5 (p : S.Piece) : SignSimulator S where
  St := SimState H × Kept H
  init := (SimState.init H, fun _ => none)
  ro := ⟨fun t x => (fun r => (r.1, (r.2, x.2))) <$> (simHash H t).run x.1⟩
  setup := fun h rho th pk => fun x =>
    pure ((), ({ x.1 with key := some ⟨h, rho, th, S.trOf pk, pk⟩ }, x.2))
  sign := sign5 H F p
  failed := fun x => x.1.failed

/-- **One query of the adversary in G5 and in G6**, when the key the signer was told is the
key of the piece. -/
theorem sim5_step (rho : B32) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : SimTrack S × (SimState H × Kept H))
    (hkey : ∀ k, s.2.1.key = some k → k.rho = rho ∧ k.th = S.partialKey rho p) :
    (fun w : (IdealSpec S).Range t × (SimTrack S × (SimState H × Kept H)) =>
        (w.1, (w.2.1, fillState H F p w.2.2))) <$> (simRunImpl (sim5 H F p) t).run s =
      (simRunImpl (drawSim H F (fun _ => draw6 H F rho p)) t).run (s.1, fillState H F p s.2) := by
  rcases t with (n | t) | q
  · change _ <$> (flatSt <$> ((fun a => (a, s.2)) <$>
        (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2))) =
      flatSt <$> ((fun a => (a, fillState H F p s.2)) <$>
        (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2))
    simp only [Functor.map_map, map_bind, bind_map_left, map_pure]
    rfl
  · change _ <$> (flatSt <$> (((fun r => (r.1, (r.2, s.2.2))) <$> (simHash H t).run s.2.1) >>=
        fun a => pure ((a.1, s.1), a.2))) =
      flatSt <$> ((simHash H t).run (mapSess H (fillFn H F p s.2.2) s.2.1) >>= fun a =>
        pure ((a.1, s.1), a.2))
    rw [← simHash_mapSess]
    simp only [Functor.map_map, map_bind, bind_map_left, map_pure]
    rfl
  · change _ <$> (flatSt <$> ((sign5 H F p q).run s.2 >>= fun a =>
        pure ((a.1, s.1.after q), a.2))) =
      flatSt <$> ((simSignD H F (fun _ => draw6 H F rho p) q).run (fillState H F p s.2) >>=
        fun a => pure ((a.1, s.1.after q), a.2))
    rw [← sign5_fill H F rho p q s.2 hkey]
    simp only [Functor.map_map, map_bind, bind_map_left, map_pure]
    rfl

/-- **The game G5** (`Sim/Plan.md`, G5; the game after the paper's Game 5), as one run. The
first message of an attempt is 32 uniform bytes; at `round2` the vectors of the two other
parties are looked up in the table, a seed and a mask are drawn for each slot, the vector of
a slot is the commitment of its mask, and the seeds are written at the inputs of the
challenge hash; at `round3` the response of a slot is computed from the challenge of its
seed, the piece and its mask, and tested. The flag is that of the simulator. It is the game
from which the hops G6 to G10 are proven; the hops G2 to G5, which lead to it from the ideal
game, are not. -/
def g5Run (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (sim5 H F piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, ({ z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ }, fun _ => none))
  let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2.1
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !v.2.failed)

/-- **The hop G6** (`Sim/Plan.md`, G6; the paper's Games 6 and 7): no loss. The game G5, in
which the response of a slot is computed at round 3 from the mask and the vector of the slot
is the commitment of the mask, is the game `g6Run`, in which the full response is computed
at round 2 and the vector is computed back from it. An equality of programs. It uses the
shape of the response: the linearity of the commitment for the vector, and that the response
is the tested full response, which is how `sign5` computes it. -/
theorem g5Run_eq_g6Run (A : IdealAdversary S) : g5Run H F A = g6Run H F A := by
  unfold g5Run g6Run drawRun drawTail
  refine bind_congr fun rho => ?_
  refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
  refine bind_congr fun piece => ?_
  dsimp only
  have hsess : z.2.sess = fun _ => none := simBase_sess H _ _ z hz
  have hst : fillState H F piece
      ({ z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }, fun _ => none) =
      { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ } := by
    have hfn : fillFn H F piece (fun _ => none) z.2.sess = z.2.sess := by
      rw [hsess]
      rfl
    dsimp only [fillState, mapSess]
    rw [hfn]
  have hrun := simulateQ_run_map_state_inv (simRunImpl (sim5 H F piece))
    (simRunImpl (drawSim H F (fun _ => draw6 H F rho piece)))
    (fun s => (s.1, fillState H F piece s.2))
    (fun k => ∀ key, k.2.key = some key →
      key.rho = rho ∧ key.th = S.partialKey rho piece)
    (fun t s hs => sim5_step H F rho piece t s hs)
    (fun t k hk w hw => by
      rw [drawSim_key H F _ t k w hw]
      exact hk)
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    (⟨[], []⟩, ({ z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }, fun _ => none))
    (fun key hkey => by
      cases hkey
      exact ⟨rfl, rfl⟩)
  dsimp only at hrun
  rw [hst] at hrun
  rw [← hrun, bind_map_left]
  refine bind_congr fun y => ?_
  dsimp only
  change _ = ((simulateQ (simBase H) _).run (mapSess H (fillFn H F piece y.2.2.2) y.2.2.1) >>= _)
  rw [← simBase_mapSess, bind_map_left]
  rfl

/-- **The response that `sign5` sends is the response of the scheme**: the part sent of the
tested full response is what `S.respond` gives for the challenge of the seed, the piece and
the mask. -/
theorem respond_eq_testZ (p : S.Piece) (a : H.Seed × S.Mask) :
    S.respond (H.ball a.1) p a.2 = pure ((testZ H F p a).map F.out) := by
  rw [F.respond_eq]
  unfold testZ
  by_cases h : F.acc (F.zOf (H.ball a.1) p a.2) = true
  · simp only [h, ↓reduceIte, Option.map_some]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]

end Group101Proof
