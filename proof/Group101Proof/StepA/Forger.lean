import Group101Proof.StepA.Shape
import Group101Proof.StepA.Written
import Group101Proof.Sim.G5Hop

/-!
# The forger of step A, as a program

`StepA/PlanRound1.md`, file 2. The forger runs the adversary against the program of the
simulator `paperSim`, on a state of the simulator's own type, with one change: where the
simulator would draw a fresh answer of the hash, the forger asks the oracle of the game. An
answer that the simulator writes is kept in the forger's own table and is never asked of the
game. The forger has no reserved pairs.

Its work is read off it: one run of the adversary; for each query of the adversary the work of
the simulator on that query; and one query to the oracle of the game for each answer that the
simulator would have drawn.

* `fwdHash`: a hash query. An input that the table holds is answered from the table; another
  is asked of the game's oracle, and the answer is recorded exactly as the simulator records a
  drawn answer (`drawAt`);
* `fwdBase`: sampling as it is and hashing by `fwdHash`;
* `fwdSign`: the signing queries. `start`, `next` and a `round2` that does not hash are the
  simulator's own steps; a `round2` that draws its slots, a `round3` and a `finish` are the
  simulator's steps with `fwdHash` and `fwdBase` in the place of `simHash` and `simBase`;
* `stepAForger`: the first stage under `fwdBase`, the setup of the key, the second stage under
  `fwdBase` and `fwdSign`; the output is the adversary's.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **A hash query of the forger.** From its table when the table holds the input; from the
oracle of the game otherwise, recorded as a drawn answer. -/
def fwdHash (t : S.ιRO) : StateT (SimState H) (SchemeComp S) (S.roSpec.Range t) := fun st =>
  match st.tab t with
  | some u => pure (u, st)
  | none => (liftM (S.roSpec.query t) : SchemeComp S _) >>= fun u => pure (u, drawAt H t u st)

/-- A hash query of the forger at an input its table holds. -/
theorem fwdHash_of_some (t : S.ιRO) (st : SimState H) (u : S.roSpec.Range t)
    (h : st.tab t = some u) : (fwdHash H t).run st = pure (u, st) := by
  change (match st.tab t with
    | some u => pure (u, st)
    | none => _) = _
  rw [h]

/-- A hash query of the forger at an input its table does not hold. -/
theorem fwdHash_of_none (t : S.ιRO) (st : SimState H) (h : st.tab t = none) :
    (fwdHash H t).run st =
      (liftM (S.roSpec.query t) : SchemeComp S _) >>= fun u => pure (u, drawAt H t u st) := by
  change (match st.tab t with
    | some u => pure (u, st)
    | none => _) = _
  rw [h]

/-- Sampling as it is and hashing by the forger. -/
def fwdBase : QueryImpl (unifSpec + S.roSpec) (StateT (SimState H) (SchemeComp S)) where
  toFun
    | .inl n => fun st =>
      (liftM ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) : SchemeComp S _)
    | .inr t => fwdHash H t

variable (F : RejShape S) (coin : ProbComp Bool)

/-- The state of the simulator in a `round2` that draws its slots, when the commitment answer
is written and before the message hash is asked. -/
def r2Pre (k : SimKey S) (own : B32) (cmt : Party → B32) (st : SimState H)
    (ownW : Slot S → S.Rk) (rest : H.Rest) : SimState H :=
  writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own rest)
    { st with cmtSeen := Function.update cmt k.h own (k.h + 1) ::
      Function.update cmt k.h own (k.h + 2) :: st.cmtSeen }

/-- What a `round2` that draws its slots does once the message hash is read: the seeds are
written and the session is set. -/
def r2Post (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32) (cmt : Party → B32)
    (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed) (ownW : Slot S → S.Rk)
    (zf : Slot S → Option S.Mask) (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) :
    Option (Slot S → S.Rk) × SimState H :=
  let cmts := Function.update cmt k.h own
  let ws : Party → Slot S → S.Rk :=
    Function.update (Function.update (fun _ => ownW) (k.h + 1) w1) (k.h + 2) w2
  let mu := H.muRead k.tr msg ctx r.1
  let st3 := (List.finRange S.slots).foldl (fun acc s =>
    writeAt H (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
      (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s)) acc) r.2
  (some ownW, { st3 with
    sess := Function.update st3.sess sid
      (some ⟨msg, ctx, n, .revealed cmts (some ws) ownW zf⟩) })

/-- The body of the simulator's `round2` that draws its slots, in the two parts above. -/
theorem round2Found_eq (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (st : SimState H)
    (seed : Slot S → H.Seed) (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask) :
    round2Found H k msg ctx n own cmt sid w1 w2 st seed ownW zf =
      ($ᵗ H.Rest : ProbComp H.Rest) >>= fun rest =>
        (simHash H (H.muIn k.tr msg ctx)).run (r2Pre H k own cmt st ownW rest) >>= fun r =>
          pure (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r) := rfl

/-- **The signing queries of the forger.** -/
def fwdSign : QueryImpl (signSpec S) (StateT (SimState H) (SchemeComp S)) where
  toFun
    | .start sid msg ctx => fun st =>
      (liftM ((simSign H F coin (.start sid msg ctx)).run st) : SchemeComp S _)
    | .next sid => fun st =>
      (liftM ((simSign H F coin (.next sid)).run st) : SchemeComp S _)
    | .round2 sid cmt => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .committed own⟩ =>
        match findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)),
            findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) with
        | some w1, some w2 =>
          (liftM (finMapM S.slots (fun _ => slotDraw H coin)) : SchemeComp S _) >>= fun d =>
            (liftM ($ᵗ H.Rest : ProbComp H.Rest) : SchemeComp S _) >>= fun rest =>
              (fwdHash H (H.muIn k.tr msg ctx)).run
                  (r2Pre H k own cmt st (ownOf H F k d) rest) >>= fun r =>
                pure (r2Post H k msg ctx n own cmt sid w1 w2 (fun s => (d s).1) (ownOf H F k d)
                  (fun s => (d s).2.1) r)
        | _, _ => (liftM ((simSign H F coin (.round2 sid cmt)).run st) : SchemeComp S _)
      | _, _ => pure (none, st)
    | .round3 sid w => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .revealed cmts found ownW z⟩ =>
        (simulateQ (fwdBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh))).run st >>= fun r =>
          (liftM (r3After F sid msg ctx n found (Function.update w k.h ownW) z r) :
            SchemeComp S _)
      | _, _ => pure (none, st)
    | .finish sid zz => fun st =>
      match st.key, st.sess sid with
      | some k, some ⟨msg, ctx, n, .responded w zOwn⟩ =>
        (simulateQ (fwdBase H)
            (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run st >>= fun r =>
          pure (r.1, ({ r.2 with
            sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) } : SimState H))
      | _, _ => pure (none, st)

/-- Every query of the adversary's second stage, answered by the forger. -/
def fwdImpl : QueryImpl (IdealSpec S) (StateT (SimState H) (SchemeComp S)) where
  toFun
    | .inl t => fwdBase H t
    | .inr q => fwdSign H F coin q

/-- **The forger of step A.** It runs the first stage of the adversary on the seed, sets the
honest partial public key to the vector less the adversary's two and tells its copy of the
simulator the key, runs the second stage, and gives the adversary's output. -/
def stepAForger (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    SchemeComp S (S.Msg × S.Ctx × S.Sig) :=
  (simulateQ (fwdBase H) (A.choose rho)).run (SimState.init H) >>= fun z =>
    (simulateQ (fwdImpl H F coin)
        (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))).run
      { z.2 with key := some ⟨A.honest, rho, t - otherSum A z.1.1,
        S.trOf (S.publicKey rho t), S.publicKey rho t⟩ } >>= fun y =>
    pure y.1

/-! ## The cases of the forger's signing queries -/

theorem fwdSign_round2_found (sid : B32) (cmt : Party → B32) (st : SimState H) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32) (w1 w2 : Slot S → S.Rk)
    (hk : st.key = some k) (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (h1 : findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1)
    (h2 : findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (fwdSign H F coin (.round2 sid cmt)).run st =
      (liftM (finMapM S.slots (fun _ => slotDraw H coin)) : SchemeComp S _) >>= fun d =>
        (liftM ($ᵗ H.Rest : ProbComp H.Rest) : SchemeComp S _) >>= fun rest =>
          (fwdHash H (H.muIn k.tr msg ctx)).run
              (r2Pre H k own cmt st (ownOf H F k d) rest) >>= fun r =>
            pure (r2Post H k msg ctx n own cmt sid w1 w2 (fun s => (d s).1) (ownOf H F k d)
              (fun s => (d s).2.1) r) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (fwdSign H F coin (.round2 sid cmt)) _ = _
  unfold fwdSign
  dsimp only
  simp only [hs, h1, h2]
  rfl

theorem fwdSign_round2_lost (sid : B32) (cmt : Party → B32) (st : SimState H) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (hnf : ¬ ∃ w1 w2,
      findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
      findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2) :
    (fwdSign H F coin (.round2 sid cmt)).run st =
      (liftM ((simSign H F coin (.round2 sid cmt)).run st) : SchemeComp S _) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (fwdSign H F coin (.round2 sid cmt)) _ = _
  unfold fwdSign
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

theorem fwdSign_round2_none (sid : B32) (cmt : Party → B32) (st : SimState H)
    (hc : ¬ ∃ k msg ctx n own, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .committed own⟩) :
    (fwdSign H F coin (.round2 sid cmt)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (fwdSign H F coin (.round2 sid cmt)) _ = _
  unfold fwdSign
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

theorem fwdSign_round3_some (sid : B32) (w : Party → Slot S → S.Rk) (st : SimState H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (found : Option (Party → Slot S → S.Rk)) (ownW : Slot S → S.Rk)
    (z : Slot S → Option S.Mask) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩) :
    (fwdSign H F coin (.round3 sid w)).run st =
      (simulateQ (fwdBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh))).run st >>= fun r =>
        (liftM (r3After F sid msg ctx n found (Function.update w k.h ownW) z r) :
          SchemeComp S _) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (fwdSign H F coin (.round3 sid w)) _ = _
  unfold fwdSign
  dsimp only
  simp only [hs]
  rfl

theorem fwdSign_round3_none (sid : B32) (w : Party → Slot S → S.Rk) (st : SimState H)
    (hne : ¬∃ k msg ctx n cmts found ownW z, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩) :
    (fwdSign H F coin (.round3 sid w)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (fwdSign H F coin (.round3 sid w)) _ = _
  unfold fwdSign
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w0, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w0, z⟩ | _
    · rfl
    · exact absurd ⟨k, m', c', n', cm, found, own, z, rfl, hs⟩ hne
    · rfl
    · rfl

theorem fwdSign_finish_some (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (st : SimState H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (w : Party → Slot S → S.Rk) (zOwn : Slot S → Option S.Resp) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    (fwdSign H F coin (.finish sid zz)).run st =
      (simulateQ (fwdBase H)
          (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run st >>= fun r =>
        pure (r.1, ({ r.2 with
          sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) } : SimState H)) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  dsimp only at hk hs
  subst hk
  change (fwdSign H F coin (.finish sid zz)) _ = _
  unfold fwdSign
  dsimp only
  simp only [hs]
  rfl

theorem fwdSign_finish_none (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (st : SimState H)
    (hne : ¬∃ k msg ctx n w zOwn, st.key = some k ∧
      st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    (fwdSign H F coin (.finish sid zz)).run st = pure (none, st) := by
  obtain ⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩ := st
  change (fwdSign H F coin (.finish sid zz)) _ = _
  unfold fwdSign
  dsimp only
  rcases key with _ | k <;> rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
  · rfl
  · rcases ph with c0 | ⟨cm, found, own, z⟩ | ⟨w, z⟩ | _
    · rfl
    · rfl
    · exact absurd ⟨k, m', c', n', w, z, rfl, hs⟩ hne
    · rfl

end Group101Proof
