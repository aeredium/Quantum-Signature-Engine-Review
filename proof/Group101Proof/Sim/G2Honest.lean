import Group101Proof.Sim.G2Agree

/-!
# The honest signer on the state of G2b is the honest signer

`Sim/Plan.md`, section 5, game G2, step 1 of the route by a bad state. The signer `simL` of
`Sim/G2Games.lean` asks the commitment hash on the table and on the answers kept for the
attempts that wait. This file proves that its game is the ideal game:

* `joinT`, `ro_join`, `hash2L_tab`, `base2L_tab`: a hash query and a public operation of the
  scheme, run on the oracles of `simL`, are the same run with the lazily sampled table, the
  table read off the state as the table with the answers kept beside (`tabL`);
* `Inert`, `hash2_inert`, `base2_run_inert`: such a run changes neither the key, nor the
  sessions, nor what is kept of round 1;
* `schemeRun_roQuery`, `schemeRun_finMapM`, `signRound1_run`, `openCmt_true_obs`: the first
  message of an attempt is round 1 of the statement (`signRound1`) with that table. It uses
  the law `hashCommit_eq` of `HashShape`;
* `signL_step`, `simL_step`, `InvL`, `simL_inv`: each query of the adversary, seen through
  the map onto the state of the game G1, is the step of the honest party of the statement;
* `g1LRun_eq_idealRun`, `g1Run_eq_g1LRun`: the outcome of `g1LRun` is the game G1 as a
  program, so `g1Run` and `g1LRun` are won equally often;
* `g1Run_le_g2b`, `g2b_le_g1Run`: the comparison of the game G1' with the game G2b, in both
  directions, with the probability of the bad state of G2b as the additive term.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- A table with a second table beside it: the first where it holds an input, the second
elsewhere. -/
def joinT (c p : S.roSpec.QueryCache) : S.roSpec.QueryCache := QueryCache.ofFn fun t =>
  match c t with
  | some u => some u
  | none => p t

/-- The joined table at an input the first table holds. -/
theorem joinT_some (c p : S.roSpec.QueryCache) (t : S.ιRO) (u : S.roSpec.Range t)
    (h : c t = some u) : joinT c p t = some u := by
  change (match c t with
    | some u => some u
    | none => p t) = some u
  rw [h]

/-- The joined table at an input the first table does not hold. -/
theorem joinT_none (c p : S.roSpec.QueryCache) (t : S.ιRO) (h : c t = none) :
    joinT c p t = p t := by
  change (match c t with
    | some u => some u
    | none => p t) = p t
  rw [h]

/-- An answer cached in the first table is cached in the joined table. -/
theorem joinT_cache_left (c p : S.roSpec.QueryCache) (t : S.ιRO) (u : S.roSpec.Range t) :
    joinT (c.cacheQuery t u) p = (joinT c p).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  rcases eq_or_ne t' t with rfl | h
  · rw [joinT_some _ _ _ u (QueryCache.cacheQuery_self _ _ _), QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    rcases hc : c t' with _ | v
    · rw [joinT_none _ _ _ hc, joinT_none _ _ _ (by rw [QueryCache.cacheQuery_of_ne _ _ h, hc])]
    · rw [joinT_some _ _ _ v hc,
        joinT_some _ _ _ v (by rw [QueryCache.cacheQuery_of_ne _ _ h, hc])]

/-- An answer cached in the second table, at an input the first does not hold, is cached in
the joined table. -/
theorem joinT_cache_right (c p : S.roSpec.QueryCache) (t : S.ιRO) (u : S.roSpec.Range t)
    (hc : c t = none) : joinT c (p.cacheQuery t u) = (joinT c p).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  rcases eq_or_ne t' t with rfl | h
  · rw [joinT_none _ _ _ hc, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    rcases hc' : c t' with _ | v
    · rw [joinT_none _ _ _ hc', joinT_none _ _ _ hc', QueryCache.cacheQuery_of_ne _ _ h]
    · rw [joinT_some _ _ _ v hc', joinT_some _ _ _ v hc']

/-- **The lazily sampled oracle on a table, seen with a second table beside**, at an input
that the second table holds only if the first does: it is the lazily sampled oracle on the
joined table. -/
theorem ro_join (c p : S.roSpec.QueryCache) (t : S.ιRO) (h : c t = none → p t = none) :
    (fun w : S.roSpec.Range t × S.roSpec.QueryCache => (w.1, joinT w.2 p)) <$>
        (S.roSpec.randomOracle t).run c =
      (S.roSpec.randomOracle t).run (joinT c p) := by
  rcases hc : c t with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc,
      QueryImpl.withCaching_run_none _ ((joinT_none c p t hc).trans (h hc)), Functor.map_map]
    refine congrArg (· <$> _) (funext fun u => ?_)
    exact Prod.ext rfl (joinT_cache_left c p t u)
  · rw [QueryImpl.withCaching_run_some _ hc, map_pure,
      QueryImpl.withCaching_run_some _ (joinT_some c p t u hc)]

variable {H : HashShape S}

/-- The table as the honest signer sees it is the table with the answers kept beside. -/
theorem tabL_eq (x : G2St H) : tabL x = joinT x.st.tab x.pend := rfl

/-- A step of the form `keepBad`, seen through a function that does not read the flag. -/
theorem keepBad_map {α β : Type} (g : α × G2St H → β)
    (hg : ∀ (a : α) (y : G2St H) (b : Bool), g (a, { y with bad := b }) = g (a, y))
    (m : G2St H → ProbComp (α × G2St H)) (x : G2St H) :
    g <$> (keepBad m).run x = g <$> m x := by
  change g <$> ((fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> m x) = _
  rw [Functor.map_map]
  exact congrArg (· <$> m x) (funext fun r => hg r.1 r.2 _)

variable (H)

/-- **A hash query of the honest signer is the lazily sampled oracle on the table it
sees.** -/
theorem hash2L_tab (t : S.ιRO) (x : G2St H) :
    (fun r : S.roSpec.Range t × G2St H => (r.1, tabL r.2)) <$> (hash2 H true t).run x =
      (S.roSpec.randomOracle t).run (tabL x) := by
  unfold hash2
  rw [keepBad_map _ (fun _ _ _ => rfl)]
  split
  · rename_i u h1 h2
    change _ = (S.roSpec.randomOracle t).run (joinT x.st.tab x.pend)
    rw [ite_eq_left rfl, map_pure,
      QueryImpl.withCaching_run_some _ ((joinT_none _ _ _ h1).trans h2)]
    rfl
  · rename_i hneg
    rw [Functor.map_map]
    have e := congrArg (fun m => (fun w : S.roSpec.Range t × S.roSpec.QueryCache =>
      (w.1, joinT w.2 x.pend)) <$> m) (simHash_tab H t x.st)
    rw [Functor.map_map] at e
    refine e.trans (ro_join x.st.tab x.pend t fun hc => ?_)
    rcases hp : x.pend t with _ | u
    · rfl
    · exact absurd hp (hneg u hc)

/-- **A public operation of the scheme, run on the oracles of the honest signer, is the
operation run with the lazily sampled table**, the table read off the state by `tabL`. -/
theorem base2L_tab {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H) :
    (fun r : α × G2St H => (r.1, tabL r.2)) <$>
        (simulateQ (baseOf H (hash2 H true)) oa).run x =
      schemeRun S oa (tabL x) :=
  simulateQ_run_map_state (baseOf H (hash2 H true))
    (unifFwdImpl S.roSpec + S.roSpec.randomOracle) tabL (fun t s => by
      rcases t with n | t
      · change (fun r : _ × G2St H => (r.1, tabL r.2)) <$> ((fun a => (a, s)) <$>
          (liftM (unifSpec.query n) : ProbComp _)) =
          (liftM (unifSpec.query n) : ProbComp _) >>= fun u => pure (u, tabL s)
        rw [Functor.map_map, map_eq_bind_pure_comp]
        rfl
      · exact hash2L_tab H t s) oa x

/-- One query on the oracles of the honest signer is the query with the lazily sampled
table. -/
theorem base2L_query_tab (t : (unifSpec + S.roSpec).Domain) (x : G2St H) :
    (fun r : (unifSpec + S.roSpec).Range t × G2St H => (r.1, tabL r.2)) <$>
        (baseOf H (hash2 H true) t).run x =
      schemeRun S (liftM ((unifSpec + S.roSpec).query t) : SchemeComp S _) (tabL x) := by
  rw [← base2L_tab]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

variable {H}

/-- **Nothing of the sessions changed**: the key, the sessions and what is kept of round 1
are those of `x`. -/
def Inert (x y : G2St H) : Prop :=
  y.st.sess = x.st.sess ∧ y.st.key = x.st.key ∧ y.kept = x.kept

variable (H)

/-- A hash query of either game changes nothing of the sessions. -/
theorem hash2_inert (lz : Bool) (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H lz t).run x)) : Inert x z.2 := by
  unfold hash2 at hz
  change z ∈ support ((fun r : S.roSpec.Range t × G2St H =>
    (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  change Inert x r.2
  have hmap : ∀ (b : Bool) (r : S.roSpec.Range t × G2St H),
      r ∈ support ((fun r : S.roSpec.Range t × SimState H =>
        (r.1, ({ x with st := r.2, bad := b } : G2St H))) <$> (simHash H t).run x.st) →
      Inert x r.2 := fun b r hr => by
    rw [support_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    exact ⟨simHash_sess H t x.st a ha, simHash_key H t x.st a ha, rfl⟩
  dsimp only at hr
  cases lz
  · split at hr
    · rw [ite_eq_right Bool.false_ne_true] at hr
      exact hmap true r hr
    · exact hmap x.bad r hr
  · split at hr
    · rw [ite_eq_left rfl, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact ⟨rfl, rfl, rfl⟩
    · exact hmap x.bad r hr

/-- One query on the oracles of either game changes nothing of the sessions. -/
theorem base2_inert (lz : Bool) (t : (unifSpec + S.roSpec).Domain) (x : G2St H)
    (z : (unifSpec + S.roSpec).Range t × G2St H)
    (hz : z ∈ support ((baseOf H (hash2 H lz) t).run x)) : Inert x z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl⟩
  · exact hash2_inert H lz t x z hz

/-- A public operation of the scheme on the oracles of either game changes nothing of the
sessions. -/
theorem base2_run_inert (lz : Bool) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (x : G2St H) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H (hash2 H lz)) oa).run x)) : Inert x z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H (hash2 H lz)) (fun y => Inert x y)
    (fun t s hs w hw => by
      obtain ⟨h1, h2, h3⟩ := base2_inert H lz t s w hw
      exact ⟨h1.trans hs.1, h2.trans hs.2.1, h3.trans hs.2.2⟩) oa ⟨rfl, rfl, rfl⟩ z hz

/-! ## The first message of an attempt is round 1 of the statement -/

/-- A query to a hash function of the scheme, run with the table, is the lazily sampled
oracle. -/
theorem schemeRun_roQuery (t : S.ιRO) (c : S.roSpec.QueryCache) :
    schemeRun S (liftM (S.roSpec.query t) : SchemeComp S _) c =
      (S.roSpec.randomOracle t).run c := by
  have e : (liftM (S.roSpec.query t) : SchemeComp S _) =
      (liftM ((unifSpec + S.roSpec).query (Sum.inr t)) : SchemeComp S _) := rfl
  rw [e]
  unfold schemeRun
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

/-- Draws for every slot, run with the table, are the draws, and the table stays. -/
theorem schemeRun_finMapM {α : Type} (c : S.roSpec.QueryCache) :
    ∀ (n : ℕ) (f : Fin n → ProbComp α),
      schemeRun S (finMapM n fun i => (liftM (f i) : SchemeComp S α)) c =
        (fun a => (a, c)) <$> finMapM n f
  | 0, f => by
    change schemeRun S (pure Fin.elim0) c = (fun a => (a, c)) <$> (pure Fin.elim0 : ProbComp _)
    rw [schemeRun_pure, map_pure]
  | n + 1, f => by
    change schemeRun S ((liftM (f 0) : SchemeComp S α) >>= fun a =>
        finMapM n (fun i => (liftM (f i.succ) : SchemeComp S α)) >>= fun rest =>
          pure (Fin.cons (α := fun _ => α) a rest)) c =
      (fun a => (a, c)) <$> (f 0 >>= fun a => finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))
    rw [schemeRun_bind, schemeRun_liftM, bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [schemeRun_bind, schemeRun_finMapM c n, bind_map_left, map_bind]
    refine bind_congr fun rest => ?_
    rw [schemeRun_pure, map_pure]

/-- **Round 1 of the statement, run with the table**: the masks are drawn, the oracle is
asked at the input of their commitments, and the commitment hash is the 32 bytes read. -/
theorem signRound1_run (key : SigningKey S) (i : Party) (c : S.roSpec.QueryCache) :
    schemeRun S (signRound1 S key i) c =
      finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
        (fun z : S.roSpec.Range (H.cmtIn key.tr i fun s => S.commit key.rho (m s)) ×
            S.roSpec.QueryCache =>
          ((⟨m, fun s => S.commit key.rho (m s),
            H.cmtRead key.tr i (fun s => S.commit key.rho (m s)) z.1⟩ : Round1State S), z.2)) <$>
          (S.roSpec.randomOracle (H.cmtIn key.tr i fun s => S.commit key.rho (m s))).run c := by
  unfold signRound1
  rw [schemeRun_bind, schemeRun_finMapM, bind_map_left]
  refine bind_congr fun m => ?_
  dsimp only
  rw [schemeRun_bind, H.hashCommit_eq, schemeRun_map, schemeRun_roQuery, bind_map_left,
    map_eq_bind_pure_comp]
  refine bind_congr fun z => ?_
  rw [schemeRun_pure]
  rfl

/-- **The first message of an attempt of the honest signer is round 1 of the statement with
the table it sees.** What it leaves is read through the first message, the state of the
simulator, what is kept and the table seen. -/
theorem openCmt_true_obs (p : S.Piece) (k : SimKey S) (sid : B32) (x : G2St H) :
    (fun r : B32 × G2St H => (r.1, r.2.st, r.2.kept, tabL r.2)) <$> openCmt H true k sid x =
      (fun z : Round1State S × S.roSpec.QueryCache =>
        (z.1.cmt, x.st, Function.update x.kept sid (some z.1), z.2)) <$>
        schemeRun S (signRound1 S (keyOf k p) k.h) (tabL x) := by
  unfold openCmt
  rw [signRound1_run H, map_bind, map_bind]
  refine bind_congr fun m => ?_
  rw [Functor.map_map]
  unfold openAt
  rw [ite_eq_left rfl]
  dsimp only [keyOf]
  rcases ht : tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) with _ | u
  · dsimp only
    rw [QueryImpl.withCaching_run_none _ ht, Functor.map_map, map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    rw [map_pure]
    have hc : x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) = none := by
      rcases hc : x.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) with _ | v
      · rfl
      · rw [tabL_eq, joinT_some _ _ _ v hc] at ht
        cases ht
    exact congrArg pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (joinT_cache_right x.st.tab x.pend _ u hc))))
  · dsimp only
    rw [QueryImpl.withCaching_run_some _ ht, map_pure, map_pure]
    rfl

/-! ## The signing queries, seen through the map onto the state of the game G1 -/

/-- The signer of the game of the honest signer on the state of G2b, before `keepBad`. -/
abbrev signL (p : S.Piece) (q : SignQuery S) : G2St H → ProbComp ((signSpec S).Range q × G2St H) :=
  signWith (baseOf H (hash2 H true)) (openCmt H true) (revealKept H) p q

/-- **A `start` query of the honest signer on the state of G2b, on the two states.** -/
theorem signL_start (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (x : G2St H)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : Option B32 × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter (.start sid msg ctx) x.st.sess l⟩ :
          SignState S)), tabL r.2)) <$> signL H p (.start sid msg ctx) x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.start sid msg ctx)).run
        ⟨sessFn H (x.st, x.kept), l⟩) (tabL x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, kept, pend, bad⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (signWith _ _ _ p (.start sid msg ctx) _) = schemeRun S
    ((signImpl S k.h (keyOf k p) (.start sid msg ctx)) _) _
  unfold signWith signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ss
  · dsimp only [Option.map_none, Option.isSome_none]
    rw [schemeRun_bind]
    erw [map_bind]
    have e := congrArg (fun m => (fun o : B32 × SimState H × Kept1 S × S.roSpec.QueryCache =>
        (((some o.1 : Option B32), (⟨sessFn H ({ o.2.1 with
          sess := Function.update o.2.1.sess sid (some ⟨msg, ctx, 1, .committed o.1⟩) },
          o.2.2.1), (msg, ctx) :: l⟩ : SignState S)), o.2.2.2)) <$> m)
      (openCmt_true_obs H p k sid
        ⟨⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept, pend, bad⟩)
    simp only [Functor.map_map] at e
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp] at e
    refine (Eq.trans ?_ e).trans ?_
    · refine bind_congr fun r => ?_
      erw [map_pure]
      rfl
    · refine bind_congr fun z => ?_
      erw [schemeRun_pure]
      exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        (sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
          (some ⟨msg, ctx, 1, .committed z.1.cmt⟩) (some z.1) rfl rfl) rfl)) rfl)
  · rfl

/-- What a write of the answer kept leaves as it was: the sessions, the key, what is kept,
and the table as the honest signer sees it. -/
theorem writeKept_obs (t : S.ιRO) (x : G2St H) :
    (writeKept H t x).st.sess = x.st.sess ∧ (writeKept H t x).st.key = x.st.key ∧
      (writeKept H t x).kept = x.kept ∧ tabL (writeKept H t x) = tabL x := by
  unfold writeKept
  split
  · rename_i u h1 h2
    refine ⟨rfl, rfl, rfl, ?_⟩
    change joinT (x.st.tab.cacheQuery t u) x.pend = joinT x.st.tab x.pend
    rw [joinT_cache_left]
    refine QueryCache.ext fun t' => ?_
    rcases eq_or_ne t' t with rfl | h
    · rw [QueryCache.cacheQuery_self, joinT_none _ _ _ h1, h2]
    · rw [QueryCache.cacheQuery_of_ne _ _ h]
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A `next` query of the honest signer on the state of G2b, on the two states.** -/
theorem signL_next (p : S.Piece) (sid : B32) (x : G2St H) (l : List (S.Msg × S.Ctx))
    (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : Option B32 × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter (.next sid) x.st.sess l⟩ :
          SignState S)), tabL r.2)) <$> signL H p (.next sid) x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.next sid)).run
        ⟨sessFn H (x.st, x.kept), l⟩) (tabL x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, kept, pend, bad⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (signWith _ _ _ p (.next sid) _) = schemeRun S
    ((signImpl S k.h (keyOf k p) (.next sid)) _) _
  unfold signWith signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ss
  · rfl
  · dsimp only [Option.map_some]
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [ite_eq_left hlt, ite_eq_left hlt, schemeRun_bind]
      erw [map_bind]
      have e := congrArg (fun m => (fun o : B32 × SimState H × Kept1 S × S.roSpec.QueryCache =>
          (((some o.1 : Option B32), (⟨sessFn H ({ o.2.1 with
            sess := Function.update o.2.1.sess sid
              (some { ss with attempt := ss.attempt + 1, phase := .committed o.1 }) },
            o.2.2.1), l⟩ : SignState S)), o.2.2.2)) <$> m)
        (openCmt_true_obs H p k sid
          ⟨⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept, pend, bad⟩)
      simp only [Functor.map_map] at e
      rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp] at e
      refine (Eq.trans ?_ e).trans ?_
      · refine bind_congr fun r => ?_
        erw [map_pure]
        rfl
      · refine bind_congr fun z => ?_
        erw [schemeRun_pure]
        exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
          (sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
            (some { ss with attempt := ss.attempt + 1, phase := .committed z.1.cmt })
            (some z.1) rfl rfl) rfl)) rfl)
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      erw [map_pure]
      refine congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        ((sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
          (some { ss with phase := .closed }) (kept sid) rfl
          (Function.update_eq_self sid kept).symm).trans ?_) rfl)) rfl)
      cases kept sid <;> rfl

/-- **A `round2` query of the honest signer on the state of G2b, on the two states.** -/
theorem signL_round2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (x : G2St H)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : Option (Slot S → S.Rk) × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter (.round2 sid cmt) x.st.sess l⟩ :
          SignState S)), tabL r.2)) <$> signL H p (.round2 sid cmt) x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.round2 sid cmt)).run
        ⟨sessFn H (x.st, x.kept), l⟩) (tabL x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, kept, pend, bad⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (signWith _ _ _ p (.round2 sid cmt) _) = schemeRun S
    ((signImpl S k.h (keyOf k p) (.round2 sid cmt)) _) _
  unfold signWith signImpl revealKept
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ha : kept sid with _ | r1
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _ <;> rfl
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _
      · dsimp only [Option.map_some, attOf]
        erw [pure_bind]
        erw [map_pure]
        obtain ⟨h1, -, h3, h4⟩ := writeKept_obs H (H.cmtIn k.tr k.h r1.w)
          ⟨⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept, pend, bad⟩
        have hau : kept = Function.update kept sid (some r1) := by
          rw [← ha, Function.update_eq_self]
        exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
          (sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
            (some ⟨m', c', n', .revealed (Function.update cmt k.h r1.cmt) none r1.w
              (fun _ => none)⟩) (some r1)
            (congrArg (fun g => Function.update g sid _) h1) (h3.trans hau)) rfl)) h4)
      · rfl
      · rfl
      · rfl

/-- **A `round3` query of the honest signer on the state of G2b, on the two states.** -/
theorem signL_round3 (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (x : G2St H)
    (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : Option (Slot S → Option S.Resp) × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter (.round3 sid w) x.st.sess l⟩ :
          SignState S)), tabL r.2)) <$> signL H p (.round3 sid w) x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.round3 sid w)).run
        ⟨sessFn H (x.st, x.kept), l⟩) (tabL x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, kept, pend, bad⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (signWith _ _ _ p (.round3 sid w) _) = schemeRun S
    ((signImpl S k.h (keyOf k p) (.round3 sid w)) _) _
  unfold signWith signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ha : kept sid with _ | r1
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _ <;> rfl
    · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _
      · rfl
      · dsimp only [Option.map_some, attOf]
        rw [schemeRun_bind, ← base2L_tab H _
          ⟨⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept, pend, bad⟩, bind_map_left]
        erw [map_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
        obtain ⟨h1, -, h3⟩ := base2_run_inert H true _ _ r hr
        erw [map_pure]
        have hau : kept = Function.update kept sid (some r1) := by
          rw [← ha, Function.update_eq_self]
        rcases r with ⟨_ | zs, y⟩
        · exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
            (sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
              (some ⟨m', c', n', .closed⟩) (some r1)
              (congrArg (fun g => Function.update g sid _) h1) (h3.trans hau)) rfl)) rfl)
        · exact congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
            (sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
              (some ⟨m', c', n', .responded (Function.update w k.h r1.w) zs⟩) (some r1)
              (congrArg (fun g => Function.update g sid _) h1) (h3.trans hau)) rfl)) rfl)
      · rfl
      · rfl

/-- **A `finish` query of the honest signer on the state of G2b, on the two states.** -/
theorem signL_finish (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (x : G2St H) (l : List (S.Msg × S.Ctx)) (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : Option S.Sig × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter (.finish sid zz) x.st.sess l⟩ :
          SignState S)), tabL r.2)) <$> signL H p (.finish sid zz) x =
      schemeRun S ((signImpl S k.h (keyOf k p) (.finish sid zz)).run
        ⟨sessFn H (x.st, x.kept), l⟩) (tabL x) := by
  obtain ⟨⟨tab, asked, cmtSeen, muSeen, key, sess, failed⟩, kept, pend, bad⟩ := x
  dsimp only at hk
  subst hk
  change _ <$> (signWith _ _ _ p (.finish sid zz) _) = schemeRun S
    ((signImpl S k.h (keyOf k p) (.finish sid zz)) _) _
  unfold signWith signImpl
  dsimp only [signedAfter, sessFn, sessOf]
  rcases hs : sess sid with _ | ⟨m', c', n', ph⟩
  · rfl
  · rcases ph with c0 | ⟨cm, fd, own, z⟩ | ⟨w0, z⟩ | _
    · cases kept sid <;> rfl
    · cases kept sid <;> rfl
    · dsimp only [Option.map_some, attOf]
      rw [schemeRun_bind, ← base2L_tab H _
        ⟨⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept, pend, bad⟩, bind_map_left]
      erw [map_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
      obtain ⟨h1, -, h3⟩ := base2_run_inert H true _ _ r hr
      erw [map_pure]
      refine congrArg pure (Prod.ext (Prod.ext rfl (congrArg₂ SignState.mk
        ((sessFn_update H (⟨tab, asked, cmtSeen, muSeen, some k, sess, failed⟩, kept) _ sid
          (some ⟨m', c', n', .closed⟩) (kept sid)
          (congrArg (fun g => Function.update g sid _) h1)
          (h3.trans (Function.update_eq_self sid kept).symm)).trans ?_) rfl)) rfl)
      cases kept sid <;> rfl
    · cases kept sid <;> rfl

/-- **A signing query of the honest signer on the state of G2b, on the two states**, when the
signer was told a key: the step, with the sessions read by `sessFn` and the table read by
`tabL`, is the step of the honest party of the statement with the lazily sampled table. -/
theorem signL_step (p : S.Piece) (q : SignQuery S) (x : G2St H) (l : List (S.Msg × S.Ctx))
    (k : SimKey S) (hk : x.st.key = some k) :
    (fun r : (signSpec S).Range q × G2St H =>
        ((r.1, (⟨sessFn H (r.2.st, r.2.kept), signedAfter q x.st.sess l⟩ : SignState S)),
          tabL r.2)) <$> (keepBad (signL H p q)).run x =
      schemeRun S ((signImpl S k.h (keyOf k p) q).run ⟨sessFn H (x.st, x.kept), l⟩)
        (tabL x) := by
  rw [keepBad_map _ (fun _ _ _ => rfl)]
  cases q with
  | start sid msg ctx => exact signL_start H p sid msg ctx x l k hk
  | next sid => exact signL_next H p sid x l k hk
  | round2 sid cmt => exact signL_round2 H p sid cmt x l k hk
  | round3 sid w => exact signL_round3 H p sid w x l k hk
  | finish sid z => exact signL_finish H p sid z x l k hk

/-! ## What a step keeps -/

/-- The first message of an attempt, in either game, leaves the state of the simulator as it
was. -/
theorem openCmt_st (lz : Bool) (k : SimKey S) (sid : B32) (x : G2St H) (z : B32 × G2St H)
    (hz : z ∈ support (openCmt H lz k sid x)) : z.2.st = x.st := by
  unfold openCmt at hz
  obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold openAt at hz
  cases lz
  · rw [ite_eq_right Bool.false_ne_true] at hz
    obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · rw [ite_eq_left rfl] at hz
    split at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

/-- The reveal of the honest signer and of G2b leaves the sessions and the key as they
were. -/
theorem revealKept_keeps (k : SimKey S) (sid : B32) (c : B32) (x : G2St H)
    (z : Option ((Slot S → S.Rk) × B32) × G2St H) (hz : z ∈ support (revealKept H k sid c x)) :
    z.2.st.sess = x.st.sess ∧ z.2.st.key = x.st.key := by
  unfold revealKept at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    obtain ⟨h1, h2, -, -⟩ := writeKept_obs H (H.cmtIn k.tr k.h _) x
    exact ⟨h1, h2⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨rfl, rfl⟩

variable {H}

/-- **What a signing query on the state `G2St` does to the key and to the sessions**, for a
signer whose oracles, first message and reveal leave both as they were. The key stays.
Either the session of the query is written, and then it existed or the query is a `start`; or
the sessions stay, and then a `start` was refused: no key was told, or the session existed. -/
theorem signWith_keeps (B : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hB : ∀ {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H) (z : α × G2St H),
      z ∈ support ((simulateQ B oa).run x) → z.2.st.sess = x.st.sess ∧ z.2.st.key = x.st.key)
    (hop : ∀ k sid x (z : B32 × G2St H), z ∈ support (op k sid x) →
      z.2.st.sess = x.st.sess ∧ z.2.st.key = x.st.key)
    (hrv : ∀ k sid c x (z : Option ((Slot S → S.Rk) × B32) × G2St H),
      z ∈ support (rv k sid c x) → z.2.st.sess = x.st.sess ∧ z.2.st.key = x.st.key)
    (p : S.Piece) (q : SignQuery S) (x : G2St H) (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith B op rv p q x)) :
    a.2.st.key = x.st.key ∧
      ((∃ v, a.2.st.sess = Function.update x.st.sess (qsid q) (some v) ∧
          ((x.st.sess (qsid q)).isSome = true ∨ isStartQ q = true)) ∨
        (a.2.st.sess = x.st.sess ∧
          (isStartQ q = true → x.st.key = none ∨ (x.st.sess (qsid q)).isSome = true))) := by
  cases q with
  | start sid msg ctx =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨h1, h2⟩ := hop _ sid x r hr
      rw [ha]
      exact ⟨h2, Or.inl ⟨_, congrArg (fun g => Function.update g sid _) h1, Or.inr rfl⟩⟩
    · rename_i hne
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      refine ⟨rfl, Or.inr ⟨rfl, fun _ => ?_⟩⟩
      rcases hk : x.st.key with _ | k
      · exact Or.inl rfl
      · rcases hs : x.st.sess sid with _ | ss
        · exact absurd hs (hne k hk)
        · exact Or.inr (by change (x.st.sess sid).isSome = true; rw [hs]; rfl)
  | next sid =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k ss hk hs
      have hsome : (x.st.sess sid).isSome = true := by rw [hs]; rfl
      split at ha
      · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        obtain ⟨h1, h2⟩ := hop _ sid x r hr
        rw [ha]
        exact ⟨h2, Or.inl ⟨_, congrArg (fun g => Function.update g sid _) h1, Or.inl hsome⟩⟩
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ⟨rfl, Or.inl ⟨_, rfl, Or.inl hsome⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | round2 sid cmt =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n c0 hk hs
      have hsome : (x.st.sess sid).isSome = true := by rw [hs]; rfl
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨h1, h2⟩ := hrv _ sid _ x r hr
      split at ha
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ⟨h2, Or.inl ⟨_, congrArg (fun g => Function.update g sid _) h1, Or.inl hsome⟩⟩
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | round3 sid w =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n cm fd own z r1 hk hs hau
      have hsome : (x.st.sess sid).isSome = true := by rw [hs]; rfl
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨h1, h2⟩ := hB _ x r hr
      rw [ha]
      exact ⟨h2, Or.inl ⟨_, congrArg (fun g => Function.update g sid _) h1, Or.inl hsome⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩
  | finish sid zz =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n w zOwn hk hs
      have hsome : (x.st.sess sid).isSome = true := by rw [hs]; rfl
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      obtain ⟨h1, h2⟩ := hB _ x r hr
      rw [ha]
      exact ⟨h2, Or.inl ⟨_, congrArg (fun g => Function.update g sid _) h1, Or.inl hsome⟩⟩
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact ⟨rfl, Or.inr ⟨rfl, fun h => absurd h Bool.false_ne_true⟩⟩

/-- What a step of the form `keepBad` leaves is what the step leaves, the flag apart. -/
theorem keepBad_support {α : Type} (m : G2St H → ProbComp (α × G2St H)) (x : G2St H)
    (z : α × G2St H) (hz : z ∈ support ((keepBad m).run x)) :
    ∃ r ∈ support (m x), z.1 = r.1 ∧ z.2.st = r.2.st ∧ z.2.kept = r.2.kept ∧
      z.2.pend = r.2.pend := by
  change z ∈ support ((fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$>
    m x) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, rfl, rfl, rfl, rfl⟩

variable (H)

/-- The state of the game G1 for a state of the game of the honest signer on the state of
G2b: the sessions of the honest party with the pairs recorded as signed, and the table the
signer sees. -/
def projL (s : SimTrack S × G2St H) : SignState S × S.roSpec.QueryCache :=
  (⟨sessFn H (s.2.st, s.2.kept), s.1.signed⟩, tabL s.2)

/-- **The invariant of the game of the honest signer on the state of G2b**: the signer was
told the key `k₀`, and the session identifiers the record of the game holds as used are those
that have a session. -/
def InvL (k₀ : SimKey S) (s : SimTrack S × G2St H) : Prop :=
  s.2.st.key = some k₀ ∧ ∀ sid, sid ∈ s.1.used ↔ (s.2.st.sess sid).isSome = true

/-- **Every query of the adversary keeps the invariant.** -/
theorem simL_inv (p : S.Piece) (k₀ : SimKey S) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G2St H) (hs : InvL H k₀ s)
    (w : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hw : w ∈ support ((simRunImpl (simL H p) t).run s)) : InvL H k₀ w.2 := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨h1, h2, -⟩ := base2_inert H true t s.2 a ha
    refine ⟨h2.trans hs.1, fun sid => ?_⟩
    change sid ∈ s.1.used ↔ (a.2.st.sess sid).isSome = true
    rw [h1]
    exact hs.2 sid
  · rw [sim2_run_inr, support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    obtain ⟨a, ha, -, hst, -, -⟩ := keepBad_support _ s.2 b hb
    obtain ⟨hkey, hsess⟩ := signWith_keeps _ _ _
      (fun oa x z hz => by
        obtain ⟨h1, h2, -⟩ := base2_run_inert H true oa x z hz
        exact ⟨h1, h2⟩)
      (fun k sid x z hz => by rw [openCmt_st H true k sid x z hz]; exact ⟨rfl, rfl⟩)
      (fun k sid c x z hz => revealKept_keeps H k sid c x z hz) p q s.2 a ha
    rw [← hst] at hkey hsess
    refine ⟨hkey.trans hs.1, fun sid => ?_⟩
    change sid ∈ (s.1.after q).used ↔ (b.2.st.sess sid).isSome = true
    rw [after_used]
    rcases hsess with ⟨v, hv, hor⟩ | ⟨hv, hstq⟩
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
      rcases hstq h''.1 with hn | hsome
      · rw [hs.1] at hn
        cases hn
      · rw [h''.2]
        exact hsome

/-- **One query of the adversary against the honest signer on the state of G2b, and in the
game G1**, on the states of the invariant: the step, seen through `projL`, is the step of the
honest signer with the lazily sampled table. -/
theorem simL_step (p : S.Piece) (k₀ : SimKey S) (t : (IdealSpec S).Domain)
    (s : SimTrack S × G2St H) (hs : InvL H k₀ s) :
    (fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) => (w.1, projL H w.2)) <$>
        (simRunImpl (simL H p) t).run s =
      (idealRunImpl S k₀.h (keyOf k₀ p) t).run (projL H s) := by
  rcases t with t | q
  · have e : (idealImpl S k₀.h (keyOf k₀ p) (Sum.inl t)).run (projL H s).1 =
        (liftM ((unifSpec + S.roSpec).query t) : SchemeComp S _) >>= fun u =>
          pure (u, (projL H s).1) := rfl
    rw [sim2_run_inl]
    change _ = flatSt <$> schemeRun S
      ((idealImpl S k₀.h (keyOf k₀ p) (Sum.inl t)).run (projL H s).1) (tabL s.2)
    rw [e, schemeRun_bind, ← base2L_query_tab]
    simp only [Functor.map_map, map_bind, bind_map_left]
    rw [map_eq_bind_pure_comp]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
    obtain ⟨h1, -, h3⟩ := base2_inert H true t s.2 r hr
    rw [schemeRun_pure, map_pure]
    refine congrArg pure (Prod.ext rfl (Prod.ext (congrArg₂ SignState.mk ?_ rfl) rfl))
    funext sid
    change sessOf (r.2.st.sess sid) (r.2.kept sid) = sessOf (s.2.st.sess sid) (s.2.kept sid)
    rw [h1, h3]
  · have e := signL_step H p q s.2 s.1.signed k₀ hs.1
    rw [sim2_run_inr]
    change _ = flatSt <$> schemeRun S
      ((signImpl S k₀.h (keyOf k₀ p) q).run ⟨sessFn H (s.2.st, s.2.kept), s.1.signed⟩) (tabL s.2)
    rw [← e]
    simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun a => ?_)
    refine Prod.ext rfl (Prod.ext (congrArg₂ SignState.mk rfl ?_) rfl)
    exact after_signed s.1 q s.2.st.sess hs.2

/-! ## The game of the honest signer on the state of G2b is the ideal game -/

/-- The first state holds no input, with nothing kept beside. -/
theorem tabL_init : tabL (G2St.init H) = ∅ := QueryCache.ext fun _ => rfl

/-- **The second stage and the verification, in the game G1 and in the game of the honest
signer on the state of G2b**, from a state with no session and nothing kept. -/
theorem g1L_tail (A : IdealAdversary S) (th : S.Rk) (pk : S.PK) (k₀ : SimKey S) (piece : S.Piece)
    (st : A.St) (z : G2St H) (hsess : z.st.sess = fun _ => none) :
    ((simulateQ (idealRunImpl S k₀.h (keyOf k₀ piece)) (A.main st th pk)).run
        (SignState.init S, tabL z) >>= fun y =>
      schemeRun S (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed))) =
    Prod.fst <$> ((simulateQ (simRunImpl (simL H piece)) (A.main st th pk)).run
        (⟨[], []⟩, z.setKey k₀) >>= fun y =>
      (simulateQ (baseOf H (hash2 H true)) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run
          y.2.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)) := by
  have hI : InvL H k₀ (⟨[], []⟩, z.setKey k₀) :=
    ⟨rfl, fun sid => by
      change sid ∈ ([] : List B32) ↔ (z.st.sess sid).isSome = true
      rw [hsess]
      exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h Bool.false_ne_true⟩⟩
  have hinit : projL H (⟨[], []⟩, z.setKey k₀) = (SignState.init S, tabL z) := by
    refine Prod.ext (congrArg₂ SignState.mk ?_ rfl) rfl
    funext sid
    change sessOf (z.st.sess sid) (z.kept sid) = none
    rw [hsess]
    rfl
  have hrun := simulateQ_run_map_state_src (simRunImpl (simL H piece))
    (idealRunImpl S k₀.h (keyOf k₀ piece)) (projL H) (InvL H k₀)
    (fun t s hs => simL_step H piece k₀ t s hs)
    (fun t s hs w hw => simL_inv H piece k₀ t s hs w hw)
    (A.main st th pk) _ hI
  rw [hinit] at hrun
  rw [← hrun, bind_map_left, map_bind]
  refine bind_congr fun y => ?_
  have hv := base2L_tab H (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2
  change (schemeRun S (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) (tabL y.2.2) >>= _) = _
  rw [← hv, bind_map_left, map_bind]
  refine bind_congr fun v => ?_
  rw [map_pure]
  rfl

/-- **The outcome of the game of the honest signer on the state of G2b is the game G1**
(`Sim/Plan.md`, G2, step 1), as a program. It uses the law `hashCommit_eq` of `HashShape`
and no hypothesis. -/
theorem g1LRun_eq_idealRun (A : IdealAdversary S) : Prod.fst <$> g1LRun H A = idealRun S A := by
  unfold g1LRun idealRun
  rw [game2_eq, map_bind]
  refine bind_congr fun rho => ?_
  rw [← tabL_init H, ← base2L_tab, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
  obtain ⟨h1, -, -⟩ := base2_run_inert H true _ _ z hz
  unfold tail2
  rw [map_bind]
  refine bind_congr fun piece => ?_
  exact (g1L_tail H A (S.partialKey rho piece)
    (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
    ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ piece z.1.2 z.2 h1).symm

/-- **The game G1' and the game of the honest signer on the state of G2b are won equally
often.** -/
theorem g1Run_eq_g1LRun (A : IdealAdversary S) :
    Pr{let b ← g1Run H A}[b = true] = Pr{let z ← g1LRun H A}[z.1 = true] := by
  rw [← idealRun_eq_g1Run H A, ← g1LRun_eq_idealRun H A, prEvent_map]

/-- **The game G1' against the game G2b** (`Sim/Plan.md`, G2, step 1): G1' is won at most as
often as G2b is won with the flag down, plus the probability that the flag is raised in G2b.
No hypothesis. -/
theorem g1Run_le_g2b (A : IdealAdversary S) :
    Pr{let b ← g1Run H A}[b = true] ≤
      Pr{let z ← g2bRun H A}[z.1 = true ∧ ¬z.2.bad = true] +
        Pr{let z ← g2bRun H A}[z.2.bad = true] := by
  rw [g1Run_eq_g1LRun]
  exact g1L_le_g2b H A

/-- **The game G2b against the game G1'**, the other direction: G2b is won with the flag down
at most as often as G1' is won. No hypothesis. -/
theorem g2b_good_le_g1Run (A : IdealAdversary S) :
    Pr{let z ← g2bRun H A}[z.1 = true ∧ ¬z.2.bad = true] ≤ Pr{let b ← g1Run H A}[b = true] := by
  rw [g1Run_eq_g1LRun]
  refine le_of_eq_of_le (g1L_g2b_agree H A fun z => z.1 = true).symm ?_
  exact prEvent_mono_of_support _ _ _ fun z _ hz => hz.1

/-- **The game G2b against the game G1'**, with the additive term: G2b is won at most as often
as G1' is won, plus the probability that the flag is raised in G2b. No hypothesis. -/
theorem g2b_le_g1Run (A : IdealAdversary S) :
    Pr{let z ← g2bRun H A}[z.1 = true] ≤
      Pr{let b ← g1Run H A}[b = true] + Pr{let z ← g2bRun H A}[z.2.bad = true] := by
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not (g2bRun H A) (fun z => z.1 = true)
    (fun z => ¬z.2.bad = true)]
  exact add_le_add (g2b_good_le_g1Run H A)
    (prEvent_mono_of_support _ _ _ fun z _ hz => not_not.mp hz.2)

end Group101Proof
