import Group101Proof.StepA.Couple

/-!
# The signing queries on the two sides

`StepA/PlanRound1.md`, file 3, second part. For each signing query: the state of the
simulator after it comes after the state before (`simSign_ext`), and the simulator's step
compares with the forger's step under the oracle of the game, from related states
(`sign_cpl`). The two answers written by a `round2` are of the written kind: the commitment
answer stands at a commitment input of the honest party under the key, and the seeds at
challenge inputs of the value that the table holds for the pair of the session.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S} (F : RejShape S) (coin : ProbComp Bool)

/-! ## The parts of a signing query -/

/-- What follows the check of a `round3` keeps the table, and the state after comes after,
when the session of the query has the pair of the query. -/
theorem r3After_ext (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (found : Option (Party → Slot S → S.Rk)) (w' : Party → Slot S → S.Rk)
    (z0 : Slot S → Option S.Mask) (r : Bool × SimState H)
    (hp : ∀ m c n' ph, r.2.sess sid = some ⟨m, c, n', ph⟩ → m = msg ∧ c = ctx)
    (z : Option (Slot S → Option S.Resp) × SimState H)
    (hz : z ∈ support (r3After F sid msg ctx n found w' z0 r)) :
    Ext H r.2 z.2 ∧ z.2.tab = r.2.tab := by
  unfold r3After at hz
  split at hz
  · split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact ⟨Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) id, rfl⟩
      · rw [mem_pure_eq hz]
        exact ⟨Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) (fun _ => rfl), rfl⟩
    · rw [mem_pure_eq hz]
      exact ⟨Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) (fun _ => rfl), rfl⟩
  · rw [mem_pure_eq hz]
    exact ⟨Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) id, rfl⟩

/-- What follows the check of a `round3` keeps the flag up. -/
theorem r3After_flag (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (found : Option (Party → Slot S → S.Rk)) (w' : Party → Slot S → S.Rk)
    (z0 : Slot S → Option S.Mask) (r : Bool × SimState H) (hr : r.2.failed = true)
    (z : Option (Slot S → Option S.Resp) × SimState H)
    (hz : z ∈ support (r3After F sid msg ctx n found w' z0 r)) : z.2.failed = true := by
  unfold r3After at hz
  split at hz
  · split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact hr
      · rw [mem_pure_eq hz]
    · rw [mem_pure_eq hz]
  · rw [mem_pure_eq hz]
    exact hr

/-- **The state after a `round2` that draws its slots, written out**: answers written one after
the other at challenge inputs of the value read, and the session set with its pair. -/
theorem r2Post_snd (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) :
    ∃ (g : Slot S → S.ιRO) (u : (b : Slot S) → S.roSpec.Range (g b)) (ph : SimPhase S),
      (∀ b, ∃ hi, g b = H.chalIn (H.muRead k.tr msg ctx r.1) hi) ∧
        (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2 =
          { (List.foldl (fun acc b => writeAt H (g b) (u b) acc) r.2 (List.finRange S.slots)) with
            sess := Function.update
              (List.foldl (fun acc b => writeAt H (g b) (u b) acc) r.2
                (List.finRange S.slots)).sess sid (some ⟨msg, ctx, n, ph⟩) } :=
  ⟨_, _, _, fun _ => ⟨_, rfl⟩, rfl⟩

/-- What a `round2` does after the message hash keeps the flag up. -/
theorem r2Post_flag (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) (hr : r.2.failed = true) :
    (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2.failed = true := by
  obtain ⟨g, u, ph, -, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2 seed ownW zf r
  rw [e]
  exact (foldl_writeAt_ext (List.finRange S.slots) g u r.2).flag hr

/-- What a `round2` does after the message hash: the state after comes after, when the
session of the query has the pair of the query. -/
theorem r2Post_ext (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H)
    (hp : ∀ m c n' ph, r.2.sess sid = some ⟨m, c, n', ph⟩ → m = msg ∧ c = ctx) :
    Ext H r.2 (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2 := by
  obtain ⟨g, u, ph0, -, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2 seed ownW zf r
  rw [e]
  refine (foldl_writeAt_ext (List.finRange S.slots) g u r.2).trans ?_
  refine Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, ph0, rfl, fun m c n' ph h => ?_⟩) id
  rw [foldl_writeAt_sess] at h
  exact hp m c n' ph h

/-- Several answers written at inputs of the written kind keep the relation with the table of
the game, when the flag is down at the end. -/
theorem foldl_write_cpl {β : Type} (G : S.roSpec.QueryCache) (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) (hC : Cpl H st G)
    (hW : ∀ b ∈ l, ∀ s', Ext H st s' → ¬s'.failed = true → Wk H s' (g b))
    (hf : ¬(l.foldl (fun acc b => writeAt H (g b) (u b) acc) st).failed = true) :
    Cpl H (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st) G := by
  induction l generalizing st with
  | nil => exact hC
  | cons b l ih =>
    rw [List.foldl_cons] at hf ⊢
    have hf1 : ¬(writeAt H (g b) (u b) st).failed = true := fun h =>
      hf ((foldl_writeAt_ext l g u _).flag h)
    exact ih _ (hC.write _ _ hf1 (hW b List.mem_cons_self _ (writeAt_ext _ _ st) hf1))
      (fun b' hb' s' he hf' =>
        hW b' (List.mem_cons_of_mem _ hb') s' ((writeAt_ext _ _ st).trans he) hf') hf

/-- **What a `round2` does after the message hash keeps the relation with the table of the
game**: the seeds are written at challenge inputs of the value that the table holds for the
pair of the session. -/
theorem r2Post_cpl (G : S.roSpec.QueryCache) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (own : B32) (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (a : S.roSpec.Range (H.muIn k.tr msg ctx)) (s : SimState H) (hC : Cpl H s G)
    (hk : s.key = some k) (hs : s.sess sid = some ⟨msg, ctx, n, .committed own⟩)
    (ha : s.tab (H.muIn k.tr msg ctx) = some a)
    (hf : ¬(r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf (a, s)).2.failed = true) :
    Cpl H (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf (a, s)).2 G := by
  obtain ⟨g, u, ph0, hg, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2 seed ownW zf (a, s)
  rw [e] at hf ⊢
  have h3 := foldl_write_cpl G (List.finRange S.slots) g u s hC
    (fun sl _ s' he hf' => by
      obtain ⟨n', ph', hs'⟩ := he.sess sid msg ctx n _ hs
      obtain ⟨hi, hgb⟩ := hg sl
      rw [hgb]
      exact ⟨k, he.key.trans hk, Or.inr ⟨sid, msg, ctx, n', ph', a, hi, hs',
        he.tab hf' _ _ ha, rfl⟩⟩) hf
  refine h3.frame (Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, ph0, rfl,
    fun m c n' ph h => ?_⟩) id) rfl hf
  rw [foldl_writeAt_sess, hs] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- The state of a `round2` when the two other commitment hashes are noted. -/
def r2St0 (k : SimKey S) (own : B32) (cmt : Party → B32) (st : SimState H) : SimState H :=
  { st with cmtSeen := Function.update cmt k.h own (k.h + 1) ::
      Function.update cmt k.h own (k.h + 2) :: st.cmtSeen }

variable (H)

/-- The state of a `round2` before the message hash comes after the state before. -/
theorem r2Pre_ext (k : SimKey S) (own : B32) (cmt : Party → B32) (st : SimState H)
    (ownW : Slot S → S.Rk) (rest : H.Rest) : Ext H st (r2Pre H k own cmt st ownW rest) :=
  (Ext.of_frame (st := st) (st' := r2St0 k own cmt st) rfl rfl (Or.inl rfl) id).trans
    (writeAt_ext _ _ (r2St0 k own cmt st))

/-- **The state of a `round2` before the message hash keeps the relation with the table of
the game**: the commitment answer is written at a commitment input of the honest party under
the key. -/
theorem r2Pre_cpl (G : S.roSpec.QueryCache) (k : SimKey S) (own : B32) (cmt : Party → B32)
    (st : SimState H) (ownW : Slot S → S.Rk) (rest : H.Rest) (hC : Cpl H st G)
    (hk : st.key = some k) (hf : ¬(r2Pre H k own cmt st ownW rest).failed = true) :
    Cpl H (r2Pre H k own cmt st ownW rest) G := by
  change ¬(writeAt H (H.cmtIn k.tr k.h ownW) (H.cmtAns k.tr k.h ownW own rest)
    (r2St0 k own cmt st)).failed = true at hf
  have hf0 := (writeAt_fresh _ _ _ hf).2
  have hC0 : Cpl H (r2St0 k own cmt st) G :=
    hC.frame (Ext.of_frame rfl rfl (Or.inl rfl) id) rfl hf0
  exact hC0.write _ _ hf ⟨k, hk, Or.inl ⟨ownW, rfl⟩⟩

/-! ## The state after a signing query comes after -/

/-- **The state after a signing query of the simulator comes after the state before.** So the
key stays, a session keeps its pair, the flag stays up and, with the flag down, the table
keeps what it held. -/
theorem simSign_ext (q : SignQuery S) (st : SimState H)
    (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSign H F coin q).run st)) : Ext H st z.2 := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) q).run st) at hz
  cases q with
  | start sid msg ctx =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
      obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      refine Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, 1, _, rfl, fun m c' n ph h => ?_⟩)
        fun h => ?_
      · rw [hs] at h
        cases h
      · change (st.failed || _) = true
        rw [h]
        rfl
    · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
      rw [mem_pure_eq hz]
      exact Ext.refl st
  | next sid =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_next_none F _ sid st hs] at hz
      rw [mem_pure_eq hz]
      exact Ext.refl st
    · obtain ⟨m0, c0, n0, ph0⟩ := v
      have hp : ∀ m c n ph, st.sess sid = some ⟨m, c, n, ph⟩ → m = m0 ∧ c = c0 :=
        fun m c n ph h => by
          rw [hs] at h
          cases h
          exact ⟨rfl, rfl⟩
      by_cases hlt : n0 < S.maxAttempts
      · rw [simSignD_next_some F _ sid st _ hs hlt] at hz
        obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        refine Ext.of_frame rfl rfl (Or.inr ⟨sid, m0, c0, n0 + 1, .committed c, rfl, hp⟩)
          fun h => ?_
        change (st.failed || _) = true
        rw [h]
        rfl
      · rw [simSignD_next_last F _ sid st _ hs hlt] at hz
        rw [mem_pure_eq hz]
        exact Ext.of_frame rfl rfl (Or.inr ⟨sid, m0, c0, n0, .closed, rfl, hp⟩) id
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
      have hp : ∀ m c n' ph, st.sess sid = some ⟨m, c, n', ph⟩ → m = msg ∧ c = ctx :=
        fun m c n' ph h => by
          rw [hs] at h
          cases h
          exact ⟨rfl, rfl⟩
      by_cases hnf : ∃ w1 w2,
          findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
      · obtain ⟨w1, w2, h1, h2⟩ := hnf
        rw [simSignD_round2_found H F _ sid cmt st k msg ctx n own w1 w2 hk hs h1 h2] at hz
        obtain ⟨d, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [round2Found_eq] at hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        refine ((r2Pre_ext H k own cmt st _ rest).trans (simHash_ext _ _ r hr).1).trans
          (r2Post_ext k msg ctx n own cmt sid w1 w2 _ _ _ r fun m c n' ph h => ?_)
        rw [simHash_sess H _ _ r hr] at h
        exact hp m c n' ph h
      · rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf] at hz
        unfold round2Lost at hz
        obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact (r2Pre_ext H k own cmt st _ rest).trans
          (Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) id)
    · rw [simSignD_round2_none H F _ sid cmt st hc] at hz
      rw [mem_pure_eq hz]
      exact Ext.refl st
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hs⟩ := hc
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      refine (simBase_ext _ st r hr).trans (r3After_ext F sid msg ctx n found _ z0 r
        (fun m c n' ph h => ?_) z hz).1
      rw [simBase_sess H _ st r hr, hs] at h
      cases h
      exact ⟨rfl, rfl⟩
    · rw [simSignD_round3_none F _ sid w st hc] at hz
      rw [mem_pure_eq hz]
      exact Ext.refl st
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      refine (simBase_ext _ st r hr).trans
        (Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, .closed, rfl, fun m c n' ph h => ?_⟩) id)
      rw [simBase_sess H _ st r hr, hs] at h
      cases h
      exact ⟨rfl, rfl⟩
    · rw [simSignD_finish_none F _ sid zz st hc] at hz
      rw [mem_pure_eq hz]
      exact Ext.refl st

/-- A `start` leaves the table as it is. -/
theorem simSign_start_tab (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (st : SimState H)
    (z : Option B32 × SimState H)
    (hz : z ∈ support ((simSign H F coin (.start sid msg ctx)).run st)) : z.2.tab = st.tab := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) (.start sid msg ctx)).run st) at hz
  rcases hs : st.sess sid with _ | v
  · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
    obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
  · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
    rw [mem_pure_eq hz]

/-- A `next` leaves the table as it is. -/
theorem simSign_next_tab (sid : B32) (st : SimState H) (z : Option B32 × SimState H)
    (hz : z ∈ support ((simSign H F coin (.next sid)).run st)) : z.2.tab = st.tab := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) (.next sid)).run st) at hz
  rcases hs : st.sess sid with _ | v
  · rw [simSignD_next_none F _ sid st hs] at hz
    rw [mem_pure_eq hz]
  · by_cases hlt : v.attempt < S.maxAttempts
    · rw [simSignD_next_some F _ sid st _ hs hlt] at hz
      obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
    · rw [simSignD_next_last F _ sid st _ hs hlt] at hz
      rw [mem_pure_eq hz]

/-! ## The comparison of a signing query -/

variable {H}

/-- A refused query on the two sides. -/
theorem pure_cpl {α : Type} (a : α) (st : SimState H) (G : S.roSpec.QueryCache)
    (hC : Cpl H st G) :
    RelLe (CplR H) (flagged H) (pure (a, st) : ProbComp (α × SimState H))
      (fr H (pure (a, st) : SchemeComp S (α × SimState H)) G) := by
  rw [fr_pure]
  exact RelLe.pure _ _ _ fun _ => ⟨rfl, hC⟩

variable (H)

/-- A `round2` that draws its slots, on the two sides. -/
theorem round2_found_cpl (sid : B32) (cmt : Party → B32) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : Cpl H st G) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (w1 w2 : Slot S → S.Rk) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩) :
    RelLe (CplR H) (flagged H)
      (finMapM S.slots (fun _ => slotDraw H coin) >>= fun d =>
        round2Found H k msg ctx n own cmt sid w1 w2 st (fun s => (d s).1) (ownOf H F k d)
          (fun s => (d s).2.1))
      (fr H ((liftM (finMapM S.slots (fun _ => slotDraw H coin)) : SchemeComp S _) >>= fun d =>
        (liftM ($ᵗ H.Rest : ProbComp H.Rest) : SchemeComp S _) >>= fun rest =>
          (fwdHash H (H.muIn k.tr msg ctx)).run
              (r2Pre H k own cmt st (ownOf H F k d) rest) >>= fun r =>
            pure (r2Post H k msg ctx n own cmt sid w1 w2 (fun s => (d s).1) (ownOf H F k d)
              (fun s => (d s).2.1) r)) G) := by
  rw [fr_lift_bind]
  refine RelLe.bind_same _ fun d _ => ?_
  rw [round2Found_eq, fr_lift_bind]
  refine RelLe.bind_same _ fun rest _ => ?_
  rw [fr_bind]
  by_cases hpre : (r2Pre H k own cmt st (ownOf H F k d) rest).failed = true
  · refine RelLe.of_bad _ fun z hz => ?_
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact r2Post_flag k msg ctx n own cmt sid w1 w2 _ _ _ r
      ((simHash_ext _ _ r hr).1.flag hpre)
  · refine RelLe.bind (hash_cpl _ _ G (r2Pre_cpl H G k own cmt st _ rest hC hk hpre))
      (fun a s t hm _ hR => ?_) (fun z hz w hw => ?_)
    · obtain ⟨st', G'⟩ := t
      obtain ⟨rfl, hC2⟩ := hR
      dsimp only
      rw [fr_pure]
      refine RelLe.pure _ _ _ fun hb => ⟨rfl, ?_⟩
      obtain ⟨he, ha⟩ := simHash_ext _ _ (a, st') hm
      refine r2Post_cpl G' k msg ctx n own cmt sid w1 w2 _ _ _ a st' hC2
        (he.key.trans hk) ?_ ha hb
      rw [simHash_sess H _ _ (a, st') hm]
      exact hs
    · rw [mem_pure_eq hw]
      exact r2Post_flag k msg ctx n own cmt sid w1 w2 _ _ _ z hz

/-- A `round2` that does not find the two other vectors, on the two sides. -/
theorem round2_lost_cpl (sid : B32) (cmt : Party → B32) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : Cpl H st G) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (own : B32) (hk : st.key = some k)
    (hs : st.sess sid = some ⟨msg, ctx, n, .committed own⟩) :
    RelLe (CplR H) (flagged H) (round2Lost H k msg ctx n own cmt sid st)
      (fr H (liftM (round2Lost H k msg ctx n own cmt sid st) : SchemeComp S _) G) := by
  have hp : ∀ m c n' ph, st.sess sid = some ⟨m, c, n', ph⟩ → m = msg ∧ c = ctx :=
    fun m c n' ph h => by
      rw [hs] at h
      cases h
      exact ⟨rfl, rfl⟩
  rw [fr_lift]
  refine lift_rel _ G fun z hz hf => ?_
  unfold round2Lost at hz
  obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz] at hf ⊢
  exact (r2Pre_cpl H G k own cmt st _ rest hC hk hf).frame
    (Ext.of_frame rfl rfl (Or.inr ⟨sid, msg, ctx, n, _, rfl, hp⟩) id) rfl hf

/-- A `round3` on a session that waits for it, on the two sides. -/
theorem round3_some_cpl (sid : B32) (w : Party → Slot S → S.Rk) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : Cpl H st G) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (cmts : Party → B32) (found : Option (Party → Slot S → S.Rk)) (ownW : Slot S → S.Rk)
    (z0 : Slot S → Option S.Mask)
    (hs : st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z0⟩) :
    RelLe (CplR H) (flagged H)
      ((simulateQ (simBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh))).run st >>= fun r =>
        r3After F sid msg ctx n found (Function.update w k.h ownW) z0 r)
      (fr H ((simulateQ (fwdBase H) (allParties fun j => do
          let hsh ← S.hashCommit k.tr j (Function.update w k.h ownW j)
          return decide (cmts j = hsh))).run st >>= fun r =>
        (liftM (r3After F sid msg ctx n found (Function.update w k.h ownW) z0 r) :
          SchemeComp S _)) G) := by
  rw [fr_bind]
  refine RelLe.bind (base_run_cpl _ st G fun _ => hC) (fun a s t hm _ hR => ?_)
    (fun z hz w' hw => r3After_flag F sid msg ctx n found _ z0 z hz w' hw)
  obtain ⟨st', G'⟩ := t
  obtain ⟨rfl, hC2⟩ := hR
  dsimp only
  rw [fr_lift]
  refine lift_rel _ G' fun z hz hf => ?_
  obtain ⟨he, ht⟩ := r3After_ext F sid msg ctx n found _ z0 (a, st')
    (fun m c n' ph h => by
      rw [simBase_sess H _ st (a, st') hm, hs] at h
      cases h
      exact ⟨rfl, rfl⟩) z hz
  exact hC2.frame he ht hf

/-- A `finish` on a session that waits for it, on the two sides. -/
theorem finish_some_cpl (sid : B32) (zz : Party → Slot S → Option S.Resp) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : Cpl H st G) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (w : Party → Slot S → S.Rk) (zOwn : Slot S → Option S.Resp)
    (hs : st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    RelLe (CplR H) (flagged H)
      ((simulateQ (simBase H)
          (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run st >>= fun r =>
        pure (r.1, ({ r.2 with
          sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) } : SimState H)))
      (fr H ((simulateQ (fwdBase H)
          (combineGated S k.pk msg ctx w (Function.update zz k.h zOwn))).run st >>= fun r =>
        pure (r.1, ({ r.2 with
          sess := Function.update r.2.sess sid (some ⟨msg, ctx, n, .closed⟩) } : SimState H)))
        G) := by
  rw [fr_bind]
  refine RelLe.bind (base_run_cpl _ st G fun _ => hC) (fun a s t hm _ hR => ?_)
    (fun z hz w' hw => ?_)
  · obtain ⟨st', G'⟩ := t
    obtain ⟨rfl, hC2⟩ := hR
    dsimp only
    rw [fr_pure]
    refine RelLe.pure _ _ _ fun hb => ⟨rfl, hC2.frame (Ext.of_frame rfl rfl
      (Or.inr ⟨sid, msg, ctx, n, .closed, rfl, fun m c n' ph h => ?_⟩) id) rfl hb⟩
    rw [simBase_sess H _ st (a, st') hm, hs] at h
    cases h
    exact ⟨rfl, rfl⟩
  · rw [mem_pure_eq hw]
    exact hz

/-- **A signing query on the two sides**, from related states: the simulator's step, and the
forger's step with the oracle of the game. -/
theorem sign_cpl (q : SignQuery S) (st : SimState H) (G : S.roSpec.QueryCache)
    (hC : Cpl H st G) :
    RelLe (CplR H) (flagged H) ((simSign H F coin q).run st)
      (fr H ((fwdSign H F coin q).run st) G) := by
  cases q with
  | start sid msg ctx =>
    change RelLe _ _ ((simSign H F coin (.start sid msg ctx)).run st)
      (fr H (liftM ((simSign H F coin (.start sid msg ctx)).run st) : SchemeComp S _) G)
    rw [fr_lift]
    exact lift_rel _ G fun z hz hf =>
      hC.frame (simSign_ext H F coin _ st z hz) (simSign_start_tab H F coin sid msg ctx st z hz) hf
  | next sid =>
    change RelLe _ _ ((simSign H F coin (.next sid)).run st)
      (fr H (liftM ((simSign H F coin (.next sid)).run st) : SchemeComp S _) G)
    rw [fr_lift]
    exact lift_rel _ G fun z hz hf =>
      hC.frame (simSign_ext H F coin _ st z hz) (simSign_next_tab H F coin sid st z hz) hf
  | round2 sid cmt =>
    change RelLe _ _ ((simSignD H F (fun _ => slotDraw H coin) (.round2 sid cmt)).run st) _
    by_cases hc : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
      by_cases hnf : ∃ w1 w2,
          findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
      · obtain ⟨w1, w2, h1, h2⟩ := hnf
        rw [simSignD_round2_found H F _ sid cmt st k msg ctx n own w1 w2 hk hs h1 h2,
          fwdSign_round2_found H F coin sid cmt st k msg ctx n own w1 w2 hk hs h1 h2]
        exact round2_found_cpl H F coin sid cmt st G hC k msg ctx n own w1 w2 hk hs
      · have e2 : (fwdSign H F coin (.round2 sid cmt)).run st =
            (liftM (round2Lost H k msg ctx n own cmt sid st) : SchemeComp S _) :=
          (fwdSign_round2_lost H F coin sid cmt st k msg ctx n own hk hs hnf).trans
            (congrArg (fun m => (liftM m : SchemeComp S _))
              (simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf))
        rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf, e2]
        exact round2_lost_cpl H sid cmt st G hC k msg ctx n own hk hs
    · rw [simSignD_round2_none H F _ sid cmt st hc, fwdSign_round2_none H F coin sid cmt st hc]
      exact pure_cpl _ st G hC
  | round3 sid w =>
    change RelLe _ _ ((simSignD H F (fun _ => slotDraw H coin) (.round3 sid w)).run st) _
    by_cases hc : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hs⟩ := hc
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hs,
        fwdSign_round3_some H F coin sid w st k msg ctx n cmts found ownW z0 hk hs]
      exact round3_some_cpl H F sid w st G hC k msg ctx n cmts found ownW z0 hs
    · rw [simSignD_round3_none F _ sid w st hc, fwdSign_round3_none H F coin sid w st hc]
      exact pure_cpl _ st G hC
  | finish sid zz =>
    change RelLe _ _ ((simSignD H F (fun _ => slotDraw H coin) (.finish sid zz)).run st) _
    by_cases hc : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hs,
        fwdSign_finish_some H F coin sid zz st k msg ctx n w zOwn hk hs]
      exact finish_some_cpl H sid zz st G hC k msg ctx n w zOwn hs
    · rw [simSignD_finish_none F _ sid zz st hc, fwdSign_finish_none H F coin sid zz st hc]
      exact pure_cpl _ st G hC

end Group101Proof
