import Group101Proof.StepA.Forger

/-!
# The table of the simulator against the table of the game

`StepA/PlanRound1.md`, file 3, first part. The simulator answers the hash from its own table.
The forger asks the oracle of the game where the simulator draws, so the game has a table
too. This file states how the two tables stand to each other and shows that a hash query and
a public operation of the scheme keep it.

* `Wk st t`: the input `t` is of the kind the simulator writes, in the state `st`: a
  commitment input of the honest party under the key, or a challenge input at the value of the
  message hash that the table holds for the pair of a session;
* `Ext st st'`: `st'` comes after `st`: the key is the same, a session keeps its pair, the
  flag stays up, and, unless the flag of `st'` is up, the table of `st'` holds what the table
  of `st` holds;
* `Cpl st G`: the table `G` of the game against the state `st`. What `st` does not hold `G`
  does not hold; what `G` holds `st` holds; what `st` holds and `G` does not is of the kind
  the simulator writes;
* `fr x G`: a program of the forger on its state, run with the table of the game;
* `hash_cpl`, `base_cpl`, `base_run_cpl`: a hash query, a query of sampling or hashing, and a
  public operation of the scheme, on the simulator's side and on the forger's with the game's
  oracle, compare from related states (`RelLe`), the bad state being the flag.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **An input of the kind the simulator writes**, in a state: a commitment input of the
honest party under the key, or a challenge input at the value of the message hash that the
table holds for the pair of a session. -/
def Wk (st : SimState H) (t : S.ιRO) : Prop :=
  ∃ k, st.key = some k ∧ ((∃ w, t = H.cmtIn k.tr k.h w) ∨
    ∃ sid msg ctx n ph a hi, st.sess sid = some ⟨msg, ctx, n, ph⟩ ∧
      st.tab (H.muIn k.tr msg ctx) = some a ∧ t = H.chalIn (H.muRead k.tr msg ctx a) hi)

/-- **A state that comes after another.** -/
structure Ext (st st' : SimState H) : Prop where
  /-- The key is the same. -/
  key : st'.key = st.key
  /-- Unless the flag is up, the table holds what it held. -/
  tab : ¬st'.failed = true → ∀ t u, st.tab t = some u → st'.tab t = some u
  /-- A session keeps its message and its context string. -/
  sess : ∀ sid msg ctx n ph, st.sess sid = some ⟨msg, ctx, n, ph⟩ →
    ∃ n' ph', st'.sess sid = some ⟨msg, ctx, n', ph'⟩
  /-- The flag stays up. -/
  flag : st.failed = true → st'.failed = true

variable {H}

theorem Ext.refl (st : SimState H) : Ext H st st :=
  ⟨rfl, fun _ _ _ h => h, fun _ _ _ n ph h => ⟨n, ph, h⟩, fun h => h⟩

theorem Ext.trans {a b c : SimState H} (h1 : Ext H a b) (h2 : Ext H b c) : Ext H a c :=
  ⟨h2.key.trans h1.key,
    fun hf t u h => h2.tab hf t u (h1.tab (fun hb => hf (h2.flag hb)) t u h),
    fun sid msg ctx n ph h => by
      obtain ⟨n', ph', h'⟩ := h1.sess sid msg ctx n ph h
      exact h2.sess sid msg ctx n' ph' h',
    fun h => h2.flag (h1.flag h)⟩

/-- An input of the written kind stays of the written kind in a later state whose flag is
down. -/
theorem Wk.ext {st st' : SimState H} {t : S.ιRO} (h : Wk H st t) (he : Ext H st st')
    (hf : ¬st'.failed = true) : Wk H st' t := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, he.key.trans hk, ?_⟩
  rcases h with h | ⟨sid, msg, ctx, n, ph, a, hi, hs, ha, ht⟩
  · exact Or.inl h
  · obtain ⟨n', ph', hs'⟩ := he.sess sid msg ctx n ph hs
    exact Or.inr ⟨sid, msg, ctx, n', ph', a, hi, hs', he.tab hf _ _ ha, ht⟩

/-- A state that differs in its lists, its sessions and its flag only: it comes after, when
the session set has the pair that the session there had. -/
theorem Ext.of_frame {st st' : SimState H} (hk : st'.key = st.key) (ht : st'.tab = st.tab)
    (hs : st'.sess = st.sess ∨ ∃ sid msg ctx n' ph',
      st'.sess = Function.update st.sess sid (some ⟨msg, ctx, n', ph'⟩) ∧
        ∀ m c n ph, st.sess sid = some ⟨m, c, n, ph⟩ → m = msg ∧ c = ctx)
    (hf : st.failed = true → st'.failed = true) : Ext H st st' := by
  refine ⟨hk, fun _ t u h => by rw [ht]; exact h, fun sid msg ctx n ph h => ?_, hf⟩
  rcases hs with hs | ⟨sid0, msg0, ctx0, n', ph', hs, hpair⟩
  · rw [hs]
    exact ⟨n, ph, h⟩
  · rw [hs]
    rcases eq_or_ne sid sid0 with rfl | hne
    · obtain ⟨rfl, rfl⟩ := hpair msg ctx n ph h
      rw [Function.update_self]
      exact ⟨n', ph', rfl⟩
    · rw [Function.update_of_ne hne]
      exact ⟨n, ph, h⟩

/-- The state after a drawn answer comes after. -/
theorem drawAt_ext (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) (ht : st.tab t = none) :
    Ext H st (drawAt H t u st) := by
  refine ⟨rfl, fun _ t' u' h => ?_, fun sid msg ctx n ph h => ⟨n, ph, h⟩, fun h => ?_⟩
  · have hne : t' ≠ t := fun e => by
      subst e
      rw [ht] at h
      cases h
    change (st.tab.cacheQuery t u) t' = some u'
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h
  · change ((st.failed || _) || _) = true
    rw [h]
    rfl

/-- A written answer whose flag is down was written at an input the table did not hold, and
the flag was down. -/
theorem writeAt_fresh (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H)
    (hf : ¬(writeAt H t u st).failed = true) : st.tab t = none ∧ ¬st.failed = true := by
  change ¬(st.failed || (st.tab t).isSome) = true at hf
  rw [Bool.or_eq_true, not_or] at hf
  refine ⟨?_, hf.1⟩
  cases h : st.tab t with
  | none => rfl
  | some v =>
    rw [h] at hf
    exact absurd rfl hf.2

/-- The state after a written answer comes after. -/
theorem writeAt_ext (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) :
    Ext H st (writeAt H t u st) := by
  refine ⟨rfl, fun hf t' u' h => ?_, fun sid msg ctx n ph h => ⟨n, ph, h⟩, fun h => ?_⟩
  · have ht := (writeAt_fresh t u st hf).1
    have hne : t' ≠ t := fun e => by
      subst e
      rw [ht] at h
      cases h
    change (st.tab.cacheQuery t u) t' = some u'
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h
  · change (st.failed || _) = true
    rw [h]
    rfl

/-- The state after several written answers comes after. -/
theorem foldl_writeAt_ext {β : Type} (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) :
    Ext H st (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st) := by
  induction l generalizing st with
  | nil => exact Ext.refl st
  | cons b l ih =>
    rw [List.foldl_cons]
    exact (writeAt_ext (g b) (u b) st).trans (ih _)

/-- **A hash query of the simulator**: the state after comes after, and its table holds the
answer at the input. -/
theorem simHash_ext (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : Ext H st z.2 ∧ z.2.tab t = some z.1 := by
  cases ht : st.tab t with
  | some v =>
    rw [simHash_of_some H t st v ht, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨Ext.refl st, ht⟩
  | none =>
    rw [simHash_of_none H t st ht] at hz
    obtain ⟨v, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨drawAt_ext t v st ht, QueryCache.cacheQuery_self _ _ _⟩

/-- One query on the simulator's oracles: the state after comes after. -/
theorem simBase_step_ext (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (z : (unifSpec + S.roSpec).Range t × SimState H)
    (hz : z ∈ support ((simBase H t).run st)) : Ext H st z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Ext.refl st
  · exact (simHash_ext t st z hz).1

/-- A public operation of the scheme on the simulator's oracles: the state after comes
after. -/
theorem simBase_ext {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) :
    Ext H st z.2 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Ext.refl st
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact (simBase_step_ext t st w hw).trans (ih w.1 w.2 hz)

variable (H)

/-- **The table of the game against the state of the simulator.** -/
structure Cpl (st : SimState H) (G : S.roSpec.QueryCache) : Prop where
  /-- What the simulator's table does not hold, the game's does not hold. -/
  none_none : ∀ t, st.tab t = none → G t = none
  /-- What the game's table holds, the simulator's holds. -/
  sub : ∀ t u, G t = some u → st.tab t = some u
  /-- What the simulator's table holds and the game's does not is of the written kind. -/
  written : ∀ t, st.tab t ≠ none → G t = none → Wk H st t

variable {H}

/-- The relation passes to a later state with the same table and the flag down. -/
theorem Cpl.frame {st st' : SimState H} {G : S.roSpec.QueryCache} (hC : Cpl H st G)
    (he : Ext H st st') (ht : st'.tab = st.tab) (hf : ¬st'.failed = true) : Cpl H st' G :=
  ⟨fun t h => hC.none_none t (by rw [← ht]; exact h),
    fun t u h => by rw [ht]; exact hC.sub t u h,
    fun t h hG => (hC.written t (by rw [← ht]; exact h) hG).ext he hf⟩

/-- The relation after an answer drawn on both sides. -/
theorem Cpl.draw {st : SimState H} {G : S.roSpec.QueryCache} (hC : Cpl H st G) (t : S.ιRO)
    (ht : st.tab t = none) (u : S.roSpec.Range t) (hf : ¬(drawAt H t u st).failed = true) :
    Cpl H (drawAt H t u st) (G.cacheQuery t u) := by
  refine ⟨fun t' h => ?_, fun t' u' h => ?_, fun t' h hG => ?_⟩
  · have hne : t' ≠ t := fun e => by
      rw [e] at h
      change (st.tab.cacheQuery t u) t = none at h
      rw [QueryCache.cacheQuery_self] at h
      cases h
    change (st.tab.cacheQuery t u) t' = none at h
    rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact hC.none_none t' h
  · change (st.tab.cacheQuery t u) t' = some u'
    rcases eq_or_ne t' t with rfl | hne
    · rw [QueryCache.cacheQuery_self] at h
      rw [QueryCache.cacheQuery_self]
      exact h
    · rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hC.sub t' u' h
  · have hne : t' ≠ t := fun e => by
      rw [e, QueryCache.cacheQuery_self] at hG
      cases hG
    rw [QueryCache.cacheQuery_of_ne _ _ hne] at hG
    change (st.tab.cacheQuery t u) t' ≠ none at h
    rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
    exact (hC.written t' h hG).ext (drawAt_ext t u st ht) hf

/-- The relation after an answer written at an input of the written kind. -/
theorem Cpl.write {st : SimState H} {G : S.roSpec.QueryCache} (hC : Cpl H st G) (t : S.ιRO)
    (u : S.roSpec.Range t) (hf : ¬(writeAt H t u st).failed = true)
    (hw : Wk H (writeAt H t u st) t) : Cpl H (writeAt H t u st) G := by
  have ht := (writeAt_fresh t u st hf).1
  refine ⟨fun t' h => ?_, fun t' u' h => ?_, fun t' h hG => ?_⟩
  · have hne : t' ≠ t := fun e => by
      rw [e] at h
      change (st.tab.cacheQuery t u) t = none at h
      rw [QueryCache.cacheQuery_self] at h
      cases h
    change (st.tab.cacheQuery t u) t' = none at h
    rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
    exact hC.none_none t' h
  · have h' := hC.sub t' u' h
    have hne : t' ≠ t := fun e => by
      subst e
      rw [ht] at h'
      cases h'
    change (st.tab.cacheQuery t u) t' = some u'
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h'
  · rcases eq_or_ne t' t with rfl | hne
    · exact hw
    · change (st.tab.cacheQuery t u) t' ≠ none at h
      rw [QueryCache.cacheQuery_of_ne _ _ hne] at h
      exact (hC.written t' h hG).ext (writeAt_ext t u st) hf

/-! ## A program of the forger, run with the table of the game -/

variable (H)

/-- A program of the forger on its state, run with the table of the game: the result, and the
state with the table. -/
def fr {α : Type} (x : SchemeComp S (α × SimState H)) (G : S.roSpec.QueryCache) :
    ProbComp (α × (SimState H × S.roSpec.QueryCache)) :=
  flatSt <$> schemeRun S x G

theorem fr_pure {α : Type} (a : α) (st : SimState H) (G : S.roSpec.QueryCache) :
    fr H (pure (a, st) : SchemeComp S _) G = pure (a, (st, G)) := by
  unfold fr
  rw [schemeRun_pure, map_pure]
  rfl

theorem fr_lift {α : Type} (m : ProbComp (α × SimState H)) (G : S.roSpec.QueryCache) :
    fr H (liftM m : SchemeComp S _) G = (fun z => (z.1, (z.2, G))) <$> m := by
  unfold fr
  rw [schemeRun_liftM, Functor.map_map]
  rfl

theorem fr_lift_bind {α β : Type} (d : ProbComp β) (f : β → SchemeComp S (α × SimState H))
    (G : S.roSpec.QueryCache) :
    fr H ((liftM d : SchemeComp S β) >>= f) G = d >>= fun x => fr H (f x) G := by
  unfold fr
  rw [schemeRun_bind, schemeRun_liftM, bind_map_left, map_bind]

theorem fr_bind {α β : Type} (x : SchemeComp S (β × SimState H))
    (f : β × SimState H → SchemeComp S (α × SimState H)) (G : S.roSpec.QueryCache) :
    fr H (x >>= f) G = fr H x G >>= fun z => fr H (f (z.1, z.2.1)) z.2.2 := by
  unfold fr
  rw [schemeRun_bind, map_bind, bind_map_left]
  rfl

/-- **A handler of the forger with the oracle of the game, as one handler** on the state and
the table. -/
def runImpl {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT (SimState H) (SchemeComp S))) :
    QueryImpl spec (StateT (SimState H × S.roSpec.QueryCache) ProbComp) :=
  ⟨fun t p => fr H ((impl t).run p.1) p.2⟩

/-- A run against a handler of the forger, with the table of the game, is the run against the
one handler. -/
theorem runImpl_run {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT (SimState H) (SchemeComp S))) {α : Type}
    (oa : OracleComp spec α) (st : SimState H) (G : S.roSpec.QueryCache) :
    fr H ((simulateQ impl oa).run st) G = (simulateQ (runImpl H impl) oa).run (st, G) := by
  unfold fr
  induction oa using OracleComp.inductionOn generalizing st G with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, schemeRun_bind, map_bind]
    change _ = (flatSt <$> schemeRun S ((impl t).run st) G) >>= _
    rw [bind_map_left]
    exact bind_congr fun w => ih w.1.1 w.1.2 w.2

/-! ## The comparison -/

/-- The relation of the two sides: the forger's state is the simulator's, and the table of
the game stands to it as `Cpl` says. -/
def CplR : SimState H → SimState H × S.roSpec.QueryCache → Prop :=
  fun s p => p.1 = s ∧ Cpl H s p.2

/-- The bad state of the comparison: the flag of the simulator is up. -/
def flagged : SimState H → Prop := fun s => s.failed = true

variable {H}

/-- A step of the simulator that the forger runs as it is: the two sides compare when the
outcomes whose flag is down keep the relation with the table of the game. -/
theorem lift_rel {α : Type} (m : ProbComp (α × SimState H)) (G : S.roSpec.QueryCache)
    (h : ∀ z ∈ support m, ¬z.2.failed = true → Cpl H z.2 G) :
    RelLe (CplR H) (flagged H) m ((fun z => (z.1, (z.2, G))) <$> m) := fun F' G' hF hFG => by
  rw [bind_map_left]
  refine prEvent_bind_mono_of_support m _ _ fun z hz => ?_
  by_cases hb : z.2.failed = true
  · rw [hF z hb]
    exact zero_le
  · exact hFG z.1 z.2 (z.2, G) hz hb ⟨rfl, h z hz hb⟩

/-- The oracle of the game at an input its table does not hold. -/
theorem ro_run_none (t : S.ιRO) (G : S.roSpec.QueryCache) (hG : G t = none) :
    (S.roSpec.randomOracle t).run G =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        pure (u, G.cacheQuery t u) := by
  rw [QueryImpl.withCaching_run_none _ hG, map_eq_bind_pure_comp]
  rfl

/-- **A hash query on the two sides**, from related states. -/
theorem hash_cpl (t : S.ιRO) (st : SimState H) (G : S.roSpec.QueryCache) (hC : Cpl H st G) :
    RelLe (CplR H) (flagged H) ((simHash H t).run st) (fr H ((fwdHash H t).run st) G) := by
  cases ht : st.tab t with
  | some v =>
    rw [simHash_of_some H t st v ht, fwdHash_of_some H t st v ht, fr_pure]
    exact RelLe.pure _ _ _ fun _ => ⟨rfl, hC⟩
  | none =>
    have hG := hC.none_none t ht
    have e : fr H ((fwdHash H t).run st) G =
        ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
          pure (u, (drawAt H t u st, G.cacheQuery t u)) := by
      rw [fwdHash_of_none H t st ht]
      unfold fr
      rw [schemeRun_bind, schemeRun_roQuery, ro_run_none t G hG, bind_assoc, map_bind]
      refine bind_congr fun u => ?_
      rw [pure_bind, schemeRun_pure, map_pure]
      rfl
    rw [simHash_of_none H t st ht, e]
    refine RelLe.bind_same _ fun u _ => ?_
    exact RelLe.pure _ _ _ fun hb => ⟨rfl, hC.draw t ht u hb⟩

/-- **A query of sampling or hashing on the two sides**, from related states. -/
theorem base_cpl (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : Cpl H st G) :
    RelLe (CplR H) (flagged H) ((simBase H t).run st) (fr H ((fwdBase H t).run st) G) := by
  rcases t with n | t
  · change RelLe _ _ ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _))
      (fr H (liftM ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) :
        SchemeComp S _) G)
    rw [fr_lift]
    refine lift_rel _ G fun z hz _ => ?_
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hC
  · exact hash_cpl t st G hC

/-- **A public operation of the scheme on the two sides**, from related states: on the
simulator's oracles, and on the forger's with the oracle of the game. -/
theorem base_run_cpl {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (G : S.roSpec.QueryCache) (hC : ¬st.failed = true → Cpl H st G) :
    RelLe (CplR H) (flagged H) ((simulateQ (simBase H) oa).run st)
      (fr H ((simulateQ (fwdBase H) oa).run st) G) := by
  rw [runImpl_run]
  refine RelLe.simulateQ_run (simBase H) (runImpl H (fwdBase H)) (fun t s s' _ hR => ?_)
    (fun t s hs z hz => (simBase_step_ext t s z hz).flag hs) oa st (st, G)
    fun hb => ⟨rfl, hC hb⟩
  obtain ⟨st', G'⟩ := s'
  obtain ⟨rfl, hC'⟩ := hR
  exact base_cpl t _ G' hC'

end Group101Proof
