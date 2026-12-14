import Group101Proof.Sim.G4aGames

/-!
# Every step of the game G4a lets a kept answer be drawn when it is asked

`Sim/Plan.md`, section 5, game G4, the route for the comparison, step (i). For an input `t`
of the oracle, every step of the game G4a has the property `Eager` of `Sim/G4Eager.lean`
with a uniform answer kept at `t`: from a state in which neither the table nor the answers
kept hold `t`, to keep a uniform answer at `t` and make the step is to make the step and
then, where `t` is still not held, to keep a uniform answer at `t`.

* `EagerAt`: the property at an input;
* `Grow`: the second state holds every input that the first holds; every step of G4a gives
  such a state (`hash4a_grow`, `base4a_run_grow`, `sign4a_grow`, `sim4a_grow`);
* `sideAsk_eager`, `hash4a_eager`, `base4a_eager`, `base4a_run_eager`: the oracle;
* `sign3_putP_start`, `sign3_putP_next`, `sign3_putP_round2`, `sign3_start_frame`,
  `sign3_next_frame`, `sign3_round2_frame`: the `start`, `next` and `round2` steps of G3 do
  not read the answers kept, and what they do to the table;
* `core2_eager`, `keepSeed_eager`, `keepSeeds_eager`, `sideStep_eager`, `sideTail_eager`:
  the `round2` query with each seed drawn when its slot is handled;
* `keepSeeds_seqFold`, `keepSeedsV_law`, `sideStepV_law`, `round2A_law`: the `round2` query
  of G4a, which draws the seeds of all slots first, has the law of that query, so it has the
  property too (`Eager.of_law`); `keepAt_grow`, `keepSeedsV_grow`, `sideStepV_grow`;
* `round3B_eager`, `finishB_eager`: the `round3` and `finish` queries;
* `sign4a_eager`, `sim4a_eager`, `sim4a_run_eager`: a signing query, a query of the
  adversary and the second stage.

The law `seedAns_uniform` is used for a seed kept: a seed written as an answer from a uniform
seed is a uniform answer. No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The property `Eager` at the input `t`**, for a uniform answer kept at `t`. -/
abbrev EagerAt (t : S.ιRO) {α : Type} (mx : G3St H → ProbComp (α × G3St H)) : Prop :=
  Eager ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) (fun y : G3St H => y.heldAt t)
    (fun u y => y.putP t u) mx

variable {H}

/-- The second state holds every input that the first holds. -/
def Grow (y y' : G3St H) : Prop := ∀ t, y.heldAt t = true → y'.heldAt t = true

theorem Grow.refl (y : G3St H) : Grow y y := fun _ h => h

theorem Grow.trans {x y z : G3St H} (h1 : Grow x y) (h2 : Grow y z) : Grow x z :=
  fun t h => h2 t (h1 t h)

/-- Two states with the same answer at an input, in the table and among the answers kept,
hold it alike. -/
theorem G3St.heldAt_congr {y y' : G3St H} {t : S.ιRO} (h1 : y'.g.st.tab t = y.g.st.tab t)
    (h2 : y'.g.pend t = y.g.pend t) : y'.heldAt t = y.heldAt t := by
  unfold G3St.heldAt
  rw [h1, h2]

/-- An input of the table is held. -/
theorem G3St.heldAt_of_tab {y : G3St H} {t : S.ιRO} (h : (y.g.st.tab t).isSome = true) :
    y.heldAt t = true := by
  unfold G3St.heldAt
  rw [h]
  rfl

/-- A state whose table has lost no answer and whose answers kept are the same holds every
input that the first holds. -/
theorem grow_of_tab {y y' : G3St H}
    (ht : ∀ t, (y.g.st.tab t).isSome = true → (y'.g.st.tab t).isSome = true)
    (hp : y'.g.pend = y.g.pend) : Grow y y' := by
  intro t h
  unfold G3St.heldAt at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · rw [ht t h1]
    rfl
  · rw [hp, h2]
    exact Bool.or_true _

/-- A hash query and a public operation of the scheme on the oracles of G3 give a state that
holds every input the first holds. -/
theorem Base3.grow {y y' : G3St H} (b : Base3 y y') : Grow y y' :=
  grow_of_tab (fun t h => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [b.tab t u hu]
    rfl) b.pend

variable (H)

/-! ## A fresh answer, and the hash query of G3 -/

theorem fresh3_putP (y : G3St H) (t t' : S.ιRO) (u : S.roSpec.Range t)
    (v : S.roSpec.Range t') : fresh3 H (y.putP t u) t' v = (fresh3 H y t' v).putP t u := by
  unfold fresh3
  generalize H.cmtVal t' v = o
  cases o <;> rfl

theorem fresh3_tab_self (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (fresh3 H y t u).g.st.tab t = some u := by
  unfold fresh3
  rw [G3St.see_g]
  exact QueryCache.cacheQuery_self _ _ _

theorem fresh3_tab_ne (y : G3St H) {t t' : S.ιRO} (h : t' ≠ t) (u : S.roSpec.Range t) :
    (fresh3 H y t u).g.st.tab t' = y.g.st.tab t' := by
  unfold fresh3
  rw [G3St.see_g]
  exact QueryCache.cacheQuery_of_ne _ _ h

theorem fresh3_pend (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (fresh3 H y t u).g.pend = y.g.pend := by
  unfold fresh3
  rw [G3St.see_g]
  rfl

theorem heldAt_fresh3_self (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (fresh3 H y t u).heldAt t = true :=
  G3St.heldAt_of_tab (by rw [fresh3_tab_self]; rfl)

theorem heldAt_fresh3_ne (y : G3St H) {t t' : S.ιRO} (h : t' ≠ t) (u : S.roSpec.Range t) :
    (fresh3 H y t u).heldAt t' = y.heldAt t' :=
  G3St.heldAt_congr (fresh3_tab_ne H y h u) (by rw [fresh3_pend])

/-- **The hash query of G3 does not read the answers kept.** -/
theorem hash3_putP (t t' : S.ιRO) (y : G3St H) (u : S.roSpec.Range t) :
    (hash3 H t').run (y.putP t u) =
      (fun w : S.roSpec.Range t' × G3St H => (w.1, w.2.putP t u)) <$> (hash3 H t').run y := by
  rcases h : y.g.st.tab t' with _ | v
  · rw [hash3_run_none H t' y h, hash3_run_none H t' (y.putP t u) h, map_bind]
    refine bind_congr fun v => ?_
    rw [map_pure, fresh3_putP]
  · rw [hash3_run_some H t' y v h, hash3_run_some H t' (y.putP t u) v h, map_pure]
    rfl

/-- The hash query of G3 at an input other than `t` holds `t` as before. -/
theorem hash3_heldAt_ne {t t' : S.ιRO} (h : t ≠ t') (y : G3St H)
    (z : S.roSpec.Range t' × G3St H) (hz : z ∈ support ((hash3 H t').run y)) :
    z.2.heldAt t = y.heldAt t := by
  rcases hash3_cases H t' y z hz with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]
    rfl
  · rw [e]
    exact heldAt_fresh3_ne H y h z.1

/-! ## The oracle with answers kept beside it -/

/-- What an answer asked beside the table leaves: the state, or the state with an answer
kept at the input, which was not held. -/
theorem sideAsk_mem (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support (sideAsk H t y)) :
    z.2 = y ∨ (y.heldAt t = false ∧ z.2 = y.putP t z.1) := by
  rcases h1 : y.g.st.tab t with _ | u
  · rcases h2 : y.g.pend t with _ | u
    · rw [sideAsk_fresh H t y h1 h2] at hz
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      refine Or.inr ⟨?_, rfl⟩
      unfold G3St.heldAt
      rw [h1, h2]
      rfl
    · rw [sideAsk_pend H t y u h1 h2] at hz
      rw [mem_pure_eq hz]
      exact Or.inl rfl
  · rw [sideAsk_tab H t y u h1] at hz
    rw [mem_pure_eq hz]
    exact Or.inl rfl

theorem grow_putP (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : Grow y (y.putP t u) := by
  intro t' h
  rcases eq_or_ne t' t with rfl | hne
  · exact G3St.heldAt_putP_self y _ u
  · rw [G3St.heldAt_putP_ne y hne u]
    exact h

theorem sideAsk_grow (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support (sideAsk H t y)) : Grow y z.2 := by
  rcases sideAsk_mem H t y z hz with e | ⟨-, e⟩
  · rw [e]
    exact Grow.refl y
  · rw [e]
    exact grow_putP H y t z.1

/-- **An answer asked beside the table lets a kept answer be drawn when it is asked.** -/
theorem sideAsk_eager (t t' : S.ιRO) : EagerAt H t (sideAsk H t') := by
  rcases eq_or_ne t' t with rfl | hne
  · intro s hs K
    obtain ⟨h1, h2⟩ := G3St.not_held hs
    have e : ∀ u : S.roSpec.Range t', sideAsk H t' (s.putP t' u) = pure (u, s.putP t' u) :=
      fun u => sideAsk_pend H t' (s.putP t' u) u h1 (QueryCache.cacheQuery_self _ _ _)
    simp only [e, pure_bind]
    rw [sideAsk_fresh H t' s h1 h2, bind_assoc]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ?_
    rw [pure_bind, ite_eq_left (G3St.heldAt_putP_self s t' u)]
  · refine Eager.of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
    · rcases h1 : s.g.st.tab t' with _ | v
      · rcases h2 : s.g.pend t' with _ | v
        · rw [sideAsk_fresh H t' s h1 h2,
            sideAsk_fresh H t' (s.putP t u) h1
              ((QueryCache.cacheQuery_of_ne _ _ hne).trans h2), map_bind]
          refine bind_congr fun v => ?_
          rw [map_pure, G3St.putP_comm s hne.symm u v]
        · rw [sideAsk_pend H t' s v h1 h2,
            sideAsk_pend H t' (s.putP t u) v h1
              ((QueryCache.cacheQuery_of_ne _ _ hne).trans h2), map_pure]
      · rw [sideAsk_tab H t' s v h1, sideAsk_tab H t' (s.putP t u) v h1, map_pure]
    · rcases sideAsk_mem H t' s w hw with e | ⟨-, e⟩
      · rw [e]
        exact hs
      · rw [e, G3St.heldAt_putP_ne s hne.symm w.1]
        exact hs

/-- What a hash query of G4a gives: what the hash query of G3 gives, or the answer kept with
the state after it. -/
theorem hash4a_cases (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) :
    z ∈ support ((hash3 H t).run y) ∨
      (y.g.st.tab t = none ∧ y.g.pend t = some z.1 ∧ z.2 = fresh3 H (y.dropP t) t z.1) := by
  rcases h1 : y.g.st.tab t with _ | u
  · rcases h2 : y.g.pend t with _ | u
    · rw [hash4a_none H t y h2] at hz
      exact Or.inl hz
    · rw [hash4a_pend H t y u h1 h2] at hz
      rw [mem_pure_eq hz]
      exact Or.inr ⟨rfl, rfl, rfl⟩
  · rw [hash4a_tab H t y u h1] at hz
    exact Or.inl hz

/-- **A hash query of G4a gives a state that holds every input the first holds.** -/
theorem hash4a_grow (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : Grow y z.2 := by
  rcases hash4a_cases H t y z hz with h | ⟨-, -, e⟩
  · exact (hash3_base3 H t y z h).grow
  · rw [e]
    intro t' h
    rcases eq_or_ne t' t with rfl | hne
    · exact heldAt_fresh3_self H _ _ _
    · rw [heldAt_fresh3_ne H _ hne, G3St.heldAt_dropP_ne y hne]
      exact h

/-- **A hash query of G4a lets a kept answer be drawn when it is asked.** -/
theorem hash4a_eager (t t' : S.ιRO) : EagerAt H t (fun y => (hash4a H t').run y) := by
  rcases eq_or_ne t' t with rfl | hne
  · intro s hs K
    obtain ⟨h1, h2⟩ := G3St.not_held hs
    have e : ∀ u : S.roSpec.Range t',
        (hash4a H t').run (s.putP t' u) = pure (u, fresh3 H s t' u) := fun u => by
      rw [hash4a_pend H t' (s.putP t' u) u h1 (QueryCache.cacheQuery_self _ _ _),
        G3St.dropP_putP s t' u h2]
    simp only [e, pure_bind]
    rw [hash4a_none H t' s h2, hash3_run_none H t' s h1, bind_assoc]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ => ?_
    rw [pure_bind, ite_eq_left (heldAt_fresh3_self H s t' u)]
  · refine Eager.of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
    · rcases h1 : s.g.st.tab t' with _ | v
      · rcases h2 : s.g.pend t' with _ | v
        · rw [hash4a_none H t' s h2,
            hash4a_none H t' (s.putP t u) ((QueryCache.cacheQuery_of_ne _ _ hne).trans h2),
            hash3_putP]
        · rw [hash4a_pend H t' s v h1 h2,
            hash4a_pend H t' (s.putP t u) v h1
              ((QueryCache.cacheQuery_of_ne _ _ hne).trans h2), map_pure,
            G3St.dropP_putP_ne s hne.symm u, fresh3_putP]
      · rw [hash4a_tab H t' s v h1, hash4a_tab H t' (s.putP t u) v h1, hash3_putP]
    · rcases hash4a_cases H t' s w hw with h | ⟨-, -, e⟩
      · rw [hash3_heldAt_ne H hne.symm s w h]
        exact hs
      · rw [e, heldAt_fresh3_ne H _ hne.symm, G3St.heldAt_dropP_ne s hne.symm]
        exact hs

/-- One query on the oracles of G4a gives a state that holds every input the first holds. -/
theorem base4a_grow (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base4a H t).run y)) :
    Grow y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Grow.refl y
  · exact hash4a_grow H t y z hz

/-- **A public operation of the scheme on the oracles of G4a gives a state that holds every
input the first holds.** -/
theorem base4a_run_grow {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) : Grow y z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base4a H) (fun y' => Grow y y') (fun t s hs w hw => hs.trans (base4a_grow H t s w hw)) oa
    (Grow.refl y) z hz

/-- One query on the oracles of G4a lets a kept answer be drawn when it is asked. -/
theorem base4a_eager (t : S.ιRO) (t' : (unifSpec + S.roSpec).Domain) :
    EagerAt H t (fun y => (base4a H t').run y) := by
  rcases t' with n | t'
  · refine Eager.of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
    · change (fun a => (a, s.putP t u)) <$> (liftM (unifSpec.query n) : ProbComp _) =
        (fun w : _ × G3St H => (w.1, w.2.putP t u)) <$>
          ((fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _))
      rw [Functor.map_map]
    · change w ∈ support ((fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact hs
  · exact hash4a_eager H t t'

/-- **A public operation of the scheme on the oracles of G4a lets a kept answer be drawn when
it is asked.** -/
theorem base4a_run_eager (t : S.ιRO) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) :
    EagerAt H t (fun y => (simulateQ (base4a H) oa).run y) :=
  Eager.simulateQ_run (base4a H) (fun t' => base4a_eager H t t')
    (fun t' s hs w hw => base4a_grow H t' s w hw t hs) oa

/-! ## The `start`, `next` and `round2` steps of G3 do not read the answers kept -/

theorem sign3_putP_start (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (y : G3St H)
    (t : S.ιRO) (u : S.roSpec.Range t) :
    sign3 H true p (.start sid msg ctx) (y.putP t u) =
      (fun w : Option B32 × G3St H => (w.1, w.2.putP t u)) <$>
        sign3 H true p (.start sid msg ctx) y := by
  change (fun r : Option B32 × G2St H => (r.1, (y.putP t u).see r.1 r.2)) <$>
      signG H p (.start sid msg ctx) (y.putP t u).g =
    (fun w : Option B32 × G3St H => (w.1, w.2.putP t u)) <$>
      ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$>
        signG H p (.start sid msg ctx) y.g)
  by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
  · obtain ⟨k, hk, hs⟩ := hc
    rw [signG_start_some H p sid msg ctx y.g k hk hs,
      signG_start_some H p sid msg ctx (y.putP t u).g k hk hs]
    simp only [map_bind, map_pure]
    rfl
  · rw [signG_start_none H p sid msg ctx y.g hc, signG_start_none H p sid msg ctx (y.putP t u).g hc]
    simp only [map_pure]
    rfl

theorem sign3_putP_next (p : S.Piece) (sid : B32) (y : G3St H) (t : S.ιRO)
    (u : S.roSpec.Range t) :
    sign3 H true p (.next sid) (y.putP t u) =
      (fun w : Option B32 × G3St H => (w.1, w.2.putP t u)) <$> sign3 H true p (.next sid) y := by
  change (fun r : Option B32 × G2St H => (r.1, (y.putP t u).see r.1 r.2)) <$>
      signG H p (.next sid) (y.putP t u).g =
    (fun w : Option B32 × G3St H => (w.1, w.2.putP t u)) <$>
      ((fun r : Option B32 × G2St H => (r.1, y.see r.1 r.2)) <$> signG H p (.next sid) y.g)
  by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
  · obtain ⟨k, ss, hk, hs⟩ := hc
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [signG_next_some H p sid y.g k ss hk hs hlt,
        signG_next_some H p sid (y.putP t u).g k ss hk hs hlt]
      simp only [map_bind, map_pure]
      rfl
    · rw [signG_next_last H p sid y.g k ss hk hs hlt,
        signG_next_last H p sid (y.putP t u).g k ss hk hs hlt]
      simp only [map_pure]
      rfl
  · rw [signG_next_none H p sid y.g hc, signG_next_none H p sid (y.putP t u).g hc]
    simp only [map_pure]
    rfl

theorem sign3_putP_round2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (t : S.ιRO) (u : S.roSpec.Range t) :
    sign3 H true p (.round2 sid cmt) (y.putP t u) =
      (fun w : Option (Slot S → S.Rk) × G3St H => (w.1, w.2.putP t u)) <$>
        sign3 H true p (.round2 sid cmt) y := by
  change (fun r : Option (Slot S → S.Rk) × G2St H => (r.1, (y.putP t u).reveal sid cmt r.1 r.2)) <$>
      signG H p (.round2 sid cmt) (y.putP t u).g =
    (fun w : Option (Slot S → S.Rk) × G3St H => (w.1, w.2.putP t u)) <$>
      ((fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
        signG H p (.round2 sid cmt) y.g)
  by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs,
      signG_round2_some H p sid cmt (y.putP t u).g k msg ctx n c hk hs]
    simp only [map_bind, map_pure]
    refine bind_congr fun hd => congrArg pure (Prod.ext rfl ?_)
    dsimp only
    rw [G3St.reveal_some (y.putP t u) sid cmt _ _ k msg ctx n c hk hs,
      G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
    rfl
  · rw [signG_round2_none H p sid cmt y.g hc, signG_round2_none H p sid cmt (y.putP t u).g hc]
    simp only [map_pure]
    rfl

/-- What a `start` step of G3 leaves: the table and the answers kept. -/
theorem sign3_start_frame (strict : Bool) (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx)
    (y : G3St H) (z : Option B32 × G3St H)
    (hz : z ∈ support (sign3 H strict p (.start sid msg ctx) y)) :
    z.2.g.st.tab = y.g.st.tab ∧ z.2.g.pend = y.g.pend := by
  obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
    (fun r => y.see r.1 r.2) z hz
  by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
  · obtain ⟨k, hk, hs⟩ := hc
    rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
    obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [mem_pure_eq hr]
    exact ⟨rfl, rfl⟩
  · rw [signG_start_none H p sid msg ctx y.g hc] at hr
    rw [mem_pure_eq hr]
    exact ⟨rfl, rfl⟩

/-- What a `next` step of G3 leaves: the table and the answers kept. -/
theorem sign3_next_frame (strict : Bool) (p : S.Piece) (sid : B32) (y : G3St H)
    (z : Option B32 × G3St H) (hz : z ∈ support (sign3 H strict p (.next sid) y)) :
    z.2.g.st.tab = y.g.st.tab ∧ z.2.g.pend = y.g.pend := by
  obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g) (fun r => y.see r.1 r.2) z hz
  by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
  · obtain ⟨k, ss, hk, hs⟩ := hc
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, rfl⟩
    · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, rfl⟩
  · rw [signG_next_none H p sid y.g hc] at hr
    rw [mem_pure_eq hr]
    exact ⟨rfl, rfl⟩

/-- **What a `round2` step of G3 leaves**: the answers kept and the key; and the table, but
for the answer written at the input of the commitment hash of the vectors it answers with. -/
theorem sign3_round2_frame (strict : Bool) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (y : G3St H) (z : Option (Slot S → S.Rk) × G3St H)
    (hz : z ∈ support (sign3 H strict p (.round2 sid cmt) y)) :
    z.2.g.pend = y.g.pend ∧ z.2.g.st.key = y.g.st.key ∧
      ((z.1 = none ∧ z.2.g.st.tab = y.g.st.tab) ∨
        ∃ (k : SimKey S) (ownW : Slot S → S.Rk) (v : S.roSpec.Range (H.cmtIn k.tr k.h ownW)),
          y.g.st.key = some k ∧ z.1 = some ownW ∧
            z.2.g.st.tab = y.g.st.tab.cacheQuery (H.cmtIn k.tr k.h ownW) v) := by
  obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
    (fun r => y.reveal sid cmt r.1 r.2) z hz
  by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs] at hr
    obtain ⟨hd, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [mem_pure_eq hr]
    dsimp only
    rw [G3St.reveal_g]
    exact ⟨rfl, rfl, Or.inr ⟨k, _, _, hk, rfl, rfl⟩⟩
  · rw [signG_round2_none H p sid cmt y.g hc] at hr
    rw [mem_pure_eq hr]
    dsimp only
    rw [G3St.reveal_g]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-! ## The `round2` query -/

/-- A step that gives an answer and changes the state without looking at the input. -/
theorem eager_pure_map (t : S.ιRO) {α : Type} (a : α) (g : G3St H → G3St H)
    (hg : ∀ u y, g (y.putP t u) = (g y).putP t u) (hh : ∀ y, (g y).heldAt t = y.heldAt t) :
    EagerAt H t (fun y => (pure (a, g y) : ProbComp (α × G3St H))) := by
  refine Eager.of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
  · rw [map_pure, hg]
  · rw [mem_pure_eq hw]
    exact (hh s).trans hs

theorem grow_of_eq {y y' : G3St H} (h : ∀ t, y'.heldAt t = y.heldAt t) : Grow y y' :=
  fun t ht => (h t).trans ht

/-- The answer kept at the input written taken out, in a state with the key `k` and for the
vectors `ownW`. -/
theorem dropWritten_some (ownW : Slot S → S.Rk) (y : G3St H) (k : SimKey S)
    (hk : y.g.st.key = some k) :
    dropWritten H (some ownW) y = y.dropP (H.cmtIn k.tr k.h ownW) := by
  unfold dropWritten
  rw [hk]

/-- **The `round2` step of G3 with the answer kept at the input written taken out gives a
state that holds every input the first holds.** -/
theorem core2_grow (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (z : Option (Slot S → S.Rk) × G3St H) (hz : z ∈ support (core2 H p sid cmt y)) :
    Grow y z.2 := by
  unfold core2 at hz
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  obtain ⟨hp, hk, hcase⟩ := sign3_round2_frame H true p sid cmt y r hr
  rcases hcase with ⟨ho, htab⟩ | ⟨k, ownW, v, hk0, ho, htab⟩
  · rw [ho]
    exact grow_of_eq H fun t => G3St.heldAt_congr
      (by change r.2.g.st.tab.toFn t = _; rw [htab]) (by change r.2.g.pend.toFn t = _; rw [hp])
  · rw [ho, dropWritten_some H ownW r.2 k (hk.trans hk0)]
    intro t ht
    rcases eq_or_ne t (H.cmtIn k.tr k.h ownW) with rfl | hne
    · refine G3St.heldAt_of_tab ?_
      change (r.2.g.st.tab (H.cmtIn k.tr k.h ownW)).isSome = true
      rw [htab, QueryCache.cacheQuery_self]
      rfl
    · rw [G3St.heldAt_dropP_ne r.2 hne]
      refine (G3St.heldAt_congr ?_ (by rw [hp])).trans ht
      rw [htab, QueryCache.cacheQuery_of_ne _ _ hne]

theorem core2_bind (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) {β : Type}
    (K : Option (Slot S → S.Rk) × G3St H → ProbComp β) :
    core2 H p sid cmt y >>= K =
      sign3 H true p (.round2 sid cmt) y >>= fun r => K (r.1, dropWritten H r.1 r.2) :=
  (bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)

/-- **The `round2` step of G3 with the answer kept at the input written taken out lets a
kept answer be drawn when it is asked.** -/
theorem core2_eager (t : S.ιRO) (p : S.Piece) (sid : B32) (cmt : Party → B32) :
    EagerAt H t (core2 H p sid cmt) := by
  intro s hs K
  obtain ⟨hst, hsp⟩ := G3St.not_held hs
  have e : ∀ u : S.roSpec.Range t, core2 H p sid cmt (s.putP t u) >>= K =
      sign3 H true p (.round2 sid cmt) s >>= fun r =>
        K (r.1, dropWritten H r.1 (r.2.putP t u)) := fun u => by
    rw [core2_bind, sign3_putP_round2]
    exact bind_map_left _ _ _
  simp only [e]
  rw [OracleComp.prEvent_bind_bind_swap, core2_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun r hr => ?_
  obtain ⟨hp, hk, hcase⟩ := sign3_round2_frame H true p sid cmt s r hr
  rcases hcase with ⟨ho, htab⟩ | ⟨k, ownW, v, hk0, ho, htab⟩
  · have e1 : ∀ y' : G3St H, dropWritten H r.1 y' = y' := fun y' => by
      rw [ho]
      rfl
    simp only [e1]
    have hh : r.2.heldAt t = false :=
      (G3St.heldAt_congr (by rw [htab]) (by rw [hp])).trans hs
    rw [ite_eq_right (by rw [hh]; exact Bool.false_ne_true)]
  · have hkr : r.2.g.st.key = some k := hk.trans hk0
    have e1 : ∀ y' : G3St H, y'.g.st.key = some k →
        dropWritten H r.1 y' = y'.dropP (H.cmtIn k.tr k.h ownW) := fun y' hy' => by
      rw [ho]
      exact dropWritten_some H ownW y' k hy'
    by_cases hx : H.cmtIn k.tr k.h ownW = t
    · subst hx
      have e2 : ∀ u, dropWritten H r.1 (r.2.putP _ u) = dropWritten H r.1 r.2 := fun u => by
        rw [e1 _ hkr, e1 (r.2.putP _ u) hkr, G3St.dropP_putP_same]
      simp only [e2]
      rw [OracleComp.prEvent_bind_const]
      have hh : (dropWritten H r.1 r.2).heldAt (H.cmtIn k.tr k.h ownW) = true := by
        rw [e1 _ hkr]
        refine G3St.heldAt_of_tab ?_
        change (r.2.g.st.tab (H.cmtIn k.tr k.h ownW)).isSome = true
        rw [htab, QueryCache.cacheQuery_self]
        rfl
      rw [ite_eq_left hh]
    · have e2 : ∀ u, dropWritten H r.1 (r.2.putP t u) = (dropWritten H r.1 r.2).putP t u :=
        fun u => by
          rw [e1 _ hkr, e1 (r.2.putP t u) hkr, G3St.dropP_putP_ne r.2 (Ne.symm hx)]
      simp only [e2]
      have hh : (dropWritten H r.1 r.2).heldAt t = false := by
        rw [e1 _ hkr, G3St.heldAt_dropP_ne r.2 (Ne.symm hx)]
        refine (G3St.heldAt_congr ?_ (by rw [hp])).trans hs
        rw [htab, QueryCache.cacheQuery_of_ne _ _ (Ne.symm hx)]
      rw [ite_eq_right (by rw [hh]; exact Bool.false_ne_true)]

/-- A seed written as an answer, drawn uniformly, is a uniform answer, for whatever
follows. -/
theorem prEvent_seedAns (mu : H.Mu) (hi : H.High)
    (Φ : S.roSpec.Range (H.chalIn mu hi) → ProbComp Prop) :
    prEvent (($ᵗ H.Seed : ProbComp H.Seed) >>= fun sd => Φ (H.seedAns mu hi sd)) =
      prEvent (($ᵗ S.roSpec.Range (H.chalIn mu hi) :
        ProbComp (S.roSpec.Range (H.chalIn mu hi))) >>= Φ) := by
  have h := ((seedAns_uniform H mu hi).bind_left Φ).prEvent_eq (fun p => p)
  rw [id_map', id_map', bind_map_left] at h
  exact h

theorem keepSeed_mem (mu : H.Mu) (hi : H.High) (y : G3St H) (z : Unit × G3St H)
    (hz : z ∈ support (keepSeed H mu hi y)) :
    z.2 = y ∨ ∃ u, z.2 = y.putP (H.chalIn mu hi) u := by
  unfold keepSeed at hz
  obtain ⟨sd, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  unfold G3St.keepAt
  by_cases h : y.heldAt (H.chalIn mu hi) = true
  · rw [ite_eq_left h]
    exact Or.inl rfl
  · rw [ite_eq_right h]
    exact Or.inr ⟨_, rfl⟩

theorem keepSeed_grow (mu : H.Mu) (hi : H.High) (y : G3St H) (z : Unit × G3St H)
    (hz : z ∈ support (keepSeed H mu hi y)) : Grow y z.2 := by
  rcases keepSeed_mem H mu hi y z hz with e | ⟨u, e⟩
  · rw [e]
    exact Grow.refl y
  · rw [e]
    exact grow_putP H y _ u

/-- **A seed kept lets a kept answer be drawn when it is asked.** Where the seed is kept at
the input looked at, it is itself a uniform answer of that input (`seedAns_uniform`). -/
theorem keepSeed_eager (t : S.ιRO) (mu : H.Mu) (hi : H.High) : EagerAt H t (keepSeed H mu hi) := by
  by_cases ht : H.chalIn mu hi = t
  · subst ht
    intro s hs K
    replace hs : s.heldAt (H.chalIn mu hi) = false := hs
    have e1 : ∀ u : S.roSpec.Range (H.chalIn mu hi),
        keepSeed H mu hi (s.putP _ u) >>= K =
          ($ᵗ H.Seed : ProbComp H.Seed) >>= fun _ => K ((), s.putP _ u) := fun u => by
      unfold keepSeed G3St.keepAt
      rw [bind_assoc]
      refine bind_congr fun sd => ?_
      rw [pure_bind, ite_eq_left (G3St.heldAt_putP_self s _ u)]
    have e2 : keepSeed H mu hi s = ($ᵗ H.Seed : ProbComp H.Seed) >>= fun sd =>
        pure ((), s.putP (H.chalIn mu hi) (H.seedAns mu hi sd)) := by
      unfold keepSeed G3St.keepAt
      refine bind_congr fun sd => ?_
      rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true)]
    simp only [e1]
    rw [e2, bind_assoc]
    simp only [pure_bind, G3St.heldAt_putP_self, ↓reduceIte]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun u => K ((), s.putP (H.chalIn mu hi) u)) fun u _ =>
        OracleComp.prEvent_bind_const _ _) ?_
    exact (prEvent_seedAns H mu hi fun u => K ((), s.putP (H.chalIn mu hi) u)).symm
  · refine Eager.of_comm (fun u s _ => ?_) (fun s hs w hw => ?_)
    · unfold keepSeed
      rw [map_bind]
      refine bind_congr fun sd => ?_
      rw [map_pure]
      refine congrArg pure (Prod.ext rfl ?_)
      change (s.putP t u).keepAt (H.chalIn mu hi) (H.seedAns mu hi sd) =
        (s.keepAt (H.chalIn mu hi) (H.seedAns mu hi sd)).putP t u
      unfold G3St.keepAt
      rw [G3St.heldAt_putP_ne s ht u]
      by_cases h : s.heldAt (H.chalIn mu hi) = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, G3St.putP_comm s (Ne.symm ht) u]
    · rcases keepSeed_mem H mu hi s w hw with e | ⟨v, e⟩
      · rw [e]
        exact hs
      · rw [e, G3St.heldAt_putP_ne s (Ne.symm ht) v]
        exact hs

theorem keepSeeds_grow (mu : H.Mu) (ws : Party → Slot S → S.Rk) (l : List (Slot S)) :
    ∀ (y : G3St H) (z : Unit × G3St H), z ∈ support (keepSeeds H mu ws l y) → Grow y z.2 := by
  induction l with
  | nil =>
    intro y z hz
    rw [mem_pure_eq hz]
    exact Grow.refl y
  | cons s l ih =>
    intro y z hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact (keepSeed_grow H mu _ y r hr).trans (ih r.2 z hz)

/-- **The seeds of the slots kept let a kept answer be drawn when it is asked.** -/
theorem keepSeeds_eager (t : S.ιRO) (mu : H.Mu) (ws : Party → Slot S → S.Rk)
    (l : List (Slot S)) : EagerAt H t (keepSeeds H mu ws l) := by
  induction l with
  | nil => exact eager_pure_map H t () (fun y => y) (fun _ _ => rfl) (fun _ => rfl)
  | cons s l ih =>
    exact Eager.bind (keepSeed_eager H t mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
      (fun _ => ih) (fun _ y hy w hw => keepSeeds_grow H mu ws l y w hw t hy)

/-- What G4a adds at a `round2`, where the step answered, the session has revealed and the
vectors were found. -/
theorem sideStep_found (sid : B32) (ownW : Slot S → S.Rk) (y : G3St H) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (ws : Party → Slot S → S.Rk) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hf : y.found sid = some ws) :
    sideStep H sid (some ownW) y =
      sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
        keepSeeds H (H.muRead k.tr msg ctx a.1) ws (List.finRange S.slots) a.2 := by
  unfold sideStep
  rw [hk, hs, hf]

/-- Elsewhere G4a adds nothing. -/
theorem sideStep_else (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws) :
    sideStep H sid o y = pure ((), y) := by
  unfold sideStep
  split
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    exact absurd ⟨ownW, k, msg, ctx, n, cmts, fd, own, z, ws, rfl, hk, hs, hf⟩ hne
  · rfl

theorem sideStep_grow (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (z : Unit × G3St H) (hz : z ∈ support (sideStep H sid o y)) : Grow y z.2 := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStep_found H sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hz
    obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact (sideAsk_grow H _ y a ha).trans (keepSeeds_grow H _ ws _ a.2 z hz)
  · rw [sideStep_else H sid o y hc] at hz
    rw [mem_pure_eq hz]
    exact Grow.refl y

/-- **What G4a adds at a `round2` lets a kept answer be drawn when it is asked.** -/
theorem sideStep_eager (t : S.ιRO) (sid : B32) (o : Option (Slot S → S.Rk)) :
    EagerAt H t (sideStep H sid o) := by
  intro s hs K
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ s.g.st.key = some k ∧
      s.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ s.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hss, hf⟩ := hc
    have e : ∀ u : S.roSpec.Range t, sideStep H sid (some ownW) (s.putP t u) =
        sideAsk H (H.muIn k.tr msg ctx) (s.putP t u) >>= fun a =>
          keepSeeds H (H.muRead k.tr msg ctx a.1) ws (List.finRange S.slots) a.2 := fun u =>
      sideStep_found H sid ownW (s.putP t u) k msg ctx n cmts fd own z0 ws hk hss hf
    simp only [e]
    rw [sideStep_found H sid ownW s k msg ctx n cmts fd own z0 ws hk hss hf]
    exact (Eager.bind (sideAsk_eager H t (H.muIn k.tr msg ctx))
      (fun a => keepSeeds_eager H t (H.muRead k.tr msg ctx a) ws (List.finRange S.slots))
      (fun a y hy w hw => keepSeeds_grow H _ ws _ y w hw t hy)) s hs K
  · have e : ∀ u : S.roSpec.Range t, sideStep H sid o (s.putP t u) = pure ((), s.putP t u) :=
      fun u => sideStep_else H sid o (s.putP t u) hc
    simp only [e]
    rw [sideStep_else H sid o s hc]
    exact (eager_pure_map H t () (fun y => y) (fun _ _ => rfl) (fun _ => rfl)) s hs K

theorem sideTail_grow (side : Bool) (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (z : Option (Slot S → S.Rk) × G3St H) (hz : z ∈ support (sideTail H side sid o y)) :
    Grow y z.2 := by
  unfold sideTail at hz
  cases side
  · rw [ite_eq_right Bool.false_ne_true] at hz
    rw [mem_pure_eq hz]
    exact Grow.refl y
  · rw [ite_eq_left rfl] at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact sideStep_grow H sid o y r hr

/-- What follows the step of G3 at a `round2` lets a kept answer be drawn when it is
asked. -/
theorem sideTail_eager (t : S.ιRO) (side : Bool) (sid : B32) (o : Option (Slot S → S.Rk)) :
    EagerAt H t (sideTail H side sid o) := by
  cases side
  · have e : sideTail H false sid o = fun y => pure (o, y) := funext fun y => by
      unfold sideTail
      rw [ite_eq_right Bool.false_ne_true]
    rw [e]
    exact eager_pure_map H t o (fun y => y) (fun _ _ => rfl) (fun _ => rfl)
  · have e : sideTail H true sid o =
        fun y => sideStep H sid o y >>= fun r => pure (o, r.2) := funext fun y => by
      unfold sideTail
      rw [ite_eq_left rfl]
    rw [e]
    exact Eager.bind (sideStep_eager H t sid o)
      (fun _ => eager_pure_map H t o (fun y => y) (fun _ _ => rfl) (fun _ => rfl))
      (fun _ y hy w hw => by rw [mem_pure_eq hw]; exact hy)

/-! ## The `round2` query with the seeds drawn first -/

theorem keepAt_grow (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) : Grow y (y.keepAt t u) := by
  unfold G3St.keepAt
  by_cases h : y.heldAt t = true
  · rw [ite_eq_left h]
    exact Grow.refl y
  · rw [ite_eq_right h]
    exact grow_putP H y t u

theorem keepSeedsV_grow (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) : Grow y (keepSeedsV H mu ws seed y) := by
  unfold keepSeedsV
  generalize List.finRange S.slots = l
  induction l generalizing y with
  | nil => exact Grow.refl y
  | cons s l ih =>
    rw [List.foldl_cons]
    exact (keepAt_grow H y _ _).trans (ih _)

/-- The seeds kept, each drawn when its slot is handled, as a state changed once for every
slot. -/
theorem keepSeeds_seqFold (mu : H.Mu) (ws : Party → Slot S → S.Rk) :
    ∀ (l : List (Slot S)) (y : G3St H),
      keepSeeds H mu ws l y = (fun y' : G3St H => ((), y')) <$>
        seqFold ($ᵗ H.Seed : ProbComp H.Seed) (fun (s : Slot S) (sd : H.Seed) (y : G3St H) =>
          y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
            (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) sd)) l y
  | [], y => by
    change (pure ((), y) : ProbComp (Unit × G3St H)) =
      (fun y' : G3St H => ((), y')) <$> (pure y : ProbComp (G3St H))
    rw [map_pure]
  | s :: l, y => by
    change (keepSeed H mu (H.high (ws 0 s + ws 1 s + ws 2 s)) y >>= fun r =>
        keepSeeds H mu ws l r.2) =
      (fun y' : G3St H => ((), y')) <$> (($ᵗ H.Seed : ProbComp H.Seed) >>= fun sd =>
        seqFold ($ᵗ H.Seed : ProbComp H.Seed) (fun (s : Slot S) (sd : H.Seed) (y : G3St H) =>
          y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
            (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) sd)) l
          (y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
            (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) sd)))
    unfold keepSeed
    rw [bind_assoc, map_bind]
    refine bind_congr fun sd => ?_
    rw [pure_bind]
    exact keepSeeds_seqFold mu ws l _

/-- **The seeds of the slots drawn first and kept have the law of the seeds drawn each when
its slot is handled**, for whatever follows. -/
theorem keepSeedsV_law (mu : H.Mu) (ws : Party → Slot S → S.Rk) (y : G3St H)
    (K : Unit × G3St H → ProbComp Prop) :
    prEvent (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        K ((), keepSeedsV H mu ws seed y)) =
      prEvent (keepSeeds H mu ws (List.finRange S.slots) y >>= K) := by
  rw [keepSeeds_seqFold, bind_map_left]
  exact finMapM_fold_law ($ᵗ H.Seed : ProbComp H.Seed) S.slots
    (fun (s : Slot S) (sd : H.Seed) (y : G3St H) =>
      y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
        (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) sd)) y (fun y' => K ((), y'))

/-- What G4a adds at a `round2` for seeds drawn before, where the step answered, the session
has revealed and the vectors were found. -/
theorem sideStepV_found (seed : Slot S → H.Seed) (sid : B32) (ownW : Slot S → S.Rk)
    (y : G3St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (ws : Party → Slot S → S.Rk) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hf : y.found sid = some ws) :
    sideStepV H seed sid (some ownW) y =
      sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
        pure ((), keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2) := by
  unfold sideStepV
  rw [hk, hs, hf]

/-- Elsewhere nothing is added. -/
theorem sideStepV_else (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws) :
    sideStepV H seed sid o y = pure ((), y) := by
  unfold sideStepV
  split
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    exact absurd ⟨ownW, k, msg, ctx, n, cmts, fd, own, z, ws, rfl, hk, hs, hf⟩ hne
  · rfl

theorem sideStepV_grow (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (z : Unit × G3St H) (hz : z ∈ support (sideStepV H seed sid o y)) :
    Grow y z.2 := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStepV_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hz
    obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact (sideAsk_grow H _ y a ha).trans (keepSeedsV_grow H _ ws seed a.2)
  · rw [sideStepV_else H seed sid o y hc] at hz
    rw [mem_pure_eq hz]
    exact Grow.refl y

/-- **What G4a adds at a `round2` with the seeds drawn first has the law of what it adds
with each seed drawn when its slot is handled**, for whatever follows. -/
theorem sideStepV_law (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (K : Unit × G3St H → ProbComp Prop) :
    prEvent (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        sideStepV H seed sid o y >>= K) =
      prEvent (sideStep H sid o y >>= K) := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    have e : ∀ seed : Slot S → H.Seed, sideStepV H seed sid (some ownW) y >>= K =
        sideAsk H (H.muIn k.tr msg ctx) y >>= fun a =>
          K ((), keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2) := fun seed => by
      rw [sideStepV_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf, bind_assoc]
      exact bind_congr fun a => pure_bind _ _
    simp only [e]
    rw [OracleComp.prEvent_bind_bind_swap,
      sideStep_found H sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf, bind_assoc]
    exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun a _ =>
      keepSeedsV_law H (H.muRead k.tr msg ctx a.1) ws a.2 K
  · have e : ∀ seed : Slot S → H.Seed, sideStepV H seed sid o y >>= K = K ((), y) :=
      fun seed => by rw [sideStepV_else H seed sid o y hc, pure_bind]
    simp only [e]
    rw [sideStep_else H sid o y hc, pure_bind]
    exact OracleComp.prEvent_bind_const _ _

/-- **The `round2` query of G4a, with its seeds drawn first, has the law of the same query
with each seed drawn when its slot is handled**, for whatever follows. -/
theorem round2A_law (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (K : Option (Slot S → S.Rk) × G3St H → ProbComp Prop) :
    prEvent (round2A H true p sid cmt y >>= K) =
      prEvent ((core2 H p sid cmt y >>= fun w => sideTail H true sid w.1 w.2) >>= K) := by
  change prEvent ((finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
    core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) >>= K) = _
  have e : ∀ seed : Slot S → H.Seed, (core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) >>= K =
      core2 H p sid cmt y >>= fun w => sideStepV H seed sid w.1 w.2 >>= fun r => K (w.1, r.2) :=
    fun seed => by simp only [bind_assoc, pure_bind]
  rw [bind_assoc]
  simp only [e]
  rw [OracleComp.prEvent_bind_bind_swap, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  unfold sideTail
  rw [ite_eq_left rfl, bind_assoc]
  simp only [pure_bind]
  exact sideStepV_law H sid w.1 w.2 (fun r => K (w.1, r.2))

/-! ## The `round3` and `finish` queries -/

variable {H}

/-- A change of the state that looks neither at the table nor at the answers kept. -/
def Quiet (g : G3St H → G3St H) : Prop :=
  (∀ (t : S.ιRO) (u : S.roSpec.Range t) (y : G3St H), g (y.putP t u) = (g y).putP t u) ∧
    ∀ (t : S.ιRO) (y : G3St H), (g y).heldAt t = y.heldAt t

variable (H)

theorem eager_quiet (t : S.ιRO) {α : Type} (a : α) {g : G3St H → G3St H} (hg : Quiet g) :
    EagerAt H t (fun y => (pure (a, g y) : ProbComp (α × G3St H))) :=
  eager_pure_map H t a g (hg.1 t) (hg.2 t)

/-- A public operation on the oracles of G4a followed by a change that looks neither at the
table nor at the answers kept. -/
theorem run_then_grow {α β : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (b : α → β) (f : α → G3St H → G3St H) (hf : ∀ a, Quiet (f a)) (y : G3St H)
    (z : β × G3St H)
    (hz : z ∈ support ((simulateQ (base4a H) oa).run y >>= fun r =>
      (pure (b r.1, f r.1 r.2) : ProbComp (β × G3St H)))) : Grow y z.2 := by
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  exact (base4a_run_grow H oa y r hr).trans (grow_of_eq H fun t => (hf r.1).2 t r.2)

theorem run_then_eager (t : S.ιRO) {α β : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (b : α → β) (f : α → G3St H → G3St H) (hf : ∀ a, Quiet (f a)) :
    EagerAt H t (fun y => (simulateQ (base4a H) oa).run y >>= fun r =>
      (pure (b r.1, f r.1 r.2) : ProbComp (β × G3St H))) :=
  Eager.bind (base4a_run_eager H t oa) (fun a => eager_quiet H t (b a) (hf a))
    (fun a y hy w hw => by rw [mem_pure_eq hw]; exact ((hf a).2 t y).trans hy)

theorem quiet_keep_setSess (y0 : G3St H) (sid : B32) (v : Option (SimSess S)) :
    Quiet (fun y : G3St H => y0.keep (y.setSess sid v)) := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem quiet_keep_mark_setSess (y0 : G3St H) (ok : Bool) (sid : B32) (v : Option (SimSess S)) :
    Quiet (fun y : G3St H => y0.keep ((y.mark ok).setSess sid v)) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem quiet_mark (ok : Bool) : Quiet (fun y : G3St H => y.mark ok) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem quiet_keep (y0 : G3St H) : Quiet (fun y : G3St H => y0.keep y) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- What the `round3` query does after the hashes are opened, in a state `y`, with the flag
of G2 and the vectors found read from the state `y0` at which the query began. -/
def r3Rest (y0 : G3St H) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (r1 : Round1State S) (b : Bool) (y : G3St H) :
    ProbComp (Option (Slot S → Option S.Resp) × G3St H) :=
  if b = true then
    if (true && !agrees (y0.found sid) (Function.update w k.h r1.w)) = true then
      pure (none, y0.keep (((y.mark false).setSess sid (some ⟨msg, ctx, n, .closed⟩))))
    else
      (simulateQ (base4a H) (signSlots S (keyOf k p) msg ctx r1.mask
          (useVec true (y0.found sid) (Function.update w k.h r1.w)))).run
        (y.mark (agrees (y0.found sid) (Function.update w k.h r1.w))) >>= fun z =>
      pure (some z.1, y0.keep (z.2.setSess sid (some ⟨msg, ctx, n,
        .responded (useVec true (y0.found sid) (Function.update w k.h r1.w)) z.1⟩)))
  else
    pure (none, y0.keep (y.setSess sid (some ⟨msg, ctx, n, .closed⟩)))

/-- The `round3` query of G4a where it runs, with the state at which it began as `y0`. -/
def r3Form (y0 : G3St H) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32) (r1 : Round1State S)
    (y : G3St H) : ProbComp (Option (Slot S → Option S.Resp) × G3St H) :=
  (simulateQ (base4a H) (commitmentsOpen S (keyOf k p) cmts
      (Function.update w k.h r1.w))).run y >>= fun r =>
    r3Rest H y0 p sid w k msg ctx n r1 r.1 r.2

theorem round3B_some (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (r1 : Round1State S) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hkept : y.g.kept sid = some r1) :
    round3B (base4a H) true p sid w y = r3Form H y p sid w k msg ctx n cmts r1 y := by
  unfold round3B
  rw [hk, hs, hkept]
  rfl

theorem round3B_else (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (hne : ¬∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1) :
    round3B (base4a H) true p sid w y = pure (none, y.keep y) := by
  unfold round3B
  split
  · rename_i k msg ctx n cmts fd own z r1 hk hs hkept
    exact absurd ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkept⟩ hne
  · rfl

theorem r3Rest_grow (y0 : G3St H) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (r1 : Round1State S) (b : Bool)
    (y : G3St H) (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (r3Rest H y0 p sid w k msg ctx n r1 b y)) : Grow y z.2 := by
  unfold r3Rest at hz
  cases b
  · rw [ite_eq_right Bool.false_ne_true] at hz
    rw [mem_pure_eq hz]
    exact grow_of_eq H fun _ => rfl
  · rw [ite_eq_left rfl] at hz
    by_cases hc : (true && !agrees (y0.found sid) (Function.update w k.h r1.w)) = true
    · rw [ite_eq_left hc] at hz
      rw [mem_pure_eq hz]
      exact grow_of_eq H fun _ => rfl
    · rw [ite_eq_right hc] at hz
      exact (grow_of_eq H fun _ => rfl : Grow y
          (y.mark (agrees (y0.found sid) (Function.update w k.h r1.w)))).trans
        (run_then_grow H _ (fun a => some a)
          (fun a y' => y0.keep (y'.setSess sid (some ⟨msg, ctx, n,
            .responded (useVec true (y0.found sid) (Function.update w k.h r1.w)) a⟩)))
          (fun a => quiet_keep_setSess H y0 sid _) _ z hz)

theorem r3Rest_eager (t : S.ιRO) (y0 : G3St H) (p : S.Piece) (sid : B32)
    (w : Party → Slot S → S.Rk) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (r1 : Round1State S) (b : Bool) :
    EagerAt H t (r3Rest H y0 p sid w k msg ctx n r1 b) := by
  cases b
  · have e : r3Rest H y0 p sid w k msg ctx n r1 false =
        fun y => pure (none, y0.keep (y.setSess sid (some ⟨msg, ctx, n, .closed⟩))) :=
      funext fun y => by
        unfold r3Rest
        rw [ite_eq_right Bool.false_ne_true]
    rw [e]
    exact eager_quiet H t none (quiet_keep_setSess H y0 sid _)
  · by_cases hc : (true && !agrees (y0.found sid) (Function.update w k.h r1.w)) = true
    · have e : r3Rest H y0 p sid w k msg ctx n r1 true =
          fun y => pure (none,
            y0.keep ((y.mark false).setSess sid (some ⟨msg, ctx, n, .closed⟩))) :=
        funext fun y => by
          unfold r3Rest
          rw [ite_eq_left rfl, ite_eq_left hc]
      rw [e]
      exact eager_quiet H t none (quiet_keep_mark_setSess H y0 false sid _)
    · have e : r3Rest H y0 p sid w k msg ctx n r1 true =
          fun y => (simulateQ (base4a H) (signSlots S (keyOf k p) msg ctx r1.mask
              (useVec true (y0.found sid) (Function.update w k.h r1.w)))).run
            (y.mark (agrees (y0.found sid) (Function.update w k.h r1.w))) >>= fun z =>
          pure (some z.1, y0.keep (z.2.setSess sid (some ⟨msg, ctx, n,
            .responded (useVec true (y0.found sid) (Function.update w k.h r1.w)) z.1⟩))) :=
        funext fun y => by
          unfold r3Rest
          rw [ite_eq_left rfl, ite_eq_right hc]
      rw [e]
      exact Eager.comp_pre (run_then_eager H t _ (fun a => some a)
          (fun a y' => y0.keep (y'.setSess sid (some ⟨msg, ctx, n,
            .responded (useVec true (y0.found sid) (Function.update w k.h r1.w)) a⟩)))
          (fun a => quiet_keep_setSess H y0 sid _))
        (fun y => y.mark (agrees (y0.found sid) (Function.update w k.h r1.w)))
        (fun u s => (quiet_mark H _).1 t u s) (fun s => (quiet_mark H _).2 t s)

theorem r3Form_grow (y0 : G3St H) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (r1 : Round1State S) (y : G3St H) (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (r3Form H y0 p sid w k msg ctx n cmts r1 y)) : Grow y z.2 := by
  unfold r3Form at hz
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  exact (base4a_run_grow H _ y r hr).trans (r3Rest_grow H y0 p sid w k msg ctx n r1 r.1 r.2 z hz)

theorem r3Form_eager (t : S.ιRO) (y0 : G3St H) (p : S.Piece) (sid : B32)
    (w : Party → Slot S → S.Rk) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ)
    (cmts : Party → B32) (r1 : Round1State S) :
    EagerAt H t (r3Form H y0 p sid w k msg ctx n cmts r1) :=
  Eager.bind (base4a_run_eager H t _) (fun b => r3Rest_eager H t y0 p sid w k msg ctx n r1 b)
    (fun b y hy z hz => r3Rest_grow H y0 p sid w k msg ctx n r1 b y z hz t hy)

theorem round3B_grow (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) : Grow y z.2 := by
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hc
    rw [round3B_some H p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkept] at hz
    exact r3Form_grow H y p sid w k msg ctx n cmts r1 y z hz
  · rw [round3B_else H p sid w y hc] at hz
    rw [mem_pure_eq hz]
    exact grow_of_eq H fun _ => rfl

/-- **The `round3` query of G4a lets a kept answer be drawn when it is asked.** -/
theorem round3B_eager (t : S.ιRO) (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) :
    EagerAt H t (round3B (base4a H) true p sid w) := by
  intro s hs K
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, s.g.st.key = some k ∧
      s.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ s.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hss, hkept⟩ := hc
    have e : ∀ u : S.roSpec.Range t, round3B (base4a H) true p sid w (s.putP t u) =
        r3Form H s p sid w k msg ctx n cmts r1 (s.putP t u) := fun u =>
      round3B_some H p sid w (s.putP t u) k msg ctx n cmts fd own z0 r1 hk hss hkept
    simp only [e]
    rw [round3B_some H p sid w s k msg ctx n cmts fd own z0 r1 hk hss hkept]
    exact r3Form_eager H t s p sid w k msg ctx n cmts r1 s hs K
  · have e : ∀ u : S.roSpec.Range t, round3B (base4a H) true p sid w (s.putP t u) =
        pure (none, s.keep (s.putP t u)) := fun u => round3B_else H p sid w (s.putP t u) hc
    simp only [e]
    rw [round3B_else H p sid w s hc]
    exact eager_quiet H t none (quiet_keep H s) s hs K

/-- The `finish` query of G4a where it runs, with the state at which it began as `y0`. -/
def finForm (y0 : G3St H) (sid : B32) (z : Party → Slot S → Option S.Resp) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk)
    (zOwn : Slot S → Option S.Resp) (y : G3St H) : ProbComp (Option S.Sig × G3St H) :=
  (simulateQ (base4a H) (combineGated S k.pk msg ctx w (Function.update z k.h zOwn))).run y >>=
    fun r => pure (r.1, y0.keep (r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))

theorem finishB_some (sid : B32) (z : Party → Slot S → Option S.Resp) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (w : Party → Slot S → S.Rk)
    (zOwn : Slot S → Option S.Resp) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    finishB (base4a H) sid z y = finForm H y sid z k msg ctx n w zOwn y := by
  unfold finishB
  rw [hk, hs]
  rfl

theorem finishB_else (sid : B32) (z : Party → Slot S → Option S.Resp) (y : G3St H)
    (hne : ¬∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩) :
    finishB (base4a H) sid z y = pure (none, y.keep y) := by
  unfold finishB
  split
  · rename_i k msg ctx n w zOwn hk hs
    exact absurd ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ hne
  · rfl

theorem finishB_grow (sid : B32) (z : Party → Slot S → Option S.Resp) (y : G3St H)
    (r : Option S.Sig × G3St H) (hr : r ∈ support (finishB (base4a H) sid z y)) :
    Grow y r.2 := by
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid z y k msg ctx n w zOwn hk hs] at hr
    exact run_then_grow H _ (fun a => a)
      (fun _ y' => y.keep (y'.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
      (fun _ => quiet_keep_setSess H y sid _) y r hr
  · rw [finishB_else H sid z y hc] at hr
    rw [mem_pure_eq hr]
    exact grow_of_eq H fun _ => rfl

/-- **The `finish` query of G4a lets a kept answer be drawn when it is asked.** -/
theorem finishB_eager (t : S.ιRO) (sid : B32) (z : Party → Slot S → Option S.Resp) :
    EagerAt H t (finishB (base4a H) sid z) := by
  intro s hs K
  by_cases hc : ∃ k msg ctx n w zOwn, s.g.st.key = some k ∧
      s.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hss⟩ := hc
    have e : ∀ u : S.roSpec.Range t, finishB (base4a H) sid z (s.putP t u) =
        finForm H s sid z k msg ctx n w zOwn (s.putP t u) := fun u =>
      finishB_some H sid z (s.putP t u) k msg ctx n w zOwn hk hss
    simp only [e]
    rw [finishB_some H sid z s k msg ctx n w zOwn hk hss]
    exact run_then_eager H t _ (fun a => a)
      (fun _ y' => s.keep (y'.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
      (fun _ => quiet_keep_setSess H s sid _) s hs K
  · have e : ∀ u : S.roSpec.Range t, finishB (base4a H) sid z (s.putP t u) =
        pure (none, s.keep (s.putP t u)) := fun u => finishB_else H sid z (s.putP t u) hc
    simp only [e]
    rw [finishB_else H sid z s hc]
    exact eager_quiet H t none (quiet_keep H s) s hs K

/-! ## The signer of G4a -/

/-- **A signing query of G4a gives a state that holds every input the first holds.** -/
theorem sign4a_grow (side : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4a H side p q y)) :
    Grow y z.2 := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨h1, h2⟩ := sign3_start_frame H true p sid msg ctx y z hz
    exact grow_of_eq H fun t => G3St.heldAt_congr (by rw [h1]) (by rw [h2])
  | next sid =>
    obtain ⟨h1, h2⟩ := sign3_next_frame H true p sid y z hz
    exact grow_of_eq H fun t => G3St.heldAt_congr (by rw [h1]) (by rw [h2])
  | round2 sid cmt =>
    cases side
    · change z ∈ support (core2 H p sid cmt y >>= fun w => sideTail H false sid w.1 w.2) at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact (core2_grow H p sid cmt y r hr).trans (sideTail_grow H false sid r.1 r.2 z hz)
    · change z ∈ support (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>=
        fun seed => core2 H p sid cmt y >>= fun w =>
          sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) at hz
      obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact (core2_grow H p sid cmt y w hw).trans (sideStepV_grow H seed sid w.1 w.2 r hr)
  | round3 sid w => exact round3B_grow H p sid w y z hz
  | finish sid zz => exact finishB_grow H sid zz y z hz

/-- **A signing query of G4a lets a kept answer be drawn when it is asked.** -/
theorem sign4a_eager (t : S.ιRO) (side : Bool) (p : S.Piece) (q : SignQuery S) :
    EagerAt H t (sign4a H side p q) := by
  cases q with
  | start sid msg ctx =>
    refine Eager.of_comm (fun u s _ => sign3_putP_start H p sid msg ctx s t u)
      (fun s hs w hw => ?_)
    obtain ⟨h1, h2⟩ := sign3_start_frame H true p sid msg ctx s w hw
    exact (G3St.heldAt_congr (by rw [h1]) (by rw [h2])).trans hs
  | next sid =>
    refine Eager.of_comm (fun u s _ => sign3_putP_next H p sid s t u) (fun s hs w hw => ?_)
    obtain ⟨h1, h2⟩ := sign3_next_frame H true p sid s w hw
    exact (G3St.heldAt_congr (by rw [h1]) (by rw [h2])).trans hs
  | round2 sid cmt =>
    cases side
    · exact Eager.bind (core2_eager H t p sid cmt) (fun o => sideTail_eager H t false sid o)
        (fun o y hy w hw => sideTail_grow H false sid o y w hw t hy)
    · exact Eager.of_law
        (Eager.bind (core2_eager H t p sid cmt) (fun o => sideTail_eager H t true sid o)
          (fun o y hy w hw => sideTail_grow H true sid o y w hw t hy))
        (fun s K => round2A_law H p sid cmt s K)
  | round3 sid w => exact round3B_eager H t p sid w
  | finish sid z => exact finishB_eager H t sid z

/-- **A step of the adversary against the signer of G4a gives a state that holds every input
the first holds.** -/
theorem sim4a_grow (side : Bool) (p : S.Piece) (q : (unifSpec + S.roSpec + signSpec S).Domain)
    (s : SimTrack S × G3St H) (w : (unifSpec + S.roSpec + signSpec S).Range q ×
      (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4a H side p) q).run s)) : Grow s.2 w.2.2 := by
  rcases q with q | q
  · rw [sim4a_run_inl] at hw
    rw [support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact base4a_grow H q s.2 a ha
  · rw [sim4a_run_inr] at hw
    rw [support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign4a_grow H side p q s.2 a ha

/-- **A step of the adversary against the signer of G4a lets a kept answer be drawn when it
is asked.** -/
theorem sim4a_eager (t : S.ιRO) (side : Bool) (p : S.Piece)
    (q : (unifSpec + S.roSpec + signSpec S).Domain) :
    Eager ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))
      (fun s : SimTrack S × G3St H => s.2.heldAt t) (fun u s => (s.1, s.2.putP t u))
      (fun s => (simRunImpl (sim4a H side p) q).run s) := by
  rcases q with q | q
  · have e : (fun s : SimTrack S × G3St H => (simRunImpl (sim4a H side p) (Sum.inl q)).run s) =
        fun s => (fun a : (unifSpec + S.roSpec).Range q × G3St H => (a.1, (id s.1, a.2))) <$>
          (base4a H q).run s.2 := funext fun s => sim4a_run_inl H side p q s
    rw [e]
    exact Eager.pair id (base4a_eager H t q)
  · have e : (fun s : SimTrack S × G3St H => (simRunImpl (sim4a H side p) (Sum.inr q)).run s) =
        fun s => (fun a : (signSpec S).Range q × G3St H =>
          (a.1, ((fun tr : SimTrack S => tr.after q) s.1, a.2))) <$>
          sign4a H side p q s.2 := funext fun s => sim4a_run_inr H side p q s
    rw [e]
    exact Eager.pair (fun tr : SimTrack S => tr.after q) (sign4a_eager H t side p q)

/-- **A run of the adversary against the signer of G4a lets a kept answer be drawn when it
is asked.** -/
theorem sim4a_run_eager (t : S.ιRO) (side : Bool) (p : S.Piece) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec + signSpec S) α) :
    Eager ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t))
      (fun s : SimTrack S × G3St H => s.2.heldAt t) (fun u s => (s.1, s.2.putP t u))
      (fun s => (simulateQ (simRunImpl (sim4a H side p)) oa).run s) :=
  Eager.simulateQ_run (simRunImpl (sim4a H side p)) (fun q => sim4a_eager H t side p q)
    (fun q s hs w hw => sim4a_grow H side p q s w hw t hs) oa

end Group101Proof
