import Group101Proof.Sim.G5Sign

/-!
# The `round2` query of G4 and of `g5Run`

`Sim/PlanG5.md`, sections 1 (b), (c) and 3. A `round2` of the game G4 draws a seed for every
slot, then the masks and the rest, writes the answer of the commitments, and, where the
vectors of the two other parties were found, asks the message hash and writes the seeds. A
`round2` of `g5Run` draws a seed and a mask slot by slot where the vectors are found, and the
masks alone where they are not. From related states the two give the same answer and related
states unless the state of G4 is then bad.

* `foldl_writeSeed_bad`, `foldl_writeSeed_proj`, `foldl_writeSeed_vals`: the seeds written,
  on a state of G4 and on the state of the simulator for it; where no seed was written at an
  input the table held, the table holds every seed written;
* `rev5St`, `sign4_round2_some`, `sign4_round2_none`: the `round2` of G4 written out;
* `seedStep_bad5`, `writeSeeds_bad5`: the bad state stays;
* `round2_rel5`: the query in the two games.

No hypothesis is used. The two orders of the draws are one law by `finMapM_pair_law`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S} (F : RejShape S)

/-! ## The seeds written -/

section Fold

variable {β : Type} (T : β → S.ιRO) (U : (b : β) → S.roSpec.Range (T b))

/-- A raised flag `seedBad` stays raised through the writes. -/
theorem foldl_writeSeed_bad (l : List β) (y : G3St H) (h : y.seedBad = true) :
    (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y).seedBad = true := by
  induction l generalizing y with
  | nil => exact h
  | cons b l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    change (y.seedBad || (y.g.st.tab (T b)).isSome) = true
    rw [h]
    rfl

/-- **The writes on the state of the simulator are the writes on the state of G4**: the
state of the simulator after them is the one of the state of G4 after them, with a flag that
is raised only if it was raised or the flag `seedBad` is. -/
theorem foldl_writeSeed_proj (ss : B32 → Option (SimSess S)) (l : List β) (f : Bool)
    (y : G3St H) :
    ∃ f', l.foldl (fun acc b => writeAt H (T b) (U b) acc) (projF f ss y) =
        projF f' ss (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y) ∧
      (f' = true → f = true ∨
        (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y).seedBad = true) := by
  induction l generalizing f y with
  | nil => exact ⟨f, rfl, fun h => Or.inl h⟩
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨f', e, hf'⟩ := ih (f || (y.g.st.tab (T b)).isSome) (y.writeSeed (T b) (U b))
    refine ⟨f', e, fun h => ?_⟩
    rcases hf' h with h1 | h1
    · rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
      · exact Or.inl h2
      · refine Or.inr (foldl_writeSeed_bad T U l _ ?_)
        change (y.seedBad || (y.g.st.tab (T b)).isSome) = true
        rw [h2]
        exact Bool.or_true _
    · exact Or.inr h1

/-- **The seeds written, where no seed was written at an input the table held**: the flag was
down, the table has lost no answer, and it holds every answer written. -/
theorem foldl_writeSeed_vals (l : List β) (y : G3St H)
    (hsb : (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y).seedBad = false) :
    y.seedBad = false ∧
      (∀ t u, y.g.st.tab t = some u →
        (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y).g.st.tab t = some u) ∧
      ∀ b ∈ l, (l.foldl (fun acc b => acc.writeSeed (T b) (U b)) y).g.st.tab (T b) =
        some (U b) := by
  induction l generalizing y with
  | nil => exact ⟨hsb, fun _ _ ht => ht, fun b hb => absurd hb List.not_mem_nil⟩
  | cons b0 l ih =>
    rw [List.foldl_cons] at hsb ⊢
    obtain ⟨h1, h2, h3⟩ := ih _ hsb
    obtain ⟨-, -, -, -, -, -, -, -, -, -, f11, f12, -⟩ := y.writeSeed_frame (T b0) (U b0)
    change (y.seedBad || (y.g.st.tab (T b0)).isSome) = false at h1
    obtain ⟨g1, g2⟩ := Bool.or_eq_false_iff.mp h1
    have hnone : y.g.st.tab (T b0) = none :=
      Option.not_isSome_iff_eq_none.mp (by rw [g2]; exact Bool.false_ne_true)
    refine ⟨g1, fun t u ht => h2 t u ?_, fun b hb => ?_⟩
    · have hne : t ≠ T b0 := fun e => by
        subst e
        rw [hnone] at ht
        cases ht
      rw [f12 t hne]
      exact ht
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact h2 _ _ f11
      · exact h3 b hb'

end Fold

/-- The seeds written keep the bad state. -/
theorem writeSeeds_bad5 (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) (h : Bad5 y) : Bad5 (writeSeeds H mu ws seed y) := by
  obtain ⟨-, -, c3, -, -, -, -, c8, c9, c10, -, -⟩ := writeSeeds_frame H mu ws seed y
  exact Bad5.mono ⟨⟨fun hb => c3.trans hb, fun hh => c8.trans hh, fun hl => c9.trans hl⟩, c10⟩
    (writeSeeds_muSame H mu ws seed y).muLe h

/-- What G4 adds at a `round2` keeps the bad state. -/
theorem seedStep_bad5 (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y y' : G3St H) (hy : y' ∈ support (seedStep H seed sid o y)) (h : Bad5 y) : Bad5 y' := by
  obtain ⟨-, -, f3, -, -, -, f7, f8, f9, -, -⟩ := seedStep_frame H seed sid o y y' hy
  exact Bad5.mono ⟨⟨fun hb => f3.trans hb, f8, fun hl => f7.trans hl⟩, f9⟩
    (seedStep_muLe H seed sid o y y' hy) h

/-! ## The `round2` of G4, written out -/

/-- **The state of G4 after the step of G3 of a `round2` that is answered**, for the masks
and the rest drawn: the answer of the commitments is written, the two hashes given are noted,
and the vectors looked up are kept for the session. -/
def rev5St (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg) (ctx : S.Ctx)
    (n : ℕ) (c : B32) (h : (Slot S → S.Mask) × H.Rest) : G3St H :=
  { y with
    g := y.g.kb (revealedSt H y.g k sid cmt msg ctx n c h)
    seen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) :: y.seen
    found := Function.update y.found sid
      (lookup H y.g.st k (Function.update cmt k.h c) (fun s => S.commit k.rho (h.1 s))) }

/-- A `round2` of G4 on a session that waits for it. -/
theorem sign4_round2_some (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    sign4 H p (.round2 sid cmt) y =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun seed =>
        hidDraw H >>= fun h =>
          seedStep H seed sid (some fun s => S.commit k.rho (h.1 s))
            (rev5St y k sid cmt msg ctx n c h) >>= fun y' =>
          pure ((some fun s => S.commit k.rho (h.1 s) : Option (Slot S → S.Rk)), y') := by
  rw [sign4_round2]
  refine bind_congr fun seed => ?_
  change ((fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
    signG H p (.round2 sid cmt) y.g) >>= _ = _
  rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs, map_bind]
  erw [bind_assoc]
  refine bind_congr fun h => ?_
  change seedStep H seed sid (some fun s => S.commit k.rho (h.1 s))
    (y.reveal sid cmt (some fun s => S.commit k.rho (h.1 s))
      (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c h))) >>= _ = _
  rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
  rfl

/-- A `round2` of G4 on a session that does not wait for it: the seeds are drawn, and the
query is refused. -/
theorem sign4_round2_none (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (hne : ¬∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    sign4 H p (.round2 sid cmt) y =
      finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun _ =>
        pure ((none : Option (Slot S → S.Rk)), y.see none (y.g.kb y.g)) := by
  rw [sign4_round2]
  refine bind_congr fun seed => ?_
  change ((fun r : Option (Slot S → S.Rk) × G2St H => (r.1, y.reveal sid cmt r.1 r.2)) <$>
    signG H p (.round2 sid cmt) y.g) >>= _ = _
  rw [signG_round2_none H p sid cmt y.g hne]
  rfl

/-- The vectors looked up, where those of the two other parties are found. -/
theorem lookup_found (st : SimState H) (k : SimKey S) (cmts : Party → B32) (ownW : Slot S → S.Rk)
    (w1 w2 : Slot S → S.Rk) (h1 : findVec H st k.tr (k.h + 1) (cmts (k.h + 1)) = some w1)
    (h2 : findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) = some w2) :
    lookup H st k cmts ownW =
      some (Function.update (Function.update (fun _ => ownW) (k.h + 1) w1) (k.h + 2) w2) := by
  unfold lookup
  rw [h1, h2]

/-- The vectors looked up, where those of the two other parties are not both found. -/
theorem lookup_lost (st : SimState H) (k : SimKey S) (cmts : Party → B32) (ownW : Slot S → S.Rk)
    (hnf : ¬∃ w1 w2, findVec H st k.tr (k.h + 1) (cmts (k.h + 1)) = some w1 ∧
      findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) = some w2) :
    lookup H st k cmts ownW = none := by
  unfold lookup
  rcases h1 : findVec H st k.tr (k.h + 1) (cmts (k.h + 1)) with _ | w1 <;>
    rcases h2 : findVec H st k.tr (k.h + 2) (cmts (k.h + 2)) with _ | w2
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨w1, w2, h1, h2⟩ hnf

/-- The state after the answer of the commitments is written at an input the table held is
bad. -/
theorem rev5St_bad (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (h : (Slot S → S.Mask) × H.Rest)
    (hheld : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome = true) :
    Bad5 (rev5St y k sid cmt msg ctx n c h) := by
  refine Or.inl ?_
  change (y.g.bad || (y.g.bad ||
    (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome) || y.hit || y.late ||
      y.seedBad) = true
  rw [hheld]
  simp only [Bool.or_true, Bool.true_or]

/-- **The state of the simulator after the answer of the commitments is written at an input
the table did not hold** is the one of the state of G4 after it. -/
theorem rev5St_proj (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (h : (Slot S → S.Mask) × H.Rest)
    (hfree : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome = false) :
    writeAt H (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))
        (H.cmtAns k.tr k.h (fun s => S.commit k.rho (h.1 s)) c h.2)
        ({ proj5 y with
          cmtSeen := Function.update cmt k.h c (k.h + 1) :: Function.update cmt k.h c (k.h + 2) ::
            (proj5 y).cmtSeen } : SimState H) =
      projF false (sess5 y) (rev5St y k sid cmt msg ctx n c h) := by
  refine simState_ext rfl rfl rfl rfl rfl rfl ?_
  change (false || (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome) = false
  rw [hfree]
  rfl

/-- The table loses no answer when the answer of the commitments is written at an input it
did not hold. -/
theorem rev5St_tab (y : G3St H) (k : SimKey S) (sid : B32) (cmt : Party → B32) (msg : S.Msg)
    (ctx : S.Ctx) (n : ℕ) (c : B32) (h : (Slot S → S.Mask) × H.Rest)
    (hfree : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s))).isSome = false)
    (t : S.ιRO) (u : S.roSpec.Range t) (ht : y.g.st.tab t = some u) :
    (rev5St y k sid cmt msg ctx n c h).g.st.tab t = some u := by
  change (y.g.st.tab.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s)) _) t = some u
  have hne : t ≠ H.cmtIn k.tr k.h fun s => S.commit k.rho (h.1 s) := fun e => by
    subst e
    rw [ht] at hfree
    cases hfree
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact ht

/-! ## The query in the two games -/

/-- **A `round2` in G4 and in `g5Run`**, from related states (`Sim/PlanG5.md`, 1 (b), (c)).
The seeds and the masks are drawn in two orders with one law; the answer of the commitments,
the answer of the message hash and the seeds are written alike; and `g5Run` keeps the seeds
and the masks that the table and the state of G4 hold. -/
theorem round2_rel5 (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (kp : Kept H)
    (hK : KeptOK y kp) (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p (.round2 sid cmt) y)
      ((sign5 H F p (.round2 sid cmt)).run (proj5 y, kp)) := by
  obtain ⟨k, hk⟩ := hkey
  by_cases hc : ∃ msg ctx n c, y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  swap
  · have hcG : ¬∃ k msg ctx n c, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ :=
      fun ⟨_, msg, ctx, n, c, _, hs⟩ => hc ⟨msg, ctx, n, c, hs⟩
    have hc5 : ¬∃ k msg ctx n own, (proj5 y).key = some k ∧
        (proj5 y).sess sid = some ⟨msg, ctx, n, .committed own⟩ :=
      fun ⟨_, msg, ctx, n, own, _, hs⟩ =>
        hc ⟨msg, ctx, n, own, conv5_committed _ _ msg ctx n own hs⟩
    rw [sign4_round2_none p sid cmt y hcG,
      sign5_round2_else H F p sid cmt (proj5 y, kp)
        (fun ⟨k', msg, ctx, n, own, _, _, hk', hs, _, _⟩ => hc5 ⟨k', msg, ctx, n, own, hk', hs⟩),
      simSignD_round2_none H F _ sid cmt (proj5 y) hc5]
    refine RelLe.map_right (R := fun (y' : G3St H) (st' : SimState H) => Rel5 y' (st', kp)) ?_
      (fun st => (st, kp)) fun _ _ h => h
    exact RelLe.draw_left _ fun _ _ => RelLe.pure _ _ _ fun _ => ⟨rfl, hK, ⟨k, hk⟩⟩
  obtain ⟨msg, ctx, n, c, hs⟩ := hc
  have hs5 : (proj5 y).sess sid = some ⟨msg, ctx, n, .committed c⟩ := by
    change conv5 _ (y.g.st.sess sid) = _
    rw [hs]
    rfl
  have hk5 : (proj5 y).key = some k := hk
  rw [sign4_round2_some p sid cmt y k msg ctx n c hk hs]
  by_cases hfv : ∃ w1 w2,
      findVec H y.g.st k.tr (k.h + 1) (Function.update cmt k.h c (k.h + 1)) = some w1 ∧
      findVec H y.g.st k.tr (k.h + 2) (Function.update cmt k.h c (k.h + 2)) = some w2
  · obtain ⟨w1, w2, h1, h2⟩ := hfv
    have h15 : findVec H (proj5 y) k.tr (k.h + 1) (Function.update cmt k.h c (k.h + 1)) =
        some w1 := h1
    have h25 : findVec H (proj5 y) k.tr (k.h + 2) (Function.update cmt k.h c (k.h + 2)) =
        some w2 := h2
    have hin : ∀ d : Slot S → H.Seed × S.Mask,
        (simSignD H F (fun s => pure ((d s).1, none, S.commit k.rho (d s).2))
          (.round2 sid cmt)).run (proj5 y) =
        round2Found H k msg ctx n c cmt sid w1 w2 (proj5 y) (fun s => (d s).1)
          (fun s => S.commit k.rho (d s).2) (fun _ => none) := fun d => by
      rw [simSignD_round2_found H F _ sid cmt (proj5 y) k msg ctx n c w1 w2 hk5 hs5 h15 h25,
        finMapM_pure, pure_bind]
      rfl
    rw [sign5_round2_found H F p sid cmt (proj5 y, kp) k msg ctx n c w1 w2 hk5 hs5 h15 h25]
    refine RelLe.right_law
      (my' := finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>= fun sd =>
        finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
          round2Found H k msg ctx n c cmt sid w1 w2 (proj5 y) sd
            (fun s => S.commit k.rho (m s)) (fun _ => none) >>= fun r =>
          pure (r.1, (r.2, Function.update kp sid (some fun i => (sd i, m i))))) ?_ (fun G => ?_)
    · refine RelLe.bind_same _ fun seed _ => ?_
      unfold hidDraw
      rw [bind_assoc]
      refine RelLe.bind_same _ fun m _ => ?_
      rw [bind_assoc]
      unfold round2Found
      dsimp only
      rw [bind_assoc]
      refine RelLe.bind_same _ fun rest _ => ?_
      rw [pure_bind]
      by_cases hheld : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome = true
      · refine RelLe.of_bad _ fun z hz => ?_
        obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact seedStep_bad5 seed sid _ _ y' hy'
          (rev5St_bad y k sid cmt msg ctx n c (m, rest) hheld)
      · have hfree : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome =
            false := Bool.eq_false_iff.mpr hheld
        have hlook := lookup_found y.g.st k (Function.update cmt k.h c)
          (fun s => S.commit k.rho (m s)) w1 w2 h1 h2
        have hfdR : (rev5St y k sid cmt msg ctx n c (m, rest)).found sid =
            some (Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
              (k.h + 1) w1) (k.h + 2) w2) := by
          change Function.update y.found sid _ sid = _
          rw [Function.update_self]
          exact hlook
        have hsR : (rev5St y k sid cmt msg ctx n c (m, rest)).g.st.sess =
            Function.update y.g.st.sess sid (some ⟨msg, ctx, n,
              .revealed (Function.update cmt k.h c) none (fun s => S.commit k.rho (m s))
                (fun _ => none)⟩) := rfl
        rw [seedStep_found H seed sid _ (rev5St y k sid cmt msg ctx n c (m, rest)) k msg ctx n
          (Function.update cmt k.h c) none (fun s => S.commit k.rho (m s)) (fun _ => none) _ hk
          (by rw [hsR, Function.update_self]) hfdR, bind_assoc, bind_assoc]
        have hh := hash_rel5 (sess5 y) (H.muIn k.tr msg ctx)
          (rev5St y k sid cmt msg ctx n c (m, rest))
        rw [← rev5St_proj y k sid cmt msg ctx n c (m, rest) hfree] at hh
        refine RelLe.bind hh (fun a s t hm _ hR => ?_) (fun z hz w' hw' => ?_)
        · rw [pure_bind, pure_bind, hR]
          dsimp only
          have b := hash3_base3 H _ _ (a, s) hm
          have hta := hash3_ans H _ _ (a, s) hm
          refine RelLe.pure _ _ _ fun hb => ?_
          obtain ⟨-, -, -, hsb, -⟩ := Bad5.down hb
          obtain ⟨c1, -, -, c4, c5, -, c7, -, -, -, -, -⟩ := writeSeeds_frame H
            (H.muRead k.tr msg ctx a) (Function.update (Function.update
              (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2) seed s
          obtain ⟨f', ef, hf'⟩ := foldl_writeSeed_proj
            (fun s' : Slot S => H.chalIn (H.muRead k.tr msg ctx a) (H.high
              ((Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 0 s' +
              (Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 1 s' +
              (Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 2 s')))
            (fun s' => H.seedAns _ _ (seed s')) (sess5 y) (List.finRange S.slots) false s
          obtain ⟨-, v2, v3⟩ := foldl_writeSeed_vals
            (fun s' : Slot S => H.chalIn (H.muRead k.tr msg ctx a) (H.high
              ((Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 0 s' +
              (Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 1 s' +
              (Function.update (Function.update (fun _ => fun s => S.commit k.rho (m s))
                (k.h + 1) w1) (k.h + 2) w2) 2 s')))
            (fun s' => H.seedAns _ _ (seed s')) (List.finRange S.slots) s hsb
          have hf0 : f' = false := by
            rcases e : f' with _ | _
            · rfl
            · rcases hf' e with h0 | h0
              · cases h0
              · have h0' : (writeSeeds H (H.muRead k.tr msg ctx a) (Function.update
                    (Function.update (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1)
                    (k.h + 2) w2) seed s).seedBad = true := h0
                rw [hsb] at h0'
                cases h0'
          have e5 : (writeSeeds H (H.muRead k.tr msg ctx a) (Function.update (Function.update
              (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2) seed s).g.st.sess =
              Function.update y.g.st.sess sid (some ⟨msg, ctx, n,
                .revealed (Function.update cmt k.h c) none (fun s => S.commit k.rho (m s))
                  (fun _ => none)⟩) := c5.trans b.sess
          have ekept : (writeSeeds H (H.muRead k.tr msg ctx a) (Function.update (Function.update
              (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2) seed s).g.kept =
              Function.update y.g.kept sid
                (some ⟨m, fun s => S.commit k.rho (m s), c⟩) := c1.trans b.kept
          have efound : (writeSeeds H (H.muRead k.tr msg ctx a) (Function.update (Function.update
              (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2) seed s).found =
              Function.update y.found sid (some (Function.update (Function.update
                (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2)) := by
            refine (c7.trans b.found).trans ?_
            change Function.update y.found sid _ = _
            rw [hlook]
          have ekey : (writeSeeds H (H.muRead k.tr msg ctx a) (Function.update (Function.update
              (fun _ => fun s => S.commit k.rho (m s)) (k.h + 1) w1) (k.h + 2) w2) seed s).g.st.key =
              y.g.st.key := c4.trans b.key
          rw [ef]
          refine ⟨?_, ?_, ⟨k, ekey.trans hk⟩⟩
          · refine simState_ext rfl rfl rfl rfl rfl ?_ hf0
            refine Eq.trans ?_ (sess5_update (y := y) sid _ e5 (fun s' hne => by
              rw [efound, Function.update_of_ne hne])).symm
            rw [efound, Function.update_self]
            rfl
          · intro s'
            rcases eq_or_ne s' sid with rfl | hne
            · intro msg' ctx' n' cmts' fd' own' z' hss
              have hss' := (congrFun e5 s').symm.trans hss
              rw [Function.update_self] at hss'
              cases hss'
              have ek1 := (congrFun ekept s').trans (Function.update_self _ _ _)
              refine ⟨⟨_, ek1, rfl⟩, fun k' ws' hk' hfd' => ?_⟩
              have ek : k' = k := Option.some.inj ((hk'.symm.trans ekey).trans hk)
              subst ek
              have efd := (congrFun efound s').symm.trans hfd'
              rw [Function.update_self] at efd
              cases efd
              exact ⟨fun i => (seed i, m i), _, a, Function.update_self _ _ _, ek1, fun _ => rfl,
                v2 _ _ hta, fun s0 => v3 s0 (List.mem_finRange s0)⟩
            · refine (hK s').frame ?_ ekey ?_ ?_ (Function.update_of_ne hne _ _)
                (fun t u ht => v2 t u (b.tab t u
                  (rev5St_tab y k sid cmt msg ctx n c (m, rest) hfree t u ht)))
              · rw [e5, Function.update_of_ne hne]
              · rw [efound, Function.update_of_ne hne]
              · rw [ekept, Function.update_of_ne hne]
        · rw [pure_bind] at hw'
          rw [mem_pure_eq hw']
          exact writeSeeds_bad5 _ _ _ _ hz
    · have e := finMapM_pair_law ($ᵗ H.Seed : ProbComp H.Seed) S.sampleMask S.slots
        (fun d => round2Found H k msg ctx n c cmt sid w1 w2 (proj5 y) (fun s => (d s).1)
          (fun s => S.commit k.rho (d s).2) (fun _ => none) >>= fun r =>
          G (r.1, (r.2, Function.update kp sid (some d))))
      refine (congrArg prEvent ?_).trans (e.symm.trans (congrArg prEvent ?_))
      · simp only [bind_assoc, pure_bind]
      · unfold maskDraw
        simp only [bind_assoc, hin]
        refine bind_congr (m := ProbComp) fun d => ?_
        exact ((bind_assoc (m := ProbComp) _ _ _).trans
          (bind_congr (m := ProbComp) fun r => pure_bind _ _)).symm
  · have hlook : ∀ ownW : Slot S → S.Rk,
        lookup H y.g.st k (Function.update cmt k.h c) ownW = none :=
      fun ownW => lookup_lost y.g.st k (Function.update cmt k.h c) ownW hfv
    have hnf5 : ¬∃ w1 w2,
        findVec H (proj5 y) k.tr (k.h + 1) (Function.update cmt k.h c (k.h + 1)) = some w1 ∧
        findVec H (proj5 y) k.tr (k.h + 2) (Function.update cmt k.h c (k.h + 2)) = some w2 := hfv
    rw [sign5_round2_else H F p sid cmt (proj5 y, kp)
        (fun ⟨k', msg', ctx', n', own', w1, w2, hk', hs', g1, g2⟩ => by
          have e1 := Option.some.inj (hk5.symm.trans hk')
          subst e1
          have e2 := hs5.symm.trans hs'
          cases e2
          exact hnf5 ⟨w1, w2, g1, g2⟩),
      simSignD_round2_lost H F _ sid cmt (proj5 y) k msg ctx n c hk5 hs5 hnf5]
    refine RelLe.map_right (R := fun (y' : G3St H) (st' : SimState H) => Rel5 y' (st', kp)) ?_
      (fun st => (st, kp)) fun _ _ h => h
    refine RelLe.draw_left _ fun seed _ => ?_
    unfold hidDraw round2Lost
    dsimp only
    rw [bind_assoc]
    refine RelLe.bind_same _ fun m _ => ?_
    rw [bind_assoc]
    refine RelLe.bind_same _ fun rest _ => ?_
    rw [pure_bind,
      seedStep_lost H seed sid _ (rev5St y k sid cmt msg ctx n c (m, rest)) (by
        change Function.update y.found sid _ sid = none
        rw [Function.update_self]
        exact hlook _), pure_bind]
    refine RelLe.pure _ _ _ fun hb => ?_
    obtain ⟨hbad, -, -, -, -⟩ := Bad5.down hb
    have hfree : (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome = false := by
      change (y.g.bad || (y.g.bad ||
        (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s))).isSome)) = false at hbad
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hbad).2).2
    have ep := rev5St_proj y k sid cmt msg ctx n c (m, rest) hfree
    have efound : (rev5St y k sid cmt msg ctx n c (m, rest)).found =
        Function.update y.found sid none := by
      change Function.update y.found sid _ = _
      rw [hlook]
    have e5 : (rev5St y k sid cmt msg ctx n c (m, rest)).g.st.sess =
        Function.update y.g.st.sess sid (some ⟨msg, ctx, n,
          .revealed (Function.update cmt k.h c) none (fun s => S.commit k.rho (m s))
            (fun _ => none)⟩) := rfl
    have ekept : (rev5St y k sid cmt msg ctx n c (m, rest)).g.kept =
        Function.update y.g.kept sid (some ⟨m, fun s => S.commit k.rho (m s), c⟩) := rfl
    rw [ep]
    refine ⟨?_, ?_, ⟨k, hk⟩⟩
    · refine simState_ext rfl rfl rfl rfl rfl ?_ rfl
      refine Eq.trans ?_ (sess5_update (y := y) sid _ e5 (fun s' hne => by
        rw [efound, Function.update_of_ne hne])).symm
      rw [efound, Function.update_self]
      rfl
    · intro s'
      rcases eq_or_ne s' sid with rfl | hne
      · intro msg' ctx' n' cmts' fd' own' z' hss
        have hss' := (congrFun e5 s').symm.trans hss
        rw [Function.update_self] at hss'
        cases hss'
        refine ⟨⟨_, (congrFun ekept s').trans (Function.update_self _ _ _), rfl⟩,
          fun k' ws' _ hfd' => ?_⟩
        have efd := (congrFun efound s').symm.trans hfd'
        rw [Function.update_self] at efd
        cases efd
      · refine (hK s').frame ?_ rfl ?_ ?_ rfl
          (fun t u ht => rev5St_tab y k sid cmt msg ctx n c (m, rest) hfree t u ht)
        · rw [e5, Function.update_of_ne hne]
        · rw [efound, Function.update_of_ne hne]
        · rw [ekept, Function.update_of_ne hne]

end Group101Proof
