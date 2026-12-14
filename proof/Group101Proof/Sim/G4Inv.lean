import Group101Proof.Sim.G3Count

/-!
# The invariant of the game G4 while no answer is written over another

`Sim/Plan.md`, section 5, game G4, the count. In the game G4 a `round2` that finds the
vectors of the two other parties asks the message hash of the session and writes a seed for
every slot at the input of the challenge hash. So, for a session that has revealed with
vectors found, the table holds

* the input of the message hash of the session, and
* for every slot, the input of the challenge hash made of the value read from that answer
  and of the high part of the sum of the vectors found.

This holds while no answer is written over another one: while the flag `seedBad` (a seed
written at an input the table held) and the flag of G2 (the answer of the commitments written
at an input the table held) are both down. The second flag is needed as well as the first:
an input of the commitment hash may be the input of a message hash, and the answer written
there at a later `round2` changes the value read, so the challenge inputs of the earlier
session are no longer the ones the table holds. That write raises the flag of G2 and not
`seedBad`.

* `HeldSlots`, `HeldOn`, `Held4`, `Inv4`: the property, and the invariant: a state with the
  two flags down has it;
* `HeldSlots.mono`, `HeldOn.frame`, `Base3.heldOn`, `HeldOn.keep_setSess`, `HeldOn.mark`: what
  keeps it;
* `sign3_held`, `sign3_round2_held`: the signing queries of G3;
* `seedStep_else`, `writeSeeds_held`, `seedStep_held`, `sign4_held`: what G4 adds at a
  `round2`, and the signing queries of G4;
* `sign4_inv4`, `sim4_inv4`, `sim4_run_inv4`, `g4_inv4`: every step of `sim4` keeps the
  invariant, and the last state of the game has it.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **What the table holds for a session with the vectors `ws` found**: the input of the
message hash, and for every slot the input of the challenge hash made of the value read from
that answer and of the high part of the sum of the three vectors. -/
def HeldSlots (y : G3St H) (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx)
    (ws : Party → Slot S → S.Rk) : Prop :=
  ∃ a : S.roSpec.Range (H.muIn k.tr msg ctx), y.g.st.tab (H.muIn k.tr msg ctx) = some a ∧
    ∀ s : Slot S, (y.g.st.tab (H.chalIn (H.muRead k.tr msg ctx a)
      (H.high (ws 0 s + ws 1 s + ws 2 s)))).isSome = true

/-- The table holds these inputs for every session, among those of `P`, that has revealed
with vectors found. -/
def HeldOn (P : B32 → Prop) (y : G3St H) : Prop :=
  ∀ sid msg ctx n cmts fd own z k ws, P sid →
    y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ → y.g.st.key = some k →
    y.found sid = some ws → HeldSlots H y k msg ctx ws

/-- **The property of a state of G4**: for every session that has revealed with vectors
found, the table holds the input of its message hash and the challenge input of every
slot. -/
def Held4 (y : G3St H) : Prop := HeldOn H (fun _ => True) y

/-- **The invariant of the game G4**: a state in which neither the flag of G2 nor the flag
`seedBad` is raised has the property `Held4`. -/
def Inv4 (y : G3St H) : Prop := y.g.bad = false → y.seedBad = false → Held4 H y

variable {H}

/-- The property of one session passes to a table that has lost no answer. -/
theorem HeldSlots.mono {y y' : G3St H} {k : SimKey S} {msg : S.Msg} {ctx : S.Ctx}
    {ws : Party → Slot S → S.Rk} (h : HeldSlots H y k msg ctx ws)
    (htab : ∀ t u, y.g.st.tab t = some u → y'.g.st.tab t = some u) :
    HeldSlots H y' k msg ctx ws := by
  obtain ⟨a, ha, hs⟩ := h
  refine ⟨a, htab _ a ha, fun s => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs s)
  rw [htab _ b hb]
  rfl

/-- **What keeps the property.** The key stays and the table loses no answer; a session of
`Q` that has revealed with vectors found is a session of `P` as it was, with the vectors
found as they were, or has the property itself. -/
theorem HeldOn.frame {P Q : B32 → Prop} {y y' : G3St H} (h : HeldOn H P y)
    (hk : y'.g.st.key = y.g.st.key)
    (htab : ∀ t u, y.g.st.tab t = some u → y'.g.st.tab t = some u)
    (hrev : ∀ sid msg ctx n cmts fd own z k ws, Q sid →
      y'.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ → y'.g.st.key = some k →
      y'.found sid = some ws →
      (P sid ∧ y.g.st.sess sid = y'.g.st.sess sid ∧ y.found sid = y'.found sid) ∨
        HeldSlots H y' k msg ctx ws) : HeldOn H Q y' := by
  intro sid msg ctx n cmts fd own z k ws hQ hs hkk hf
  rcases hrev sid msg ctx n cmts fd own z k ws hQ hs hkk hf with ⟨hP, e1, e2⟩ | h'
  · exact (h sid msg ctx n cmts fd own z k ws hP (e1.trans hs) (hk.symm.trans hkk)
      (e2.trans hf)).mono htab
  · exact h'

/-- A hash query and a public operation of the scheme on the oracles of G3 keep the
property. -/
theorem Base3.heldOn {P : B32 → Prop} {y y' : G3St H} (b : Base3 y y') (h : HeldOn H P y) :
    HeldOn H P y' :=
  h.frame b.key b.tab fun sid _ _ _ _ _ _ _ _ _ hP _ _ _ =>
    Or.inl ⟨hP, (congrFun b.sess sid).symm, (congrFun b.found sid).symm⟩

/-- The property passes to a state in which one session is set to a phase that has not
revealed, with the flag of G2 of another state kept. -/
theorem HeldOn.keep_setSess {P : B32 → Prop} {z : G3St H} (h : HeldOn H P z) (y0 : G3St H)
    (sid : B32) (v : Option (SimSess S)) (hv : isRevealed v = false) :
    HeldOn H P (y0.keep (z.setSess sid v)) := by
  refine h.frame rfl (fun _ _ ht => ht) fun sid' msg ctx n cmts fd own z' k ws hP hs' _ _ =>
    Or.inl ⟨hP, ?_, rfl⟩
  change Function.update z.g.st.sess sid v sid' = _ at hs'
  exact (update_revealed z.g.st.sess sid v hv sid' msg ctx n cmts fd own z' hs').2

/-- The property does not read the flag `late`. -/
theorem HeldOn.mark {P : B32 → Prop} {z : G3St H} (h : HeldOn H P z) (ok : Bool) :
    HeldOn H P (z.mark ok) :=
  h.frame rfl (fun _ _ ht => ht) fun _ _ _ _ _ _ _ _ _ _ hP _ _ _ => Or.inl ⟨hP, rfl, rfl⟩

variable (H)

/-! ## The signing queries of G3 -/

/-- **A signing query of G3 that is no `round2` keeps the property.** -/
theorem sign3_held (strict : Bool) (p : S.Piece) (q : SignQuery S)
    (hq : ∀ sid cmt, q ≠ .round2 sid cmt) (y : G3St H) (h : Held4 H y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    Held4 H z.2 := by
  cases q with
  | round2 sid cmt => exact absurd rfl (hq sid cmt)
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      refine HeldOn.frame h rfl (fun _ _ ht => ht)
        fun sid' msg' ctx' n' cmts fd own z' k' ws _ hs' _ _ => Or.inl ⟨trivial, ?_, rfl⟩
      change Function.update y.g.st.sess sid _ sid' = _ at hs'
      exact (update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z' hs').2
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact HeldOn.frame h rfl (fun _ _ ht => ht)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨trivial, rfl, rfl⟩
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        refine HeldOn.frame h rfl (fun _ _ ht => ht)
          fun sid' msg' ctx' n' cmts fd own z' k' ws _ hs' _ _ => Or.inl ⟨trivial, ?_, rfl⟩
        change Function.update y.g.st.sess sid _ sid' = _ at hs'
        exact (update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z' hs').2
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        refine HeldOn.frame h rfl (fun _ _ ht => ht)
          fun sid' msg' ctx' n' cmts fd own z' k' ws _ hs' _ _ => Or.inl ⟨trivial, ?_, rfl⟩
        change Function.update y.g.st.sess sid _ sid' = _ at hs'
        exact (update_revealed y.g.st.sess sid _ rfl sid' msg' ctx' n' cmts fd own z' hs').2
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact HeldOn.frame h rfl (fun _ _ ht => ht)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨trivial, rfl, rfl⟩
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 : Held4 H r.2 := (base3_run_base3 H _ y r hr).heldOn h
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact (HeldOn.mark h1 false).keep_setSess y sid _ rfl
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          rw [mem_pure_eq hz]
          exact ((base3_run_base3 H _ _ z1 hz1).heldOn (HeldOn.mark h1 _)).keep_setSess y sid _
            rfl
      · rw [mem_pure_eq hz]
        exact h1.keep_setSess y sid _ rfl
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      exact HeldOn.frame h rfl (fun _ _ ht => ht)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨trivial, rfl, rfl⟩
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact ((base3_run_base3 H _ y r hr).heldOn h).keep_setSess y sid _ rfl
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      exact HeldOn.frame h rfl (fun _ _ ht => ht)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨trivial, rfl, rfl⟩

/-- **The `round2` step of G3, where the answer was written at an input the table did not
hold**: the property stays for every other session, and for all sessions where the step did
not answer. -/
theorem sign3_round2_held (strict : Bool) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (y : G3St H) (h : Held4 H y) (z : Option (Slot S → S.Rk) × G3St H)
    (hz : z ∈ support (sign3 H strict p (.round2 sid cmt) y)) (hb : z.2.g.bad = false) :
    HeldOn H (fun s => s ≠ sid) z.2 ∧ (z.1 = none → Held4 H z.2) := by
  obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.round2 sid cmt) y.g)
    (fun r => y.reveal sid cmt r.1 r.2) z hz
  by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    rw [signG_round2_some H p sid cmt y.g k msg ctx n c hk hs] at hr
    obtain ⟨hd, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [mem_pure_eq hr] at hb ⊢
    change (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
      (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd))).g.bad = false at hb
    rw [G3St.reveal_g] at hb
    change (y.g.bad || (y.g.bad ||
      (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)) = false at hb
    have hnone : y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) = none := by
      rcases ht : y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) with _ | u
      · rfl
      · rw [ht] at hb
        simp only [Option.isSome_some, Bool.or_true] at hb
        cases hb
    refine ⟨?_, fun hn => by cases hn⟩
    change HeldOn H (fun s => s ≠ sid) (y.reveal sid cmt (some fun s => S.commit k.rho (hd.1 s))
      (y.g.kb (revealedSt H y.g k sid cmt msg ctx n c hd)))
    rw [G3St.reveal_some y sid cmt _ _ k msg ctx n c hk hs]
    refine HeldOn.frame h rfl (fun t u ht => ?_)
      fun sid' msg' ctx' n' cmts fd own z' k' ws hne _ _ _ => Or.inl ⟨trivial, ?_, ?_⟩
    · change (y.g.st.tab.cacheQuery _ _) t = some u
      have hne : t ≠ H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s) := fun e => by
        subst e
        rw [hnone] at ht
        cases ht
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact ht
    · change y.g.st.sess sid' = Function.update y.g.st.sess sid _ sid'
      rw [Function.update_of_ne hne]
    · change y.found sid' = Function.update y.found sid _ sid'
      rw [Function.update_of_ne hne]
  · rw [signG_round2_none H p sid cmt y.g hc] at hr
    rw [mem_pure_eq hr]
    have hall : Held4 H (y.reveal sid cmt none (y.g.kb y.g)) :=
      HeldOn.frame h rfl (fun _ _ ht => ht)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨trivial, rfl, rfl⟩
    exact ⟨fun sid' msg' ctx' n' cmts fd own z' k' ws _ hs' hk' hf' =>
      hall sid' msg' ctx' n' cmts fd own z' k' ws trivial hs' hk' hf', fun _ => hall⟩

/-! ## What the game G4 adds at a `round2` -/

/-- Elsewhere G4 adds nothing. -/
theorem seedStep_else (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws) :
    seedStep H seed sid o y = pure y := by
  unfold seedStep
  split
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    exact absurd ⟨ownW, k, msg, ctx, n, cmts, fd, own, z, ws, rfl, hk, hs, hf⟩ hne
  · rfl

/-- **The seeds written, where no seed was written at an input the table held**: the table
has lost no answer, and holds the challenge input of every slot. -/
theorem writeSeeds_held (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) (hsb : (writeSeeds H mu ws seed y).seedBad = false) :
    y.seedBad = false ∧
      (∀ t u, y.g.st.tab t = some u → (writeSeeds H mu ws seed y).g.st.tab t = some u) ∧
      ∀ s : Slot S, ((writeSeeds H mu ws seed y).g.st.tab
        (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))).isSome = true := by
  unfold writeSeeds at hsb ⊢
  have key : ∀ (l : List (Slot S)) (y : G3St H),
      (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).seedBad = false →
      y.seedBad = false ∧
      (∀ t u, y.g.st.tab t = some u → (l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st.tab t = some u) ∧
      ∀ s ∈ l, ((l.foldl (fun acc s =>
        acc.writeSeed (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
          (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))) y).g.st.tab
        (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))).isSome = true := by
    intro l
    induction l with
    | nil => exact fun y hy => ⟨hy, fun _ _ ht => ht, fun s hs => absurd hs List.not_mem_nil⟩
    | cons s0 l ih =>
      intro y hy
      rw [List.foldl_cons] at hy ⊢
      obtain ⟨h1, h2, h3⟩ := ih _ hy
      obtain ⟨-, -, -, -, -, -, -, -, -, -, f11, f12, -⟩ :=
        y.writeSeed_frame (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))
          (H.seedAns mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) (seed s0))
      change (y.seedBad || (y.g.st.tab (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)))).isSome)
        = false at h1
      obtain ⟨g1, g2⟩ := Bool.or_eq_false_iff.mp h1
      have hnone : y.g.st.tab (H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0))) = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [g2]; exact Bool.false_ne_true)
      refine ⟨g1, fun t u ht => h2 t u ?_, fun s hs => ?_⟩
      · have hne : t ≠ H.chalIn mu (H.high (ws 0 s0 + ws 1 s0 + ws 2 s0)) := fun e => by
          subst e
          rw [hnone] at ht
          cases ht
        rw [f12 t hne]
        exact ht
      · rcases List.mem_cons.mp hs with rfl | hs'
        · rw [h2 _ _ f11]
          rfl
        · exact h3 s hs'
  obtain ⟨h1, h2, h3⟩ := key (List.finRange S.slots) y hsb
  exact ⟨h1, h2, fun s => h3 s (List.mem_finRange s)⟩

/-- **What G4 adds at a `round2` gives the property for the session of the query**, where no
seed was written at an input the table held. -/
theorem seedStep_held (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y y' : G3St H) (hy : y' ∈ support (seedStep H seed sid o y))
    (h : HeldOn H (fun s => s ≠ sid) y) (hnone : o = none → Held4 H y)
    (hsb : y'.seedBad = false) : Held4 H y' := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [seedStep_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hy
    obtain ⟨a, ha, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [mem_pure_eq hy] at hsb ⊢
    have b := hash3_base3 H _ y a ha
    have hta := hash3_ans H _ y a ha
    obtain ⟨-, w2, w3⟩ := writeSeeds_held H (H.muRead k.tr msg ctx a.1) ws seed a.2 hsb
    obtain ⟨-, -, -, c4, c5, -, c7, -, -, -, -, -⟩ :=
      writeSeeds_frame H (H.muRead k.tr msg ctx a.1) ws seed a.2
    refine HeldOn.frame (b.heldOn h) c4 w2
      fun sid' msg' ctx' n' cmts' fd' own' z' k' ws' _ hs' hk' hf' => ?_
    by_cases hsid : sid' = sid
    · subst hsid
      refine Or.inr ?_
      rw [c5, b.sess, hs] at hs'
      rw [c4, b.key, hk] at hk'
      rw [c7, b.found, hf] at hf'
      cases hs'
      cases hk'
      cases hf'
      exact ⟨a.1, w2 _ _ hta, w3⟩
    · exact Or.inl ⟨hsid, by rw [c5], by rw [c7]⟩
  · rw [seedStep_else H seed sid o y hc] at hy
    rw [mem_pure_eq hy]
    intro sid' msg' ctx' n' cmts' fd' own' z' k' ws' _ hs' hk' hf'
    by_cases hsid : sid' = sid
    · subst hsid
      rcases o with _ | ownW
      · exact hnone rfl sid' msg' ctx' n' cmts' fd' own' z' k' ws' trivial hs' hk' hf'
      · exact absurd ⟨ownW, k', msg', ctx', n', cmts', fd', own', z', ws', rfl, hk', hs', hf'⟩ hc
    · exact h sid' msg' ctx' n' cmts' fd' own' z' k' ws' hsid hs' hk' hf'

/-- **A signing query of G4 keeps the property**, where it ends with the flag of G2 and the
flag `seedBad` down. -/
theorem sign4_held (p : S.Piece) (q : SignQuery S) (y : G3St H) (h : Held4 H y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4 H p q y))
    (hb : z.2.g.bad = false) (hsb : z.2.seedBad = false) : Held4 H z.2 := by
  by_cases hq : ∀ sid cmt, q ≠ .round2 sid cmt
  · rw [sign4_of_not_round2 H p q y hq] at hz
    exact sign3_held H true p q hq y h z hz
  · have hq' : ∃ sid cmt, q = .round2 sid cmt := by
      by_contra hno
      exact hq fun sid cmt e => hno ⟨sid, cmt, e⟩
    obtain ⟨sid, cmt, rfl⟩ := hq'
    rw [sign4_round2] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y', hy', hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz] at hb hsb ⊢
    obtain ⟨-, -, f3, -, -, -, -, -, -, -, -⟩ := seedStep_frame H seed sid r.1 r.2 y' hy'
    obtain ⟨g1, g2⟩ := sign3_round2_held H true p sid cmt y h r hr (f3.symm.trans hb)
    exact seedStep_held H seed sid r.1 r.2 y' hy' g1 g2 hsb

/-! ## The invariant along the game -/

/-- **A signing query of G4 keeps the invariant.** -/
theorem sign4_inv4 (p : S.Piece) (q : SignQuery S) (y : G3St H) (hI : Inv4 H y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4 H p q y)) : Inv4 H z.2 := by
  intro hb hsb
  have hf := sign4_flag4Le H p q y z hz
  have hyb : y.g.bad = false := by
    rcases e : y.g.bad with _ | _
    · rfl
    · rw [hf.1.1 e] at hb
      cases hb
  have hys : y.seedBad = false := by
    rcases e : y.seedBad with _ | _
    · rfl
    · rw [hf.2 e] at hsb
      cases hsb
  exact sign4_held H p q y (hI hyb hys) z hz hb hsb

/-- One query on the oracles of G3 keeps the invariant. -/
theorem base3_inv4 (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hI : Inv4 H y)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    Inv4 H z.2 := by
  intro hb hsb
  have b := base3_base3 H t y z hz
  exact b.heldOn (hI (b.bad.symm.trans hb) ((base3_seedBad H t y z hz).symm.trans hsb))

/-- A public operation of the scheme on the oracles of G3 keeps the invariant. -/
theorem base3_run_inv4 {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hI : Inv4 H y) (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    Inv4 H z.2 := by
  intro hb hsb
  have b := base3_run_base3 H oa y z hz
  exact b.heldOn (hI (b.bad.symm.trans hb) ((base3_run_seedBad H oa y z hz).symm.trans hsb))

/-- **Every query of the adversary against the signer of G4 keeps the invariant.** -/
theorem sim4_inv4 (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (hs : Inv4 H s.2) (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4 H p) t).run s)) : Inv4 H w.2.2 := by
  rcases t with t | q
  · rw [sim4_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact base3_inv4 H t s.2 hs a ha
  · rw [sim4_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign4_inv4 H p q s.2 hs a ha

/-- The second stage against the signer of G4 keeps the invariant. -/
theorem sim4_run_inv4 (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G3St H) (hs : Inv4 H s.2) (z : α × (SimTrack S × G3St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim4 H p)) oa).run s)) : Inv4 H z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim4 H p)) (fun y => Inv4 H y.2)
    (fun t s hs w hw => sim4_inv4 H p t s hs w hw) oa hs z hz

/-- A state with no session has the property. -/
theorem held4_of_no_sess (y : G3St H) (hs : y.g.st.sess = fun _ => none) : Held4 H y := by
  intro sid msg ctx n cmts fd own z k ws _ hs' _ _
  rw [hs] at hs'
  cases hs'

/-- **The last state of the game G4 has the invariant** (`Sim/Plan.md`, G4): if neither the
flag of G2 nor the flag `seedBad` is raised, then for every session that has revealed with
vectors found the table holds the input of its message hash and, for every slot, the input
of the challenge hash made of the value read from that answer and of the high part of the
sum of the vectors found. -/
theorem g4_inv4 (A : IdealAdversary S) (z : Bool × G3St H) (hz : z ∈ support (g4Run H A)) :
    Inv4 H z.2 := by
  unfold g4Run at hz
  rw [game4_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail4 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  have b1 := base3_run_base3 H _ _ z1 hz1
  refine base3_run_inv4 H _ y.2.2 (sim4_run_inv4 H piece _ _ (fun _ _ => ?_) y hy) v hv
  exact held4_of_no_sess H _ b1.sess

end Group101Proof
