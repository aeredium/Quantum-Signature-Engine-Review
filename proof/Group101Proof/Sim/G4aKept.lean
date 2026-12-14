import Group101Proof.Sim.G4aCount

/-!
# The count of the answers kept beside the table along the game G4a

`Sim/Plan.md`, section 5, game G4, goal E4. The game G4a keeps answers beside its table, in
the field `pend`: at a `round2` that is answered and finds the vectors of the two other
parties, at most one answer at an input of the message hash and at most one seed, written as
an answer at an input of the challenge hash, for every slot. A hash query and the answer
written at a `round2` only take answers out. So the answers kept are counted by the attempts:
a `round2` that is answered ends the wait of its session, and a session waits only after a
`start` or a `next`.

* `KeptCount c y`: there are two lists that hold every input at which the state `y` keeps an
  answer. The first holds inputs of the message hash and, with the sessions that wait, has at
  most `c` entries. The second holds inputs of the challenge hash and, with the number of
  slots times the sessions that wait, has at most the number of slots times `c` entries;
* `KeptCount.frame`, `KeptCount.mono`, `KeptCount.keep_setSess`: what keeps it;
* `Shrink`, `hash4a_shrink`, `base4a_run_shrink`: a hash query and a public operation of the
  scheme on the oracles of G4a keep no new answer and leave the sessions;
* `sign3_open_kept`, `sign3_round2_kept`, `dropWritten_shrink`, `sideStepV_kept`,
  `round2A_kept`, `round3B_kept`, `finishB_kept`: the signing queries;
* `sign4a_kept`, `sim4a_kept`: a signing query and a query of the adversary keep the count,
  with one more for a query that starts an attempt;
* `run_family`: a property with a number that a counted query raises by one, over a run;
* `g4a_kept_count`: at the end of the game G4a, for an adversary that starts at most `qS`
  attempts, every input at which an answer is kept is on one of two lists: at most `qS`
  inputs of the message hash and at most the number of slots times `qS` inputs of the
  challenge hash.

No hypothesis is used but the number of attempts. The count bounds lists and no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The count of the answers kept.** Two lists hold every input at which an answer is kept:
inputs of the message hash, at most `c` with the sessions that wait, and inputs of the
challenge hash, at most the number of slots times `c` with the number of slots times the
sessions that wait. -/
def KeptCount (c : ℕ) (y : G3St H) : Prop :=
  ∃ lm ls : List S.ιRO,
    (∀ t, (y.g.pend t).isSome = true → t ∈ lm ∨ t ∈ ls) ∧
    (∀ t ∈ lm, ∃ tr msg ctx, t = H.muIn tr msg ctx) ∧
    (∀ t ∈ ls, ∃ mu hi, t = H.chalIn mu hi) ∧
    lm.length + waiting y.g.st.sess ≤ c ∧
    ls.length + S.slots * waiting y.g.st.sess ≤ S.slots * c

variable {H}

/-- The count passes to a state that keeps no new answer and in which no more sessions
wait. -/
theorem KeptCount.frame {c : ℕ} {y y' : G3St H} (h : KeptCount H c y)
    (hp : ∀ t, (y'.g.pend t).isSome = true → (y.g.pend t).isSome = true)
    (hw : waiting y'.g.st.sess ≤ waiting y.g.st.sess) : KeptCount H c y' := by
  obtain ⟨lm, ls, h1, h2, h3, h4, h5⟩ := h
  refine ⟨lm, ls, fun t ht => h1 t (hp t ht), h2, h3, le_trans (Nat.add_le_add_left hw _) h4,
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _) h5⟩

/-- The count with a larger number. -/
theorem KeptCount.mono {c c' : ℕ} {y : G3St H} (h : KeptCount H c y) (hc : c ≤ c') :
    KeptCount H c' y := by
  obtain ⟨lm, ls, h1, h2, h3, h4, h5⟩ := h
  exact ⟨lm, ls, h1, h2, h3, le_trans h4 hc, le_trans h5 (Nat.mul_le_mul_left _ hc)⟩

/-- **A state that keeps no answer the first does not keep, with the same sessions.** -/
def Shrink (y y' : G3St H) : Prop :=
  (∀ t, (y'.g.pend t).isSome = true → (y.g.pend t).isSome = true) ∧
    y'.g.st.sess = y.g.st.sess

theorem Shrink.refl (y : G3St H) : Shrink y y := ⟨fun _ h => h, rfl⟩

theorem Shrink.trans {x y z : G3St H} (h1 : Shrink x y) (h2 : Shrink y z) : Shrink x z :=
  ⟨fun t h => h1.1 t (h2.1 t h), h2.2.trans h1.2⟩

theorem Base3.shrink {y y' : G3St H} (b : Base3 y y') : Shrink y y' :=
  ⟨fun t h => by rwa [b.pend] at h, b.sess⟩

theorem KeptCount.shrink {c : ℕ} {y y' : G3St H} (h : KeptCount H c y) (hs : Shrink y y') :
    KeptCount H c y' :=
  h.frame hs.1 (le_of_eq (by rw [hs.2]))

/-- The count passes to a state in which one session is set to a phase that does not wait,
after steps that keep no new answer, with the flag of G2 of another state kept. -/
theorem KeptCount.keep_setSess {c : ℕ} {y X : G3St H} (h : KeptCount H c y) (hX : Shrink y X)
    (y0 : G3St H) (sid : B32) (v : Option (SimSess S)) (hv : isCommitted v = false) :
    KeptCount H c (y0.keep (X.setSess sid v)) := by
  refine h.frame (fun t ht => hX.1 t ht) ?_
  change waiting (Function.update X.g.st.sess sid v) ≤ _
  rw [hX.2]
  exact waiting_update_of_not _ sid v hv

/-- The count does not read the key. -/
theorem KeptCount.setKey {c : ℕ} {y : G3St H} (h : KeptCount H c y) (k : SimKey S) :
    KeptCount H c (y.setKey k) :=
  h.frame (fun _ ht => ht) (le_refl _)

variable (H)

/-! ## A hash query and a public operation of the scheme -/

/-- **A hash query of G4a keeps no new answer and leaves the sessions.** -/
theorem hash4a_shrink (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : Shrink y z.2 := by
  rcases hash4a_cases H t y z hz with h | ⟨-, -, e⟩
  · exact (hash3_base3 H t y z h).shrink
  · rw [e]
    refine ⟨fun t' ht' => ?_, ?_⟩
    · rw [fresh3_pend] at ht'
      rcases eq_or_ne t' t with rfl | hne
      · change (Function.update y.g.pend t' none t').isSome = true at ht'
        rw [Function.update_self] at ht'
        cases ht'
      · change ((QueryCache.ofFn (Function.update y.g.pend t none)) t').isSome = true at ht'
        rwa [cache_drop_apply_ne _ hne] at ht'
    · unfold fresh3
      rw [G3St.see_g]
      rfl

/-- One query on the oracles of G4a keeps no new answer and leaves the sessions. -/
theorem base4a_shrink (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base4a H t).run y)) :
    Shrink y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Shrink.refl y
  · exact hash4a_shrink H t y z hz

/-- **A public operation of the scheme on the oracles of G4a keeps no new answer and leaves
the sessions.** -/
theorem base4a_run_shrink {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) : Shrink y z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base4a H) (fun y' => Shrink y y') (fun t s hs w hw => hs.trans (base4a_shrink H t s w hw))
    oa (Shrink.refl y) z hz

/-! ## The signing queries -/

/-- **A `start` or a `next` of G3 leaves the answers kept, and lets at most one more session
wait.** -/
theorem sign3_open_kept (strict : Bool) (p : S.Piece) (q : SignQuery S)
    (hq : q.startsAttempt = true) (y : G3St H) (z : (signSpec S).Range q × G3St H)
    (hz : z ∈ support (sign3 H strict p q y)) :
    z.2.g.pend = y.g.pend ∧ waiting z.2.g.st.sess ≤ waiting y.g.st.sess + 1 := by
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, waiting_update_le y.g.st.sess sid _⟩
    · rw [signG_start_none H p sid msg ctx y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, Nat.le_succ _⟩
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hc : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, waiting_update_le y.g.st.sess sid _⟩
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        exact ⟨rfl, waiting_update_le y.g.st.sess sid _⟩
    · rw [signG_next_none H p sid y.g hc] at hr
      rw [mem_pure_eq hr]
      exact ⟨rfl, Nat.le_succ _⟩
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid zz => cases hq

/-- **A `round2` of G3 leaves the answers kept; it is refused and leaves the sessions, or it
ends the wait of one session.** -/
theorem sign3_round2_kept (strict : Bool) (p : S.Piece) (sid : B32) (cmt : Party → B32)
    (y : G3St H) (z : Option (Slot S → S.Rk) × G3St H)
    (hz : z ∈ support (sign3 H strict p (.round2 sid cmt) y)) :
    z.2.g.pend = y.g.pend ∧
      ((z.1 = none ∧ z.2.g.st.sess = y.g.st.sess) ∨
        waiting z.2.g.st.sess + 1 ≤ waiting y.g.st.sess) := by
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
    refine ⟨rfl, Or.inr ?_⟩
    exact waiting_update_lt y.g.st.sess sid _ (by rw [hs]; rfl) rfl
  · rw [signG_round2_none H p sid cmt y.g hc] at hr
    rw [mem_pure_eq hr]
    dsimp only
    rw [G3St.reveal_g]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The answer kept at the input written taken out: no new answer is kept, and the sessions
stay. -/
theorem dropWritten_shrink (o : Option (Slot S → S.Rk)) (y : G3St H) :
    Shrink y (dropWritten H o y) := by
  unfold dropWritten
  split
  · rename_i ownW k hk
    refine ⟨fun t' ht' => ?_, rfl⟩
    rcases eq_or_ne t' (H.cmtIn k.tr k.h ownW) with rfl | hne
    · change (Function.update y.g.pend _ none _).isSome = true at ht'
      rw [Function.update_self] at ht'
      cases ht'
    · change ((QueryCache.ofFn (Function.update y.g.pend _ none)) t').isSome = true at ht'
      rwa [cache_drop_apply_ne _ hne] at ht'
  · exact Shrink.refl y

/-- An answer kept unless the input is held: the answers kept are those of before, and
perhaps one at that input. -/
theorem keepAt_kept (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) (t' : S.ιRO)
    (h : ((y.keepAt t u).g.pend t').isSome = true) :
    (y.g.pend t').isSome = true ∨ t' = t := by
  unfold G3St.keepAt at h
  by_cases hh : y.heldAt t = true
  · rw [ite_eq_left hh] at h
    exact Or.inl h
  · rw [ite_eq_right hh] at h
    rcases eq_or_ne t' t with e | e
    · exact Or.inr e
    · change ((y.g.pend.cacheQuery t u) t').isSome = true at h
      rw [QueryCache.cacheQuery_of_ne _ _ e] at h
      exact Or.inl h

/-- **The seeds kept for the slots of an attempt**: the answers kept are those of before, and
perhaps one at the challenge input of each slot; the sessions stay. -/
theorem keepSeedsV_kept (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) :
    (keepSeedsV H mu ws seed y).g.st.sess = y.g.st.sess ∧
      ∀ t, ((keepSeedsV H mu ws seed y).g.pend t).isSome = true →
        (y.g.pend t).isSome = true ∨
          t ∈ (List.finRange S.slots).map
            (fun s => H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s))) := by
  unfold keepSeedsV
  generalize List.finRange S.slots = l
  induction l generalizing y with
  | nil => exact ⟨rfl, fun t ht => Or.inl ht⟩
  | cons s l ih =>
    rw [List.foldl_cons]
    obtain ⟨e1, e2⟩ := ih (y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
      (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s)))
    have es : (y.keepAt (H.chalIn mu (H.high (ws 0 s + ws 1 s + ws 2 s)))
        (H.seedAns mu (H.high (ws 0 s + ws 1 s + ws 2 s)) (seed s))).g.st.sess = y.g.st.sess := by
      unfold G3St.keepAt
      split <;> rfl
    refine ⟨e1.trans es, fun t ht => ?_⟩
    rcases e2 t ht with h | h
    · rcases keepAt_kept H y _ _ t h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [List.map_cons, h']; exact List.mem_cons_self)
    · exact Or.inr (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h)

/-- **What G4a adds at a `round2`**: the sessions stay; the answers kept are those of before,
and perhaps one at an input of the message hash and one at an input of the challenge hash
for each slot. Where the step of G3 did not answer nothing is added. -/
theorem sideStepV_kept (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (r : Unit × G3St H) (hr : r ∈ support (sideStepV H seed sid o y)) :
    r.2.g.st.sess = y.g.st.sess ∧
      ∃ lm1 ls1 : List S.ιRO, lm1.length ≤ 1 ∧ ls1.length ≤ S.slots ∧
        (o = none → lm1 = [] ∧ ls1 = []) ∧
        (∀ t ∈ lm1, ∃ tr msg ctx, t = H.muIn tr msg ctx) ∧
        (∀ t ∈ ls1, ∃ mu hi, t = H.chalIn mu hi) ∧
        ∀ t, (r.2.g.pend t).isSome = true →
          (y.g.pend t).isSome = true ∨ t ∈ lm1 ∨ t ∈ ls1 := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStepV_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hr
    obtain ⟨a, ha, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [mem_pure_eq hr]
    obtain ⟨e1, e2⟩ := keepSeedsV_kept H (H.muRead k.tr msg ctx a.1) ws seed a.2
    have ha' : a.2.g.st.sess = y.g.st.sess ∧ ∀ t, (a.2.g.pend t).isSome = true →
        (y.g.pend t).isSome = true ∨ t = H.muIn k.tr msg ctx := by
      rcases sideAsk_mem H _ y a ha with e | ⟨-, e⟩
      · rw [e]
        exact ⟨rfl, fun t ht => Or.inl ht⟩
      · rw [e]
        refine ⟨rfl, fun t ht => ?_⟩
        rcases eq_or_ne t (H.muIn k.tr msg ctx) with e' | e'
        · exact Or.inr e'
        · change ((y.g.pend.cacheQuery _ a.1) t).isSome = true at ht
          rw [QueryCache.cacheQuery_of_ne _ _ e'] at ht
          exact Or.inl ht
    refine ⟨e1.trans ha'.1, [H.muIn k.tr msg ctx],
      (List.finRange S.slots).map (fun s => H.chalIn (H.muRead k.tr msg ctx a.1)
        (H.high (ws 0 s + ws 1 s + ws 2 s))), le_refl _, ?_, (fun h => by cases h), ?_, ?_, ?_⟩
    · rw [List.length_map, List.length_finRange]
    · intro t ht
      rw [List.mem_singleton] at ht
      exact ⟨_, _, _, ht⟩
    · intro t ht
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, _, rfl⟩
    · intro t ht
      rcases e2 t ht with h | h
      · rcases ha'.2 t h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (by rw [h']; exact List.mem_singleton_self _))
      · exact Or.inr (Or.inr h)
  · rw [sideStepV_else H seed sid o y hc] at hr
    rw [mem_pure_eq hr]
    exact ⟨rfl, [], [], Nat.zero_le _, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩,
      fun t ht => absurd ht List.not_mem_nil, fun t ht => absurd ht List.not_mem_nil,
      fun t ht => Or.inl ht⟩

/-- **A `round2` of G4a keeps the count.** -/
theorem round2A_kept (p : S.Piece) (sid : B32) (cmt : Party → B32) {c : ℕ} (y : G3St H)
    (h : KeptCount H c y) (z : Option (Slot S → S.Rk) × G3St H)
    (hz : z ∈ support (round2A H true p sid cmt y)) : KeptCount H c z.2 := by
  change z ∈ support (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>=
    fun seed => core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) at hz
  obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  unfold core2 at hw
  obtain ⟨r0, hr0, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [mem_pure_eq hw] at hr
  obtain ⟨ep, hcase⟩ := sign3_round2_kept H true p sid cmt y r0 hr0
  have hd := dropWritten_shrink H r0.1 r0.2
  obtain ⟨es, lm1, ls1, hl1, hl2, hno, hf1, hf2, hsub⟩ :=
    sideStepV_kept H seed sid r0.1 (dropWritten H r0.1 r0.2) r hr
  obtain ⟨lm, ls, h1, h2, h3, h4, h5⟩ := h
  have hsess : r.2.g.st.sess = r0.2.g.st.sess := es.trans hd.2
  have hpend : ∀ t, (r.2.g.pend t).isSome = true → t ∈ lm1 ++ lm ∨ t ∈ ls1 ++ ls := fun t ht => by
    rcases hsub t ht with h' | h' | h'
    · have h'' := hd.1 t h'
      rw [ep] at h''
      rcases h1 t h'' with g | g
      · exact Or.inl (List.mem_append_right _ g)
      · exact Or.inr (List.mem_append_right _ g)
    · exact Or.inl (List.mem_append_left _ h')
    · exact Or.inr (List.mem_append_left _ h')
  have hfm : ∀ t ∈ lm1 ++ lm, ∃ tr msg ctx, t = H.muIn tr msg ctx := fun t ht => by
    rcases List.mem_append.mp ht with g | g
    · exact hf1 t g
    · exact h2 t g
  have hfs : ∀ t ∈ ls1 ++ ls, ∃ mu hi, t = H.chalIn mu hi := fun t ht => by
    rcases List.mem_append.mp ht with g | g
    · exact hf2 t g
    · exact h3 t g
  refine ⟨lm1 ++ lm, ls1 ++ ls, hpend, hfm, hfs, ?_, ?_⟩
  · change (lm1 ++ lm).length + waiting r.2.g.st.sess ≤ c
    rw [List.length_append, hsess]
    rcases hcase with ⟨hn, hs⟩ | hlt
    · obtain ⟨e1, -⟩ := hno hn
      rw [e1, hs]
      exact le_of_eq_of_le (by rw [List.length_nil, Nat.zero_add]) h4
    · omega
  · change (ls1 ++ ls).length + S.slots * waiting r.2.g.st.sess ≤ S.slots * c
    rw [List.length_append, hsess]
    rcases hcase with ⟨hn, hs⟩ | hlt
    · obtain ⟨-, e2⟩ := hno hn
      rw [e2, hs]
      exact le_of_eq_of_le (by rw [List.length_nil, Nat.zero_add]) h5
    · have hm : S.slots * (waiting r0.2.g.st.sess + 1) ≤ S.slots * waiting y.g.st.sess :=
        Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at hm
      omega

/-- **A `round3` of G4a keeps the count.** -/
theorem round3B_kept (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) {c : ℕ} (y : G3St H)
    (h : KeptCount H c y) (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) : KeptCount H c z.2 := by
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hc
    rw [round3B_some H p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkept] at hz
    unfold r3Form at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_shrink H _ y r hr
    unfold r3Rest at hz
    split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact h.keep_setSess (X := r.2.mark false) s1 y sid _ rfl
      · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have s2 := base4a_run_shrink H _ _ z1 hz1
        rw [mem_pure_eq hz]
        exact h.keep_setSess (s1.trans (Shrink.trans ⟨fun _ ht => ht, rfl⟩ s2)) y sid _ rfl
    · rw [mem_pure_eq hz]
      exact h.keep_setSess s1 y sid _ rfl
  · rw [round3B_else H p sid w y hc] at hz
    rw [mem_pure_eq hz]
    exact h.frame (fun _ ht => ht) (le_refl _)

/-- **A `finish` of G4a keeps the count.** -/
theorem finishB_kept (sid : B32) (zz : Party → Slot S → Option S.Resp) {c : ℕ} (y : G3St H)
    (h : KeptCount H c y) (z : Option S.Sig × G3St H)
    (hz : z ∈ support (finishB (base4a H) sid zz y)) : KeptCount H c z.2 := by
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid zz y k msg ctx n w zOwn hk hs] at hz
    unfold finForm at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact h.keep_setSess (base4a_run_shrink H _ y r hr) y sid _ rfl
  · rw [finishB_else H sid zz y hc] at hz
    rw [mem_pure_eq hz]
    exact h.frame (fun _ ht => ht) (le_refl _)

/-- **A signing query of G4a keeps the count**, with one more for a query that starts an
attempt. -/
theorem sign4a_kept (p : S.Piece) (q : SignQuery S) {c : ℕ} (y : G3St H)
    (h : KeptCount H c y) (z : (signSpec S).Range q × G3St H)
    (hz : z ∈ support (sign4a H true p q y)) :
    KeptCount H (c + if q.startsAttempt = true then 1 else 0) z.2 := by
  have hopen : ∀ (q : SignQuery S), q.startsAttempt = true →
      ∀ z : (signSpec S).Range q × G3St H, z ∈ support (sign3 H true p q y) →
      KeptCount H (c + 1) z.2 := fun q hq z hz => by
    obtain ⟨e1, e2⟩ := sign3_open_kept H true p q hq y z hz
    obtain ⟨lm, ls, h1, h2, h3, h4, h5⟩ := h
    refine ⟨lm, ls, fun t ht => h1 t (by rwa [e1] at ht), h2, h3, by omega, ?_⟩
    have hm : S.slots * waiting z.2.g.st.sess ≤ S.slots * (waiting y.g.st.sess + 1) :=
      Nat.mul_le_mul_left _ e2
    rw [Nat.mul_succ] at hm ⊢
    omega
  cases q with
  | start sid msg ctx => exact hopen _ rfl z hz
  | next sid => exact hopen _ rfl z hz
  | round2 sid cmt => exact round2A_kept H p sid cmt y h z hz
  | round3 sid w => exact round3B_kept H p sid w y h z hz
  | finish sid zz => exact finishB_kept H sid zz y h z hz

/-- **A query of the adversary against the signer of G4a keeps the count**, with one more
for a query that starts an attempt. -/
theorem sim4a_kept (p : S.Piece) (t : (IdealSpec S).Domain) {c : ℕ} (s : SimTrack S × G3St H)
    (h : KeptCount H c s.2) (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4a H true p) t).run s)) :
    KeptCount H (c + if isIdealAttemptStart S t = true then 1 else 0) w.2.2 := by
  rcases t with t | q
  · rw [sim4a_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact h.shrink (base4a_shrink H t s.2 a ha)
  · rw [sim4a_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign4a_kept H p q s.2 h a ha

/-- **A property with a number that a counted query raises by one, over a run**: if a query
of the kind `p` leads from a state with the number `c` to a state with the number `c + 1`,
and every other query keeps the number, a program with at most `n` queries of that kind
leads from the number `c` to the number `c + n`. -/
theorem run_family {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (Q : ℕ → σ → Prop) (hQ : ∀ c c' s, c ≤ c' →
      Q c s → Q c' s) (p : ι → Prop) [DecidablePred p]
    (hstep : ∀ t s c, Q c s → ∀ w ∈ support ((impl t).run s), Q (c + if p t then 1 else 0) w.2)
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : oa.IsQueryBoundP p n) (s : σ) (c : ℕ)
    (hs : Q c s) (z : α × σ) (hz : z ∈ support ((simulateQ impl oa).run s)) : Q (c + n) z.2 := by
  induction oa using OracleComp.inductionOn generalizing n s c with
  | pure x =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (x, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hQ c _ s (Nat.le_add_right _ _) hs
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨hc, hk⟩ := h
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hst := hstep t s c hs w hw
    have hi := ih w.1 (hk w.1) w.2 _ hst hz
    by_cases hp : p t
    · have hpos : 0 < n := hc.resolve_left (not_not.2 hp)
      simp only [hp, ↓reduceIte] at hi
      exact hQ _ _ _ (by omega) hi
    · simp only [hp, ↓reduceIte] at hi
      exact hQ _ _ _ (by omega) hi

/-- **The count of the answers kept at the end of the game G4a** (`Sim/Plan.md`, G4, goal
E4). For an adversary that starts at most `qS` attempts: at the end of the game G4a every
input at which an answer is kept beside the table is on one of two lists, the first of at
most `qS` inputs of the message hash and the second of at most the number of slots times
`qS` inputs of the challenge hash. So at most one answer of the message hash and one seed
for each slot are kept for each attempt. -/
theorem g4a_kept_count (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) :
    ∃ lm ls : List S.ιRO,
      (∀ t, (z.2.g.pend t).isSome = true → t ∈ lm ∨ t ∈ ls) ∧
      (∀ t ∈ lm, ∃ tr msg ctx, t = H.muIn tr msg ctx) ∧
      (∀ t ∈ ls, ∃ mu hi, t = H.chalIn mu hi) ∧
      lm.length ≤ qS ∧ ls.length ≤ S.slots * qS := by
  unfold g4aRun at hz
  rw [game4a_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail4a at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  have h0 : KeptCount H 0 (G3St.init H) :=
    ⟨[], [], fun t ht => absurd ht Bool.false_ne_true, fun t ht => absurd ht List.not_mem_nil,
      fun t ht => absurd ht List.not_mem_nil,
      le_of_eq (by change 0 + waiting (fun _ : B32 => (none : Option (SimSess S))) = 0
                   rw [waiting_none]),
      le_of_eq (by change 0 + S.slots * waiting (fun _ : B32 => (none : Option (SimSess S))) =
                     S.slots * 0
                   rw [waiting_none, Nat.mul_zero])⟩
  have h1 : KeptCount H 0 z1.2 := h0.shrink (base4a_run_shrink H _ _ z1 hz1)
  have h2 := run_family (simRunImpl (sim4a H true piece))
    (fun c (s : SimTrack S × G3St H) => KeptCount H c s.2) (fun c c' s hc hq => hq.mono hc)
    (fun t => isIdealAttemptStart S t = true)
    (fun t s c hs w hw => sim4a_kept H piece t s hs w hw) _ (hA.1 _ _ _) _ 0
    (h1.setKey _) y hy
  have h3 : KeptCount H (0 + qS) v.2 := h2.shrink (base4a_run_shrink H _ _ v hv)
  obtain ⟨lm, ls, g1, g2, g3, g4, g5⟩ := h3
  exact ⟨lm, ls, g1, g2, g3, by omega, by
    rw [Nat.zero_add] at g5
    exact le_trans (Nat.le_add_right _ _) g5⟩

end Group101Proof
