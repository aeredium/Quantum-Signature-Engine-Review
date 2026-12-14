import Group101Proof.Sim.G2Dist

/-!
# What a session that waits keeps of round 1 is not read before its `round2`

`Sim/Plan.md`, section 5, game G2, step 3 of the route by a bad state, and section 8, goal 5,
(d3). The distinguisher of `Sim/G2Dist.lean` keeps, for the first slot of the attempt number
`j`, a mask that is not the mask of the vector it was handed. This file proves that it makes
no difference to the game stopped at the `round2` of that attempt: the game in which the
first slot of the attempt number `j` has the commitment of a fresh mask, with another mask
kept, says that the mark of `j` is set as often as the game G2b with its attempts counted.

* `G2St.withKept`, `hash2_withKept`, `base2_run_withKept`, `writeKept_withKept`,
  `hit_withKept`: a hash query, a public operation of the scheme, the write of the answer
  kept and the marks do not read what is kept of round 1;
* `keptAfter`, `signB_withKept`: a signing query of G2b reads what the session of the query
  keeps only at a `round2` on a session that waits and at a `round3` on a session that has
  revealed; elsewhere what is kept may be anything, and the query answers the same;
* `eraseOf`, `eraseSt`, `eraseSt_absorb`: the state with what is kept forgotten for the
  sessions whose current attempt is number `j` and that wait or are closed;
* `runUntil_proj_pr`: a run that stops seen through a map of the state, for the probability
  of what follows, with the step asked in that form;
* `implB_erase`: a step of G2b away from the stop, seen through the forgetting, does not
  depend on what was forgotten before it;
* `openV_resample`, `implJ_erase`: the step that starts the attempt number `j`, seen through
  the forgetting, is the same in the two games, because to draw one mask again changes
  nothing (`finMapM_resample`);
* `stopFrom_opJ_eq`: the two games stopped say that the mark of `j` is set equally often.

It uses that there is a slot, and no other hypothesis.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A run that stops, seen through a map of its state, for the probability of what
follows.** As `runUntil_proj`, with the step asked as an equality of probabilities for every
continuation, on the states of an invariant and away from the stop. -/
theorem runUntil_proj_pr {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ κ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (core : QueryImpl spec (StateT κ ProbComp))
    (p : σ → κ) (stop : ι → σ → Bool) (stopc : ι → κ → Bool) (I : σ → Prop)
    (hstop : ∀ t s, I s → stop t s = stopc t (p s))
    (hstep : ∀ t s, I s → ¬stop t s = true → ∀ K : spec.Range t × κ → ProbComp Prop,
      prEvent ((impl t).run s >>= fun w => K (w.1, p w.2)) = prEvent ((core t).run (p s) >>= K))
    (hI : ∀ t s, I s → ¬stop t s = true → ∀ w ∈ support ((impl t).run s), I w.2)
    (oa : OracleComp spec α) (s : σ) (hs : I s) (K : Stopped spec α × κ → ProbComp Prop) :
    prEvent (runUntil impl stop oa s >>= fun z => K (z.1, p z.2)) =
      prEvent (runUntil core stopc oa (p s) >>= K) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rw [runUntil_pure, runUntil_pure, pure_bind, pure_bind]
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, ← hstop t s hs]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst, pure_bind, pure_bind]
    · rw [ite_eq_right hst, ite_eq_right hst, bind_assoc, bind_assoc,
        ← hstep t s hs hst (fun w' => runUntil core stopc (k w'.1) w'.2 >>= K)]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun w hw =>
        ih w.1 w.2 (hI t s hs hst w hw)

variable {S : Scheme} {H : HashShape S}

/-! ## What is kept of round 1 is not read by the hash -/

/-- The state with what is kept of round 1 replaced. -/
def G2St.withKept (x : G2St H) (K : Kept1 S) : G2St H := { x with kept := K }

variable (H)

/-- A hash query of G2b does not read what is kept of round 1. -/
theorem hash2_withKept (t : S.ιRO) (x : G2St H) (K : Kept1 S) :
    (hash2 H false t).run (x.withKept K) =
      (fun w : S.roSpec.Range t × G2St H => (w.1, w.2.withKept K)) <$>
        (hash2 H false t).run x := by
  unfold hash2
  rw [keepBad_run, keepBad_run]
  unfold G2St.withKept
  dsimp only
  rcases h1 : x.st.tab t with _ | u <;> rcases h2 : x.pend t with _ | u' <;>
    simp only [Functor.map_map, Bool.false_eq_true, ↓reduceIte]

/-- One query on the oracles of G2b does not read what is kept of round 1. -/
theorem base2_withKept (t : (unifSpec + S.roSpec).Domain) (x : G2St H) (K : Kept1 S) :
    (baseOf H (hash2 H false) t).run (x.withKept K) =
      (fun w : (unifSpec + S.roSpec).Range t × G2St H => (w.1, w.2.withKept K)) <$>
        (baseOf H (hash2 H false) t).run x := by
  rcases t with n | t
  · change (fun a => (a, x.withKept K)) <$> (liftM (unifSpec.query n) : ProbComp _) =
      (fun w : _ × G2St H => (w.1, w.2.withKept K)) <$>
        ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _))
    rw [Functor.map_map]
  · exact hash2_withKept H t x K

/-- **A public operation of the scheme on the oracles of G2b does not read what is kept of
round 1.** -/
theorem base2_run_withKept {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H)
    (K : Kept1 S) :
    (simulateQ (baseOf H (hash2 H false)) oa).run (x.withKept K) =
      (fun w : α × G2St H => (w.1, w.2.withKept K)) <$>
        (simulateQ (baseOf H (hash2 H false)) oa).run x :=
  (simulateQ_run_map_state (baseOf H (hash2 H false)) (baseOf H (hash2 H false))
    (fun y : G2St H => y.withKept K) (fun t s => (base2_withKept H t s K).symm) oa x).symm

/-- The write of the answer kept does not read what is kept of round 1. -/
theorem writeKept_withKept (t : S.ιRO) (x : G2St H) (K : Kept1 S) :
    writeKept H t (x.withKept K) = (writeKept H t x).withKept K := by
  unfold writeKept G2St.withKept
  dsimp only
  rcases h1 : x.st.tab t with _ | u <;> rcases h2 : x.pend t with _ | u' <;> rfl

variable {H}

/-- The marks do not read what is kept of round 1. -/
theorem hit_withKept (a : G2Aux H) (x y : G2St H) (K1 K2 : Kept1 S) :
    a.hit (x.withKept K1) (y.withKept K2) = a.hit x y := by
  have e : hitAt (x.withKept K1) (y.withKept K2) = hitAt x y := by
    funext o
    cases o <;> rfl
  unfold G2Aux.hit
  rw [e]

/-! ## What a signing query reads of what is kept -/

/-- What stands in the place of what is kept after a signing query, when `K` stood there
before: a query that starts an attempt keeps for its session what it keeps in every case, and
no query changes anything else. -/
def keptAfter (q : SignQuery S) (ans : Bool) (K : Kept1 S) (y : G2St H) : Kept1 S :=
  if (q.startsAttempt && ans) = true then Function.update K (qsid q) (y.kept (qsid q)) else K

/-- Whether a signing query reads what its session keeps: a `round2` on a session that waits,
and a `round3` on a session that has revealed. -/
def readsKept (q : SignQuery S) (x : G2St H) : Bool :=
  match q with
  | .round2 sid _ => isCommitted (x.st.sess sid)
  | .round3 sid _ => isRevealed (x.st.sess sid)
  | _ => false

variable (H)

/-- The first message of an attempt of G2b does not read what is kept, and keeps for its
session what it keeps in every case. -/
theorem openCmt_withKept (k : SimKey S) (sid : B32) (x : G2St H) (K : Kept1 S) :
    openCmt H false k sid (x.withKept K) =
      (fun r : B32 × G2St H => (r.1, r.2.withKept (Function.update K sid (r.2.kept sid)))) <$>
        openCmt H false k sid x := by
  rw [openCmt_false_eq, openCmt_false_eq]
  simp only [map_bind, map_pure]
  refine bind_congr fun m => bind_congr fun c => bind_congr fun r => ?_
  refine congrArg pure (Prod.ext rfl ?_)
  unfold G2St.withKept
  dsimp only
  rw [Function.update_self]
  rfl

/-- **A signing query of G2b on a state with what is kept replaced**: where the query does
not read what its session keeps, or what stands there is what the session keeps, the query
is the query on the state, with the same replaced afterwards. -/
theorem signB_withKept (p : S.Piece) (q : SignQuery S) (x : G2St H) (K : Kept1 S)
    (hread : readsKept q x = true → K (qsid q) = x.kept (qsid q)) :
    signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q (x.withKept K) =
      (fun r : (signSpec S).Range q × G2St H =>
        (r.1, r.2.withKept (keptAfter q (accepted q r.1) K r.2))) <$>
        signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q x := by
  cases q with
  | start sid msg ctx =>
    by_cases hc : ∃ k, x.st.key = some k ∧ x.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signWith_start_some _ _ _ p sid msg ctx (x.withKept K) k hk hs,
        signWith_start_some _ _ _ p sid msg ctx x k hk hs, openCmt_withKept, bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      rfl
    · rw [signWith_start_none _ _ _ p sid msg ctx (x.withKept K) hc,
        signWith_start_none _ _ _ p sid msg ctx x hc]
      exact (map_pure _ _).symm
  | next sid =>
    by_cases hc : ∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signWith_next_some _ _ _ p sid (x.withKept K) k ss hk hs hlt,
          signWith_next_some _ _ _ p sid x k ss hk hs hlt, openCmt_withKept, bind_map_left]
        erw [map_bind]
        refine bind_congr fun r => ?_
        erw [map_pure]
        rfl
      · rw [signWith_next_last _ _ _ p sid (x.withKept K) k ss hk hs hlt,
          signWith_next_last _ _ _ p sid x k ss hk hs hlt]
        exact (map_pure _ _).symm
    · rw [signWith_next_none _ _ _ p sid (x.withKept K) hc,
        signWith_next_none _ _ _ p sid x hc]
      exact (map_pure _ _).symm
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n c, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      have hK : K sid = x.kept sid :=
        hread (by change isCommitted (x.st.sess sid) = true; rw [hs]; rfl)
      have hrv : revealKept H k sid c (x.withKept K) =
          (fun r : Option ((Slot S → S.Rk) × B32) × G2St H => (r.1, r.2.withKept K)) <$>
            revealKept H k sid c x := by
        unfold revealKept
        change (match K sid with
          | some r1 => pure (some (r1.w, r1.cmt),
              writeKept H (H.cmtIn k.tr k.h r1.w) (x.withKept K))
          | none => pure (none, x.withKept K)) = _
        rw [hK]
        rcases x.kept sid with _ | r1
        · exact (map_pure _ _).symm
        · change pure (some (r1.w, r1.cmt), writeKept H (H.cmtIn k.tr k.h r1.w) (x.withKept K)) =
            _ <$> pure (some (r1.w, r1.cmt), writeKept H (H.cmtIn k.tr k.h r1.w) x)
          rw [map_pure, writeKept_withKept]
      rw [signWith_round2_some _ _ _ p sid cmt (x.withKept K) k msg ctx n c hk hs,
        signWith_round2_some _ _ _ p sid cmt x k msg ctx n c hk hs, hrv, bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | wc, y⟩
      · exact (map_pure _ _).symm
      · exact (map_pure _ _).symm
    · rw [signWith_round2_none _ _ _ p sid cmt (x.withKept K) hc,
        signWith_round2_none _ _ _ p sid cmt x hc]
      exact (map_pure _ _).symm
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
      have hK : K sid = x.kept sid :=
        hread (by change isRevealed (x.st.sess sid) = true; rw [hs]; rfl)
      rw [signWith_round3_some _ _ _ p sid w (x.withKept K) k msg ctx n cmts fd own z r1 hk hs
          (hK.trans hkp),
        signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 hk hs hkp,
        base2_run_withKept, bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      rfl
    · have hc' : ¬∃ k msg ctx n cmts fd own z r1, (x.withKept K).st.key = some k ∧
          (x.withKept K).st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧
          (x.withKept K).kept sid = some r1 := by
        rintro ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩
        have hs' : x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ := hs
        have hK : K sid = x.kept sid :=
          hread (by change isRevealed (x.st.sess sid) = true; rw [hs']; rfl)
        exact hc ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs', hK.symm.trans hkp⟩
      rw [signWith_round3_none _ _ _ p sid w (x.withKept K) hc',
        signWith_round3_none _ _ _ p sid w x hc]
      exact (map_pure _ _).symm
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [signWith_finish_some _ _ _ p sid zz (x.withKept K) k msg ctx n w zOwn hk hs,
        signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn hk hs, base2_run_withKept,
        bind_map_left]
      erw [map_bind]
      refine bind_congr fun r => ?_
      erw [map_pure]
      rfl
    · rw [signWith_finish_none _ _ _ p sid zz (x.withKept K) hc,
        signWith_finish_none _ _ _ p sid zz x hc]
      exact (map_pure _ _).symm

variable {H}

/-- What is beside the state after an attempt has started reads, of what is kept, what the
session of the attempt keeps afterwards. -/
theorem opened_withKept (a : G2Aux H) (x y : G2St H) (sid : B32) (K1 K2 : Kept1 S)
    (h : K2 sid = y.kept sid) :
    a.opened (x.withKept K1) (y.withKept K2) sid = a.opened x y sid := by
  have e1 : inpOf (x.withKept K1) (y.withKept K2) sid = inpOf x y sid := by
    unfold inpOf G2St.withKept
    dsimp only
    rw [h]
  have e2 : heldAt (x.withKept K1) = heldAt x := by
    funext o
    cases o <;> rfl
  unfold G2Aux.opened
  rw [e1, e2]

/-- **What is beside the state after a signing query does not read what is kept**, but for
what the session of an attempt that has started keeps. -/
theorem auxSign_withKept (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H)
    (K1 K2 : Kept1 S)
    (hk : (q.startsAttempt && ans) = true → K2 (qsid q) = y.kept (qsid q)) :
    auxSign q (x.withKept K1) ans (y.withKept K2) a = auxSign q x ans y a := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · rfl
    · exact opened_withKept a x y sid K1 K2 (hk rfl)
  | next sid =>
    cases ans
    · rfl
    · exact opened_withKept (a.leave x sid) x y sid K1 K2 (hk rfl)
  | round2 sid cmt => rfl
  | round3 sid w => exact hit_withKept a x y K1 K2
  | finish sid z => exact hit_withKept a x y K1 K2

/-! ## The state with what the attempt number `j` keeps forgotten -/

/-- Whether what a session keeps is forgotten: its current attempt is number `j`, and it
waits or is closed. -/
def forgot (j : ℕ) (att : B32 → ℕ) (sess : B32 → Option (SimSess S)) (sid : B32) : Bool :=
  decide (att sid = j) && isIdle (sess sid)

/-- What is kept, with nothing for the sessions whose current attempt is number `j` and that
wait or are closed. -/
def eraseOf (j : ℕ) (s : (SimTrack S × G2St H) × G2Aux H) : Kept1 S :=
  fun sid => if forgot j s.2.att s.1.2.st.sess sid = true then none else s.1.2.kept sid

/-- **The state with what the attempt number `j` keeps forgotten.** -/
def eraseSt (j : ℕ) (s : (SimTrack S × G2St H) × G2Aux H) :
    (SimTrack S × G2St H) × G2Aux H :=
  ((s.1.1, s.1.2.withKept (eraseOf j s)), s.2)

/-- The forgetting takes in any replacement of what is kept that agrees with it on the
sessions that are not forgotten. -/
theorem eraseSt_absorb (j : ℕ) (tr : SimTrack S) (y : G2St H) (a : G2Aux H) (K : Kept1 S)
    (h : ∀ sid, forgot j a.att y.st.sess sid = false → K sid = y.kept sid) :
    eraseSt j ((tr, y.withKept K), a) = eraseSt j ((tr, y), a) := by
  have e : eraseOf j ((tr, y.withKept K), a) = eraseOf j ((tr, y), a) := by
    funext sid
    change (if forgot j a.att y.st.sess sid = true then none else K sid) =
      (if forgot j a.att y.st.sess sid = true then none else y.kept sid)
    rcases hc : forgot j a.att y.st.sess sid with _ | _
    · exact h sid hc
    · rfl
  unfold eraseSt
  rw [e]
  rfl

/-- A program seen through two functions that agree on its possible outcomes. -/
theorem map_congr_supp {α β : Type} (mx : ProbComp α) (f g : α → β)
    (h : ∀ a ∈ support mx, f a = g a) : f <$> mx = g <$> mx := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact OracleComp.bind_congr_of_forall_mem_support mx fun a ha => congrArg pure (h a ha)

/-- A query that starts no attempt, or is not answered, leaves the numbers of the attempts of
the sessions as they were. -/
theorem auxSign_att (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H)
    (h : (q.startsAttempt && ans) = false) : (auxSign q x ans y a).att = a.att := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · rfl
    · cases h
  | next sid =>
    cases ans
    · exact (leave_frame a x sid).2.2.2
    · cases h
  | round2 sid cmt => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- Where a query starts no attempt, or is not answered, what stands in the place of what is
kept is what stood there. -/
theorem keptAfter_of_not (q : SignQuery S) (ans : Bool) (K : Kept1 S) (y : G2St H)
    (h : (q.startsAttempt && ans) = false) : keptAfter q ans K y = K := by
  unfold keptAfter
  rw [h]
  rfl

/-- What is forgotten of a session other than the one that is set does not change. -/
theorem forgot_setSess_of_ne (j : ℕ) (att : B32 → ℕ) (x : G2St H) (sid0 : B32)
    (v : Option (SimSess S)) (sid : B32) (hne : sid ≠ sid0) :
    forgot j att (x.setSess sid0 v).st.sess sid = forgot j att x.st.sess sid := by
  unfold forgot
  change (decide (att sid = j) && isIdle (Function.update x.st.sess sid0 v sid)) = _
  rw [Function.update_of_ne hne]

/-- **After a signing query away from the stop, what stands in the place of what is kept
agrees with what is kept on the sessions that are not forgotten**, when what stood there
before was what was kept with the forgotten sessions left out. -/
theorem keptAfter_forgot (j : ℕ) {q : SignQuery S} {x y : G2St H} {ans : Bool} {a : G2Aux H}
    (tr : SimTrack S) (hsh : StepShape q x ans y)
    (hns : ∀ sid cmt, q = .round2 sid cmt → isCommitted (x.st.sess sid) = true → a.att sid ≠ j)
    (sid : B32) (hf : forgot j (auxSign q x ans y a).att y.st.sess sid = false) :
    keptAfter q ans (eraseOf j ((tr, x), a)) y sid = y.kept sid := by
  -- the case in which nothing new is kept
  have keep : (q.startsAttempt && ans) = false → y.kept = x.kept →
      (forgot j a.att x.st.sess sid = true → forgot j a.att y.st.sess sid = true) →
      keptAfter q ans (eraseOf j ((tr, x), a)) y sid = y.kept sid := fun h1 h2 h3 => by
    rw [keptAfter_of_not q ans _ y h1, h2]
    rw [auxSign_att q x y ans a h1] at hf
    change (if forgot j a.att x.st.sess sid = true then none else x.kept sid) = x.kept sid
    rcases hc : forgot j a.att x.st.sess sid with _ | _
    · rfl
    · rw [h3 hc] at hf
      cases hf
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, -, -, rfl⟩ |
    ⟨sid0, ss, k, rfl, rfl, -, -, rfl⟩ | ⟨k, r1, v, ⟨sid0, cmt, rfl⟩, -, hcom, -, hv, rfl⟩ |
    ⟨r, v, hq, hn2, hr, hv, -, hidle, rfl⟩
  · exact keep (Bool.and_false _) rfl fun h => h
  · unfold keptAfter
    rw [hq, Bool.true_and, ite_eq_left rfl]
    rcases eq_or_ne sid (qsid q) with rfl | hne
    · rw [Function.update_self]
    · rw [Function.update_of_ne hne]
      change (if forgot j a.att x.st.sess sid = true then none else x.kept sid) =
        Function.update x.kept (qsid q) (some r1) sid
      rw [Function.update_of_ne hne]
      rcases hc : forgot j a.att x.st.sess sid with _ | _
      · rfl
      · exfalso
        have e : forgot j (auxSign q x true (({ x with
            kept := Function.update x.kept (qsid q) (some r1)
            pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
            bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess
              (qsid q) v) a).att (({ x with
            kept := Function.update x.kept (qsid q) (some r1)
            pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
            bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess
              (qsid q) v).st.sess sid = forgot j a.att x.st.sess sid := by
          rw [forgot_setSess_of_ne j _ _ (qsid q) v sid hne]
          unfold forgot
          have ea : (auxSign q x true (({ x with
              kept := Function.update x.kept (qsid q) (some r1)
              pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
              bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess
                (qsid q) v) a).att sid = a.att sid := by
            cases q with
            | start sid1 msg ctx => exact Function.update_of_ne hne _ _
            | next sid1 =>
              have hne' : sid ≠ sid1 := hne
              change Function.update (a.leave x sid1).att sid1 _ sid = a.att sid
              rw [Function.update_of_ne hne', (leave_frame a x sid1).2.2.2]
            | round2 sid1 cmt => cases hq
            | round3 sid1 w => cases hq
            | finish sid1 z => cases hq
          rw [ea]
        rw [e, hc] at hf
        cases hf
  · refine keep rfl rfl fun h => ?_
    rcases eq_or_ne sid sid0 with rfl | hne
    · unfold forgot at h ⊢
      change (decide (a.att sid = j) && isIdle (Function.update x.st.sess sid
        (some { ss with phase := SimPhase.closed }) sid)) = true
      rw [Function.update_self]
      rcases hd : decide (a.att sid = j) with _ | _
      · rw [hd] at h
        cases h
      · rfl
    · rw [forgot_setSess_of_ne j _ _ sid0 _ sid hne]
      exact h
  · obtain ⟨-, e2, -, -, e5⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) x
    refine keep rfl e2 fun h => ?_
    rcases eq_or_ne sid sid0 with rfl | hne
    · exfalso
      unfold forgot at h
      have hd : decide (a.att sid = j) = false := decide_eq_false (hns sid cmt rfl hcom)
      rw [hd] at h
      cases h
    · refine (forgot_setSess_of_ne j a.att (writeKept H (H.cmtIn k.tr k.h r1.w) x) sid0 v sid
        hne).trans ?_
      unfold forgot at h ⊢
      rw [e5]
      exact h
  · refine keep (by rw [hq]; rfl) hr.2.1 fun h => ?_
    rcases eq_or_ne sid (qsid q) with rfl | hne
    · exfalso
      unfold forgot at h
      rw [hidle, Bool.and_false] at h
      cases h
    · rw [forgot_setSess_of_ne j _ _ (qsid q) _ sid hne]
      unfold forgot at h ⊢
      rw [hr.2.2.2.1]
      exact h

variable (H)

/-- Away from the stop, a signing query that reads what its session keeps is made on a
session that is not forgotten. -/
theorem eraseOf_read (j : ℕ) (q : SignQuery S) (s : (SimTrack S × G2St H) × G2Aux H)
    (hst : ¬stopAt j (Sum.inr q) s = true) (h : readsKept q s.1.2 = true) :
    eraseOf j s (qsid q) = s.1.2.kept (qsid q) := by
  have hf : forgot j s.2.att s.1.2.st.sess (qsid q) = false := by
    cases q with
    | start sid msg ctx => cases h
    | next sid => cases h
    | finish sid z => cases h
    | round2 sid cmt =>
      have h' : isCommitted (s.1.2.st.sess sid) = true := h
      change (decide (s.2.att sid = j) && isIdle (s.1.2.st.sess sid)) = false
      rcases hd : decide (s.2.att sid = j) with _ | _
      · rfl
      · exfalso
        apply hst
        change (isCommitted (s.1.2.st.sess sid) && decide (s.2.att sid = j)) = true
        rw [h', hd]
        rfl
    | round3 sid w =>
      have h' : isRevealed (s.1.2.st.sess sid) = true := h
      change (decide (s.2.att sid = j) && isIdle (s.1.2.st.sess sid)) = false
      have hi : isIdle (s.1.2.st.sess sid) = false := by
        rcases hs : s.1.2.st.sess sid with _ | ⟨msg, ctx, n, c | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _⟩
        · rfl
        · rw [hs] at h'
          cases h'
        · rfl
        · rfl
        · rw [hs] at h'
          cases h'
      rw [hi, Bool.and_false]
  change (if forgot j s.2.att s.1.2.st.sess (qsid q) = true then none
    else s.1.2.kept (qsid q)) = _
  rw [hf]
  rfl

/-- **A step of G2b with its attempts counted, away from the stop and seen through the
forgetting, does not depend on what was forgotten before it.** -/
theorem implB_erase (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hst : ¬stopAt j t s = true) :
    (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
        (w.1, eraseSt j w.2)) <$> (implX H (fun _ => openCmt H false) p t).run (eraseSt j s) =
      (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
        (w.1, eraseSt j w.2)) <$> (implX H (fun _ => openCmt H false) p t).run s := by
  rcases t with t | q
  · rw [implX_run, implX_run, sim2_run_inl, sim2_run_inl]
    change _ <$> (_ <$> (_ <$> (baseOf H (hash2 H false) t).run
      (s.1.2.withKept (eraseOf j s)))) = _
    rw [base2_withKept]
    simp only [Functor.map_map]
    refine map_congr_supp _ _ _ fun c hc => ?_
    have hrel := base2_rel H t s.1.2 c hc
    refine Prod.ext rfl ?_
    change eraseSt j ((s.1.1, c.2.withKept (eraseOf j s)),
      s.2.hit (s.1.2.withKept (eraseOf j s)) (c.2.withKept (eraseOf j s))) =
        eraseSt j ((s.1.1, c.2), s.2.hit s.1.2 c.2)
    rw [hit_withKept]
    refine eraseSt_absorb j _ _ _ _ fun sid hf => ?_
    change forgot j s.2.att c.2.st.sess sid = false at hf
    rw [hrel.2.2.2.1] at hf
    change (if forgot j s.2.att s.1.2.st.sess sid = true then none else s.1.2.kept sid) =
      c.2.kept sid
    rw [hf, hrel.2.1]
    rfl
  · rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
    rw [show (eraseSt j s).1.2 = s.1.2.withKept (eraseOf j s) from rfl,
      signB_withKept H p q s.1.2 (eraseOf j s) (eraseOf_read H j q s hst)]
    simp only [Functor.map_map]
    refine map_congr_supp _ _ _ fun r hr => ?_
    have hsh := signW_cases H (openCmt H false) (opSpec_openCmt H s.2) p q s.1.2 r hr
    have hns : ∀ sid cmt, q = .round2 sid cmt → isCommitted (s.1.2.st.sess sid) = true →
        s.2.att sid ≠ j := fun sid cmt hq hcom hj => by
      subst hq
      apply hst
      change (isCommitted (s.1.2.st.sess sid) && decide (s.2.att sid = j)) = true
      rw [hcom, decide_eq_true hj]
      rfl
    refine Prod.ext rfl ?_
    change eraseSt j ((s.1.1.after q,
        ({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H).withKept
          (keptAfter q (accepted q r.1) (eraseOf j s) r.2)),
        auxSign q (s.1.2.withKept (eraseOf j s)) (accepted q r.1)
          (({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H).withKept
            (keptAfter q (accepted q r.1) (eraseOf j s) r.2)) s.2) =
      eraseSt j ((s.1.1.after q, ({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H)),
        auxSign q s.1.2 (accepted q r.1) ({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H) s.2)
    rw [keepFlag_eq s.1.2 r.2 hsh.mono, auxSign_withKept q s.1.2 r.2 (accepted q r.1) s.2 _ _
      (fun h => by
        unfold keptAfter
        rw [h, ite_eq_left rfl, Function.update_self])]
    exact eraseSt_absorb j _ _ _ _ (keptAfter_forgot j s.1.1 hsh hns)

/-! ## The step that starts the attempt number `j` -/

variable {H}

/-- The commitments of masks with the commitment of another mask in the first slot are the
commitments of the masks with that mask in the first slot. -/
theorem repl_commit (hK : 0 < S.slots) (rho : B32) (mu : S.Mask) (m : Slot S → S.Mask) :
    repl (S.commit rho mu) (fun s => S.commit rho (m s)) =
      fun s => S.commit rho (Function.update m ⟨0, hK⟩ mu s) := by
  funext s
  unfold repl
  by_cases h : s.val = 0
  · have e : s = ⟨0, hK⟩ := Fin.ext h
    subst e
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne fun e => h (by rw [e])]

variable (H)

/-- **The first message with the commitment of a fresh mask in the first slot, against the
first message of G2b**, for whatever follows and does not read the masks kept: the two have
the same probability, because to draw one mask again changes nothing. -/
theorem openV_resample (hK : 0 < S.slots) (k : SimKey S) (sid : B32) (x : G2St H)
    (Φ : B32 × G2St H → ProbComp Prop)
    (hΦ : ∀ (m m' : Slot S → S.Mask) (w : Slot S → S.Rk) (c : B32)
      (pv : S.roSpec.QueryCache) (b : Bool),
      prEvent (Φ (c, ({ x with
        kept := Function.update x.kept sid (some ⟨m, w, c⟩), pend := pv, bad := b } : G2St H))) =
      prEvent (Φ (c, ({ x with
        kept := Function.update x.kept sid (some ⟨m', w, c⟩), pend := pv, bad := b } : G2St H)))) :
    prEvent (openV H (S.commit k.rho <$> S.sampleMask) k sid x >>= Φ) =
      prEvent (openCmt H false k sid x >>= Φ) := by
  unfold openV
  rw [openCmt_false_eq]
  unfold openW
  simp only [bind_assoc, pure_bind, bind_map_left]
  rw [OracleComp.prEvent_bind_bind_swap]
  refine Eq.trans ?_ (finMapM_resample S.slots (fun _ => S.sampleMask) ⟨0, hK⟩ _).symm
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun m _ => ?_
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun mu _ => ?_
  rw [repl_commit hK k.rho mu m]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun r _ => ?_
  exact hΦ m (Function.update m ⟨0, hK⟩ mu) _ c _ _

variable {H}

/-- The number of the attempt of a session whose attempt has just started. -/
theorem opened_att (q : SignQuery S) (hq : q.startsAttempt = true) (x y : G2St H)
    (a : G2Aux H) : (auxSign q x true y a).att (qsid q) = a.n := by
  cases q with
  | start sid msg ctx => exact Function.update_self _ _ _
  | next sid =>
    change Function.update (a.leave x sid).att sid (a.leave x sid).n sid = a.n
    rw [Function.update_self, (leave_frame a x sid).1]
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid z => cases hq

/-- **After the attempt number `j` has started, the state with what that attempt keeps
forgotten does not depend on the masks kept.** -/
theorem opened_erase (j : ℕ) (q : SignQuery S) (hq : q.startsAttempt = true) (x : G2St H)
    (a : G2Aux H) (hn : a.n = j) (k : SimKey S) (hk : x.st.key = some k) (tr : SimTrack S)
    (m m' : Slot S → S.Mask) (w : Slot S → S.Rk) (c : B32) (pv : S.roSpec.QueryCache) (b : Bool)
    (v : Option (SimSess S)) (hv : isIdle v = true) :
    eraseSt j ((tr, ({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m, w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v),
      auxSign q x true (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m, w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v) a) =
    eraseSt j ((tr, ({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v),
      auxSign q x true (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v) a) := by
  have hi : ∀ mm : Slot S → S.Mask, inpOf x (({ x with
      kept := Function.update x.kept (qsid q) (some ⟨mm, w, c⟩), pend := pv, bad := b } :
        G2St H).setSess (qsid q) v) (qsid q) = some (H.cmtIn k.tr k.h w) := fun mm =>
    inpOf_eq x _ k (qsid q) ⟨mm, w, c⟩ hk
      (by change Function.update x.kept (qsid q) (some ⟨mm, w, c⟩) (qsid q) = _
          exact Function.update_self _ _ _)
  have ea : auxSign q x true (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m, w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v) a =
      auxSign q x true (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v) a := by
    cases q with
    | start sid msg ctx =>
      have h1 := hi m
      have h2 := hi m'
      change a.opened x _ sid = a.opened x _ sid
      unfold G2Aux.opened
      dsimp only [qsid] at h1 h2 ⊢
      rw [h1, h2]
    | next sid =>
      have h1 := hi m
      have h2 := hi m'
      change (a.leave x sid).opened x _ sid = (a.leave x sid).opened x _ sid
      unfold G2Aux.opened
      dsimp only [qsid] at h1 h2 ⊢
      rw [h1, h2]
    | round2 sid cmt => cases hq
    | round3 sid w0 => cases hq
    | finish sid z => cases hq
  rw [ea]
  have e2 : (({ x with
      kept := Function.update x.kept (qsid q) (some ⟨m, w, c⟩), pend := pv, bad := b } :
        G2St H).setSess (qsid q) v) =
      (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v).withKept
        (Function.update x.kept (qsid q) (some ⟨m, w, c⟩)) := rfl
  rw [e2]
  refine eraseSt_absorb j _ _ _ _ fun sid' hf => ?_
  rcases eq_or_ne sid' (qsid q) with rfl | hne
  · exfalso
    have ht : forgot j (auxSign q x true (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v) a).att (({ x with
        kept := Function.update x.kept (qsid q) (some ⟨m', w, c⟩), pend := pv, bad := b } :
          G2St H).setSess (qsid q) v).st.sess (qsid q) = true := by
      unfold forgot
      rw [opened_att q hq, hn]
      change (decide (j = j) && isIdle (Function.update x.st.sess (qsid q) v (qsid q))) = true
      rw [Function.update_self, hv, decide_eq_true rfl]
      rfl
    rw [ht] at hf
    cases hf
  · change Function.update x.kept (qsid q) (some ⟨m, w, c⟩) sid' =
      Function.update x.kept (qsid q) (some ⟨m', w, c⟩) sid'
    rw [Function.update_of_ne hne, Function.update_of_ne hne]

variable (H)

/-- **A query that starts the attempt number `j`, in the game with the commitment of a fresh
mask in the first slot and in G2b, seen through the forgetting.** -/
theorem implJ_opener_erase (hK : 0 < S.slots) (j : ℕ) (p : S.Piece) (q : SignQuery S)
    (hq : q.startsAttempt = true) (s : (SimTrack S × G2St H) × G2Aux H) (hn : s.2.n = j)
    (k : SimKey S) (hk : s.1.2.st.key = some k) (ans : B32 → (signSpec S).Range q)
    (hacc : ∀ c, accepted q (ans c) = true) (vf : B32 → Option (SimSess S))
    (hv : ∀ c, isIdle (vf c) = true)
    (hform : ∀ op, signWith (baseOf H (hash2 H false)) op (revealKept H) p q s.1.2 =
      op k (qsid q) s.1.2 >>= fun r => pure (ans r.1, r.2.setSess (qsid q) (vf r.1)))
    (K : (IdealSpec S).Range (Sum.inr q) × ((SimTrack S × G2St H) × G2Aux H) → ProbComp Prop) :
    prEvent ((implX H (opJ H j (S.commit k.rho <$> S.sampleMask)) p (Sum.inr q)).run s >>=
        fun w => K (w.1, eraseSt j w.2)) =
      prEvent ((implX H (fun _ => openCmt H false) p (Sum.inr q)).run s >>=
        fun w => K (w.1, eraseSt j w.2)) := by
  have e : ∀ (opA : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
      (op0 : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)), opA s.2 = op0 →
      ((implX H opA p (Sum.inr q)).run s >>= fun w => K (w.1, eraseSt j w.2)) =
        op0 k (qsid q) s.1.2 >>= fun r => K (ans r.1, eraseSt j ((s.1.1.after q,
          ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H)),
          auxSign q s.1.2 true
            ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H)
            s.2)) := fun opA op0 h => by
    rw [implX_run, sim2_run_inr, keepBad_run, h, hform]
    simp only [map_bind, bind_assoc, map_pure, pure_bind]
    refine bind_congr fun r => ?_
    change K (ans r.1, eraseSt j ((s.1.1.after q, _),
      auxSign q s.1.2 (accepted q (ans r.1)) _ s.2)) = _
    rw [hacc]
    rfl
  rw [e _ _ (opJ_eq H _ hn), e _ _ rfl]
  refine openV_resample H hK k (qsid q) s.1.2 _ fun m m' w c pv b => ?_
  exact congrArg (fun st => prEvent (K (ans c, st)))
    (opened_erase j q hq s.1.2 s.2 hn k hk (s.1.1.after q) m m' w c pv (s.1.2.bad || b)
      (vf c) (hv c))

/-- **A step of the game with the commitment of a fresh mask in the first slot of the attempt
number `j`, and the step of G2b, seen through the forgetting**: whatever follows has the same
probability, on the states in which the key the signer was told has the matrix seed of the
commitment. -/
theorem implJ_erase (hK : 0 < S.slots) (j : ℕ) (rho : B32) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (hkey : ∀ k, s.1.2.st.key = some k → k.rho = rho)
    (K : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) → ProbComp Prop) :
    prEvent ((implX H (opJ H j (S.commit rho <$> S.sampleMask)) p t).run s >>=
        fun w => K (w.1, eraseSt j w.2)) =
      prEvent ((implX H (fun _ => openCmt H false) p t).run s >>=
        fun w => K (w.1, eraseSt j w.2)) := by
  by_cases hn : s.2.n = j
  swap
  · rw [implX_run, implX_run, opJ_of_ne H _ hn]
  rcases t with t | q
  · rw [implX_run, implX_run, sim2_run_inl, sim2_run_inl]
  · cases q with
    | round2 sid cmt =>
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | round3 sid w =>
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | finish sid z =>
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | start sid msg ctx =>
      by_cases hc : ∃ k, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = none
      · obtain ⟨k, hk, hss⟩ := hc
        have hr := hkey k hk
        subst hr
        exact implJ_opener_erase H hK j p (SignQuery.start sid msg ctx) rfl s hn k hk
          (fun c => (some c : Option B32)) (fun _ => rfl)
          (fun c => some ⟨msg, ctx, 1, .committed c⟩) (fun _ => rfl)
          (fun op => signWith_start_some _ op _ p sid msg ctx s.1.2 k hk hss) K
      · rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
          signWith_start_none _ _ _ p sid msg ctx s.1.2 hc,
          signWith_start_none _ _ _ p sid msg ctx s.1.2 hc]
    | next sid =>
      by_cases hc : ∃ k ss, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = some ss
      · obtain ⟨k, ss, hk, hss⟩ := hc
        by_cases hlt : ss.attempt < S.maxAttempts
        · have hr := hkey k hk
          subst hr
          exact implJ_opener_erase H hK j p (SignQuery.next sid) rfl s hn k hk
            (fun c => (some c : Option B32)) (fun _ => rfl)
            (fun c => some { ss with attempt := ss.attempt + 1, phase := .committed c })
            (fun _ => rfl)
            (fun op => signWith_next_some _ op _ p sid s.1.2 k ss hk hss hlt) K
        · rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
            signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt,
            signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt]
      · rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
          signWith_next_none _ _ _ p sid s.1.2 hc, signWith_next_none _ _ _ p sid s.1.2 hc]

/-! ## The two games stopped -/

variable {H}

/-- Every shape of a signing query leaves the key the signer was told. -/
theorem StepShape.key {q : SignQuery S} {x y : G2St H} {ans : Bool} (h : StepShape q x ans y) :
    y.st.key = x.st.key := by
  rcases h with ⟨rfl, -, -, -⟩ | ⟨k, r1, u, v, -, -, -, -, -, rfl⟩ | ⟨sid, ss, k, -, -, -, -, rfl⟩ |
    ⟨k, r1, v, -, -, -, -, -, rfl⟩ | ⟨r, v, -, -, hr, -, -, -, rfl⟩
  · rfl
  · rfl
  · rfl
  · exact (writeKept_frame H _ x).2.2.2.1
  · exact hr.2.2.1

variable (H)

/-- A query of the adversary leaves the key the signer was told. -/
theorem implX_key (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : w.2.1.2.st.key = s.1.2.st.key := by
  obtain ⟨-, hsh⟩ := implX_cases H op hop p t s w hw
  rcases t with t | q
  · have hsh' : BaseRel s.1.2 w.2.1.2 := hsh
    exact hsh'.2.2.1
  · have hsh' : StepShape q s.1.2 (accepted q w.1) w.2.1.2 := hsh
    exact hsh'.key

variable {H}

/-- The rule for stopping does not read what is kept. -/
theorem stopAt_erase (j : ℕ) (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H) :
    stopAt j t s = stopAt j t (eraseSt j s) := by
  rcases t with t | q
  · rfl
  · cases q <;> rfl

variable (H)

/-- What the game stopped says does not read what is kept. -/
theorem stopEnd_erase (pk : S.PK) (j : ℕ)
    (z : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H)) :
    stopEnd H pk j (z.1, eraseSt j z.2) = stopEnd H pk j z := by
  rcases z with ⟨out | ⟨t, k⟩, s⟩
  · change ((simulateQ (baseOf H (hash2 H false))
        (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run (s.1.2.withKept (eraseOf j s)) >>=
        fun v => pure ((s.2.hit (s.1.2.withKept (eraseOf j s)) v.2).mark j)) =
      ((simulateQ (baseOf H (hash2 H false))
        (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>=
        fun v => pure ((s.2.hit s.1.2 v.2).mark j))
    rw [base2_run_withKept, bind_map_left]
    refine bind_congr fun v => ?_
    change pure ((s.2.hit (s.1.2.withKept (eraseOf j s)) (v.2.withKept (eraseOf j s))).mark j) = _
    rw [hit_withKept]
  · rfl

/-- **The game stopped in which the first slot of the attempt number `j` has the commitment
of a fresh mask, with another mask kept, says that the mark of `j` is set as often as the
game G2b with its attempts counted and stopped** (`Sim/Plan.md`, G2, (d3)). What the session
keeps for that slot is not read before the stop. It uses that there is a slot. -/
theorem stopFrom_opJ_eq (hK : 0 < S.slots) (j : ℕ) (A : IdealAdversary S) (rho : B32) :
    Pr{let b ← stopFrom H (opJ H j (S.commit rho <$> S.sampleMask)) j A rho}[b = true] =
      Pr{let b ← stopFrom H (fun _ => openCmt H false) j A rho}[b = true] := by
  unfold stopFrom
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind]
  -- the common game: G2b seen through the forgetting
  let core : QueryImpl (IdealSpec S) (StateT ((SimTrack S × G2St H) × G2Aux H) ProbComp) :=
    ⟨fun t κ => (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
      (w.1, eraseSt j w.2)) <$> (implX H (fun _ => openCmt H false) piece t).run κ⟩
  have hB : ∀ (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H),
      ¬stopAt j t s = true →
      ∀ K : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) → ProbComp Prop,
        prEvent ((implX H (fun _ => openCmt H false) piece t).run s >>= fun w =>
          K (w.1, eraseSt j w.2)) = prEvent ((core t).run (eraseSt j s) >>= K) :=
    fun t s hst K => by
      change _ = prEvent (((fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
        (w.1, eraseSt j w.2)) <$>
          (implX H (fun _ => openCmt H false) piece t).run (eraseSt j s)) >>= K)
      rw [implB_erase H j piece t s hst, bind_map_left]
  have hgoal : ∀ (impl : QueryImpl (IdealSpec S)
        (StateT ((SimTrack S × G2St H) × G2Aux H) ProbComp)) (pk : S.PK)
      (oa : OracleComp (IdealSpec S) (S.Msg × S.Ctx × S.Sig))
      (s0 : (SimTrack S × G2St H) × G2Aux H),
      prEvent (runUntil impl (stopAt j) oa s0 >>= fun y =>
        (fun b => b = true) <$> stopEnd H pk j y) =
      prEvent (runUntil impl (stopAt j) oa s0 >>= fun y =>
        (fun y' : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) ×
            ((SimTrack S × G2St H) × G2Aux H) =>
          (fun b => b = true) <$> stopEnd H pk j y') (y.1, eraseSt j y.2)) :=
    fun impl pk oa s0 => OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => by
      change _ = prEvent ((fun b => b = true) <$> stopEnd H pk j (y.1, eraseSt j y.2))
      rw [stopEnd_erase]
  refine ((hgoal _ _ _ _).trans ?_).trans (hgoal _ _ _ _).symm
  refine Eq.trans (runUntil_proj_pr (implX H (opJ H j (S.commit rho <$> S.sampleMask)) piece)
    core (eraseSt j) (stopAt j) (stopAt j)
    (fun s => ∀ k, s.1.2.st.key = some k → k.rho = rho)
    (fun t s _ => stopAt_erase j t s)
    (fun t s hs hst K => (implJ_erase H hK j rho piece t s hs K).trans (hB t s hst K))
    (fun t s hs _ w hw k hk => hs k (by
      rw [← implX_key H _ (opSpec_opJ H j _) piece t s w hw]
      exact hk))
    _ _ (fun k hk => by cases hk; rfl)
    (fun y' => (fun b => b = true) <$>
      stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y'))
    (runUntil_proj_pr (implX H (fun _ => openCmt H false) piece) core (eraseSt j) (stopAt j)
      (stopAt j) (fun _ => True) (fun t s _ => stopAt_erase j t s)
      (fun t s _ hst K => hB t s hst K) (fun _ _ _ _ _ _ => trivial) _ _ trivial
      (fun y' => (fun b => b = true) <$>
        stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y')).symm

end Group101Proof
