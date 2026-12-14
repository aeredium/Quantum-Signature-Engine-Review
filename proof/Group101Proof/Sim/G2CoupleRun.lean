import Group101Proof.Sim.G2Couple

/-!
# Every step keeps the relation of the two games, and the two games stopped

`Sim/Plan.md`, section 5, game G2, goal (d4), sub-goal (i), the application. The game with a
vector `v` in the first slot of the attempt number `j` and the game in which that attempt
keeps no answer (`Sim/G2NoAns.lean`) are compared step by step with the relation and the bad
state of `Sim/G2Couple.lean`:

* `forgot_before`, `forgot_of_reads`: which sessions a step reads, and which it leaves;
* `relA_after_sign`, `relA_after_hit`: the relation after a signing query and after a hash
  query, from what the two queries did alike, unless the second game is in a bad state;
* `stepA_rel`: a step after the attempt number `j` has started;
* `implX_opener_run`, `openJ_rel`: the step that starts the attempt number `j`;
* `stepJ_rel`: every step away from the stop;
* `stopFrom_le_stopN`: the game with `v`, stopped at the `round2` of the attempt number `j`,
  says that the mark of `j` is set at most as often as the second game stopped ends in a
  state that is bad for `v`.

No hypothesis on the scheme is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- A session that waits is one of those of which nothing is read. -/
theorem isIdle_of_committed (v : Option (SimSess S)) (h : isCommitted v = true) :
    isIdle v = true := by
  obtain ⟨msg, ctx, n, c, rfl⟩ := (isCommitted_iff v).mp h
  rfl

/-- **A session that is not forgotten after a step was not forgotten before it**, unless the
step started an attempt on it. -/
theorem forgot_before (j : ℕ) {q : SignQuery S} {x y : G2St H} {ans : Bool} {a : G2Aux H}
    (hsh : StepShape q x ans y)
    (hns : ∀ sid cmt, q = .round2 sid cmt → isCommitted (x.st.sess sid) = true → a.att sid ≠ j)
    (sid : B32) (hf : forgot j (auxSign q x ans y a).att y.st.sess sid = false)
    (hcase : sid ≠ qsid q ∨ (q.startsAttempt && ans) = false) :
    forgot j a.att x.st.sess sid = false := by
  rw [auxSign_att_eq] at hf
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, -, -, rfl⟩ |
    ⟨sid0, ss, k, rfl, rfl, -, -, rfl⟩ | ⟨k, r1, v, ⟨sid0, cmt, rfl⟩, -, hcom, -, hv, rfl⟩ |
    ⟨r, v, hq, hn2, hr, hv, -, hidle, rfl⟩
  · rw [Bool.and_false, ite_eq_right Bool.false_ne_true] at hf
    exact hf
  · rw [hq] at hf hcase
    rcases hcase with hne | h
    swap
    · cases h
    change forgot j (Function.update a.att (qsid q) a.n) _ sid = false at hf
    unfold forgot at hf ⊢
    rw [Function.update_of_ne hne] at hf
    change (decide (a.att sid = j) && isIdle (Function.update x.st.sess (qsid q) v sid)) = false
      at hf
    rw [Function.update_of_ne hne] at hf
    exact hf
  · rw [Bool.and_false, ite_eq_right Bool.false_ne_true] at hf
    unfold forgot at hf ⊢
    change (decide (a.att sid = j) && isIdle (Function.update x.st.sess sid0
      (some { ss with phase := SimPhase.closed }) sid)) = false at hf
    rcases eq_or_ne sid sid0 with rfl | hne
    · rw [Function.update_self] at hf
      change (decide (a.att sid = j) && true) = false at hf
      rw [Bool.and_true] at hf
      rw [hf]
      rfl
    · rw [Function.update_of_ne hne] at hf
      exact hf
  · change forgot j a.att _ sid = false at hf
    unfold forgot at hf ⊢
    rcases eq_or_ne sid sid0 with rfl | hne
    · rw [decide_eq_false (hns sid cmt rfl hcom)]
      rfl
    · change (decide (a.att sid = j) && isIdle (Function.update
        (writeKept H (H.cmtIn k.tr k.h r1.w) x).st.sess sid0 v sid)) = false at hf
      rw [Function.update_of_ne hne, (writeKept_frame H (H.cmtIn k.tr k.h r1.w) x).2.2.2.2] at hf
      exact hf
  · rw [hq] at hf
    change forgot j a.att _ sid = false at hf
    unfold forgot at hf ⊢
    rcases eq_or_ne sid (qsid q) with rfl | hne
    · rw [hidle, Bool.and_false]
    · change (decide (a.att sid = j) && isIdle (Function.update r.st.sess (qsid q) v sid)) = false
        at hf
      rw [Function.update_of_ne hne, hr.2.2.2.1] at hf
      exact hf

/-- Away from the stop, a signing query that reads what its session keeps is made on a
session that is not forgotten. -/
theorem forgot_of_reads (j : ℕ) (q : SignQuery S) (s : (SimTrack S × G2St H) × G2Aux H)
    (hst : ¬stopAt j (Sum.inr q) s = true) (h : readsKept q s.1.2 = true) :
    forgot j s.2.att s.1.2.st.sess (qsid q) = false := by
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

variable (H)

/-- **The relation after a signing query**, from what the two queries did alike, unless the
second game is then in a bad state. -/
theorem relA_after_sign (v : S.Rk) (j : ℕ) (q : SignQuery S) (tr tr' : SimTrack S)
    (y x y' x' : G2St H) (b a : G2Aux H) (ans : Bool) (hj : j < b.n)
    (hpre : RelA H v j ((tr, y), b) ((tr, x), a))
    (hns : ∀ sid cmt, q = .round2 sid cmt → isCommitted (y.st.sess sid) = true → b.att sid ≠ j)
    (hsh : StepShape q y ans y') (hst' : y'.st = x'.st)
    (hpend : ∀ t, y'.pend t = x'.pend t ∨ (y'.pend t = y.pend t ∧ x'.pend t = x.pend t))
    (hk1 : (q.startsAttempt && ans) = true → y'.kept (qsid q) = x'.kept (qsid q))
    (hk2 : ∀ sid, (sid ≠ qsid q ∨ (q.startsAttempt && ans) = false) →
      y'.kept sid = y.kept sid ∧ x'.kept sid = x.kept sid)
    (hnb : ¬BadJ H v j y' (auxSign q y ans y' b)) :
    RelA H v j ((tr', y'), auxSign q y ans y' b) ((tr', x'), auxSign q x ans x' a) := by
  obtain ⟨-, hst, hn, hatt, hkept, t, htv, hinp, hmark, hpd⟩ := hpre
  have hn' : b.n = a.n := hn
  have hatt' : b.att = a.att := hatt
  have hja : j < a.n := by rw [← hn']; exact hj
  have hinp' : a.inp j = some t := hinp
  have hmark' : a.mark j = false := hmark
  have htv' : tvOf H v j (auxSign q y ans y' b) = some t := by
    unfold tvOf
    rw [auxSign_inp_of_lt q y y' ans b j hj]
    exact htv
  refine ⟨rfl, hst', ?_, ?_, ?_, t, htv', ?_, ?_, ?_⟩
  · change (auxSign q y ans y' b).n = (auxSign q x ans x' a).n
    rw [auxSign_n, auxSign_n, hn']
  · change (auxSign q y ans y' b).att = (auxSign q x ans x' a).att
    rw [auxSign_att_eq, auxSign_att_eq, hatt', hn']
  · intro sid hf
    change forgot j (auxSign q y ans y' b).att y'.st.sess sid = false at hf
    change y'.kept sid = x'.kept sid
    by_cases hopen : sid = qsid q ∧ (q.startsAttempt && ans) = true
    · rw [hopen.1]
      exact hk1 hopen.2
    · have hcase : sid ≠ qsid q ∨ (q.startsAttempt && ans) = false := by
        by_cases h1 : sid = qsid q
        · exact Or.inr (Bool.eq_false_iff.mpr fun h2 => hopen ⟨h1, h2⟩)
        · exact Or.inl h1
      obtain ⟨e1, e2⟩ := hk2 sid hcase
      rw [e1, e2]
      exact hkept sid (forgot_before j hsh hns sid hf hcase)
  · change (auxSign q x ans x' a).inp j = some t
    rw [auxSign_inp_of_lt q x x' ans a j hja]
    exact hinp'
  · change (auxSign q x ans x' a).mark j = false
    rcases hm : (auxSign q x ans x' a).mark j with _ | _
    · rfl
    · exfalso
      rcases auxSign_mark_of_lt q x x' ans a j hja hm with h1 | h2
      · rw [hmark'] at h1
        cases h1
      · rw [hinp'] at h2
        have h3 : (x'.st.tab t).isSome = true := by
          change ((x.st.tab t).isNone && (x.pend t).isSome && (x'.st.tab t).isSome) = true at h2
          exact (Bool.and_eq_true_iff.mp h2).2
        refine hnb ⟨lt_of_lt_of_le hj (auxSign_n_ge q y y' ans b), t, htv',
          Or.inr (Or.inl ?_)⟩
        rw [hst']
        exact h3
  · intro t' ht'
    change y'.pend t' = x'.pend t'
    rcases hpend t' with e | ⟨e1, e2⟩
    · exact e
    · rw [e1, e2]
      exact hpd t' ht'

/-- **The relation after a step that asks the hash functions**, unless the second game is
then in a bad state. -/
theorem relA_after_hit (v : S.Rk) (j : ℕ) (tr : SimTrack S) (y x y' x' : G2St H)
    (b a : G2Aux H) (hj : j < b.n) (hpre : RelA H v j ((tr, y), b) ((tr, x), a))
    (hbr : BaseRel y y') (hR : RelBase y x y' x') (hnb : ¬BadJ H v j y' (b.hit y y')) :
    RelA H v j ((tr, y'), b.hit y y') ((tr, x'), a.hit x x') := by
  obtain ⟨-, hst, hn, hatt, hkept, t, htv, hinp, hmark, hpd⟩ := hpre
  have hinp' : a.inp j = some t := hinp
  have hmark' : a.mark j = false := hmark
  refine ⟨rfl, hR.1, hn, hatt, ?_, t, htv, hinp, ?_, ?_⟩
  · intro sid hf
    change forgot j b.att y'.st.sess sid = false at hf
    change y'.kept sid = x'.kept sid
    rw [hbr.2.2.2.1] at hf
    rw [hR.2.2.2.1, hR.2.2.2.2]
    exact hkept sid hf
  · change (a.mark j || hitAt x x' (a.inp j)) = false
    rw [hmark', hinp', Bool.false_or]
    rcases hm : hitAt x x' (some t) with _ | _
    · rfl
    · exfalso
      have h3 : (x'.st.tab t).isSome = true := by
        change ((x.st.tab t).isNone && (x.pend t).isSome && (x'.st.tab t).isSome) = true at hm
        exact (Bool.and_eq_true_iff.mp hm).2
      refine hnb ⟨hj, t, htv, Or.inr (Or.inl ?_)⟩
      rw [hR.1]
      exact h3
  · intro t' ht'
    change y'.pend t' = x'.pend t'
    rw [hR.2.1, hR.2.2.1]
    exact hpd t' ht'

/-- **A step of G2b after the attempt number `j` has started**, from a state of the second
game and a related state of the game with `v`, away from the stop: the two steps compare. -/
theorem stepA_rel (v : S.Rk) (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (sN sX : (SimTrack S × G2St H) × G2Aux H) (hj : j < sN.2.n)
    (hI : InvN j sN.1.2 sN.2) (hnb0 : ¬BadJ H v j sN.1.2 sN.2) (hR : RelA H v j sN sX)
    (hst : ¬stopAt j t sN = true) :
    RelLe (RelJ H v j) (fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
      ((implX H (fun _ => openCmt H false) p t).run sN)
      ((implX H (fun _ => openCmt H false) p t).run sX) := by
  obtain ⟨⟨trN, y⟩, b⟩ := sN
  obtain ⟨⟨trX, x⟩, a⟩ := sX
  have htr : trN = trX := hR.1
  subst htr
  have hstq : y.st = x.st := hR.2.1
  rcases t with t | q
  · rw [implX_run, implX_run, sim2_run_inl, sim2_run_inl, Functor.map_map, Functor.map_map]
    refine RelLe.map (base_par_step H y x t y x ⟨hstq, rfl, rfl, rfl, rfl⟩) _ _
      (fun _ h => h.elim) fun a' s1 t1 hm _ hRb => ⟨rfl, fun hnb => ?_⟩
    exact ⟨fun hlt => absurd hj hlt, fun _ =>
      relA_after_hit H v j trN y x s1 t1 b a hj hR (base2_rel H t y (a', s1) hm) hRb hnb⟩
  · have hns : ∀ sid cmt, q = .round2 sid cmt → isCommitted (y.st.sess sid) = true →
        b.att sid ≠ j := fun sid cmt hq hcom hjj => by
      subst hq
      apply hst
      change (isCommitted (y.st.sess sid) && decide (b.att sid = j)) = true
      rw [hcom, decide_eq_true hjj]
      rfl
    have hpar := sign_par H p q y x hstq
      (fun hr => hR.2.2.2.2.1 (qsid q) (forgot_of_reads j q ((trN, y), b) hst hr))
      (fun k r1 hk hcom hkp hq2 => by
        obtain ⟨sid, cmt, rfl⟩ := hq2
        obtain ⟨t0, htv, -, -, hpd⟩ := hR.2.2.2.2.2
        refine hpd _ fun he => hnb0 ?_
        obtain ⟨hlt, k', r1', f1, f2, f3, -⟩ := hI.1 sid hcom (hns sid cmt rfl hcom)
        change y.st.key = some k' at f1
        change y.kept sid = some r1' at f2
        rw [hk] at f1
        cases f1
        change y.kept sid = some r1 at hkp
        rw [hkp] at f2
        cases f2
        exact ⟨hj, t0, htv, Or.inr (Or.inr ⟨b.att sid, hlt, hns sid cmt rfl hcom,
          by rw [← he]; exact f3⟩)⟩)
    rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
    simp only [Functor.map_map]
    have hmap := RelLe.map (R' := RelJ H v j)
      (bad' := fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2) hpar
      (fun z : (signSpec S).Range q × ((signSpec S).Range q × G2St H) =>
        (z.2.1, ((trN.after q, ({ z.2.2 with bad := y.bad || z.2.2.bad } : G2St H)),
          auxSign q y (accepted q z.2.1) ({ z.2.2 with bad := y.bad || z.2.2.bad } : G2St H) b)))
      (fun z : (signSpec S).Range q × ((signSpec S).Range q × G2St H) =>
        (z.2.1, ((trN.after q, ({ z.2.2 with bad := x.bad || z.2.2.bad } : G2St H)),
          auxSign q x (accepted q z.2.1) ({ z.2.2 with bad := x.bad || z.2.2.bad } : G2St H) a)))
      (fun _ h => h.elim) (fun a' s1 t1 hm _ hRp => by
        rw [support_map] at hm
        obtain ⟨r, hr, he⟩ := hm
        obtain ⟨-, rfl⟩ := Prod.mk.inj he
        obtain ⟨e1, hst', hpend, hk1, hk2⟩ := hRp
        refine ⟨e1, fun hnb => ⟨fun hlt => absurd (lt_of_lt_of_le hj
          (auxSign_n_ge q y _ _ b)) hlt, fun _ => ?_⟩⟩
        have hsh := signW_cases H (openCmt H false) (opSpec_openCmt H b) p q y r hr
        have h := relA_after_sign H v j q trN (trN.after q) y x r.2 t1.2 b a (accepted q r.1) hj
          hR hns hsh hst' hpend hk1 hk2 (fun hb => hnb (by
            change BadJ H v j r.2 (auxSign q y (accepted q r.1)
              ({ r.2 with bad := y.bad || r.2.bad } : G2St H) b)
            rw [auxSign_bad q y r.2]
            exact hb))
        change RelA H v j ((trN.after q, r.2), auxSign q y (accepted q r.1)
            ({ r.2 with bad := y.bad || r.2.bad } : G2St H) b)
          ((trN.after q, t1.2), auxSign q x (accepted q t1.1)
            ({ t1.2 with bad := x.bad || t1.2.bad } : G2St H) a)
        rw [auxSign_bad q y r.2, auxSign_bad q x t1.2, ← e1]
        exact h)
    rw [Functor.map_map, Functor.map_map] at hmap
    exact hmap

/-! ## The step that starts the attempt number `j` -/

variable {H}

/-- The input recorded for an attempt that has just started. -/
theorem opened_inp (q : SignQuery S) (hq : q.startsAttempt = true) (x y : G2St H)
    (a : G2Aux H) : (auxSign q x true y a).inp a.n = inpOf x y (qsid q) := by
  cases q with
  | start sid msg ctx => exact Function.update_self _ _ _
  | next sid =>
    change Function.update (a.leave x sid).inp (a.leave x sid).n _ a.n = _
    rw [(leave_frame a x sid).1, Function.update_self]
    rfl
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid z => cases hq

/-- The mark of an attempt that has just started. -/
theorem opened_mark (q : SignQuery S) (hq : q.startsAttempt = true) (x y : G2St H)
    (a : G2Aux H) : (auxSign q x true y a).mark a.n = heldAt x (inpOf x y (qsid q)) := by
  cases q with
  | start sid msg ctx => exact Function.update_self _ _ _
  | next sid =>
    change Function.update (a.leave x sid).mark (a.leave x sid).n _ a.n = _
    rw [(leave_frame a x sid).1, Function.update_self]
    rfl
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid z => cases hq

variable (H)

/-- **A signing query that starts an attempt, written out**: the first message, then the
record, the session, the flag and what is beside the state. -/
theorem implX_opener_run (opA : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (op0 : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) (p : S.Piece) (q : SignQuery S)
    (s : (SimTrack S × G2St H) × G2Aux H) (h : opA s.2 = op0) (k : SimKey S)
    (ans : B32 → (signSpec S).Range q) (hacc : ∀ c, accepted q (ans c) = true)
    (vf : B32 → Option (SimSess S))
    (hform : ∀ op, signWith (baseOf H (hash2 H false)) op (revealKept H) p q s.1.2 =
      op k (qsid q) s.1.2 >>= fun r => pure (ans r.1, r.2.setSess (qsid q) (vf r.1))) :
    (implX H opA p (Sum.inr q)).run s =
      op0 k (qsid q) s.1.2 >>= fun r =>
        (pure (ans r.1, ((s.1.1.after q,
          ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H)),
          auxSign q s.1.2 true
            ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H) s.2)) :
          ProbComp ((IdealSpec S).Range (Sum.inr q) × ((SimTrack S × G2St H) × G2Aux H))) := by
  rw [implX_run, sim2_run_inr, keepBad_run, h, hform]
  simp only [map_bind, map_pure]
  refine bind_congr fun r => ?_
  change pure (ans r.1, (_, auxSign q s.1.2 (accepted q (ans r.1)) _ s.2)) = _
  rw [hacc]
  rfl

/-- **The relation after the attempt number `j` has started**, unless the second game is then
in a bad state: the game with `v` keeps an answer at the input made of `v`, which the table
and the answers kept did not hold. -/
theorem openJ_after (v : S.Rk) (q : SignQuery S) (hq : q.startsAttempt = true)
    (s : (SimTrack S × G2St H) × G2Aux H) (hI : InvN s.2.n s.1.2 s.2) (k : SimKey S)
    (hk : s.1.2.st.key = some k) (m : Slot S → S.Mask) (c : B32) (vv : Option (SimSess S))
    (hv : isCommitted vv = true) (tr' : SimTrack S) (yZ yX' yNs yXs : G2St H)
    (u : S.roSpec.Range (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl))))
    (hZ : yZ.kept (qsid q) = some ⟨m, fun sl => S.commit k.rho (m sl), c⟩)
    (hX' : yX'.kept (qsid q) = some ⟨m, repl v fun sl => S.commit k.rho (m sl), c⟩)
    (hNst : yNs.st = (s.1.2.setSess (qsid q) vv).st)
    (hNk : yNs.kept = Function.update s.1.2.kept (qsid q)
      (some ⟨m, fun sl => S.commit k.rho (m sl), c⟩))
    (hNp : yNs.pend = s.1.2.pend) (hXst : yXs.st = (s.1.2.setSess (qsid q) vv).st)
    (hXk : yXs.kept = Function.update s.1.2.kept (qsid q)
      (some ⟨m, repl v fun sl => S.commit k.rho (m sl), c⟩))
    (hXp : yXs.pend = s.1.2.pend.cacheQuery
      (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl))) u)
    (hnb : ¬BadJ H v s.2.n yNs (auxSign q s.1.2 true yZ s.2)) :
    RelA H v s.2.n ((tr', yNs), auxSign q s.1.2 true yZ s.2)
      ((tr', yXs), auxSign q s.1.2 true yX' s.2) := by
  have hiN : (auxSign q s.1.2 true yZ s.2).inp s.2.n =
      some (H.cmtIn k.tr k.h fun sl => S.commit k.rho (m sl)) := by
    rw [opened_inp q hq]
    exact inpOf_eq s.1.2 yZ k (qsid q) _ hk hZ
  have hiX : (auxSign q s.1.2 true yX' s.2).inp s.2.n =
      some (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl))) := by
    rw [opened_inp q hq]
    exact inpOf_eq s.1.2 yX' k (qsid q) _ hk hX'
  have htv : tvOf H v s.2.n (auxSign q s.1.2 true yZ s.2) =
      some (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl))) := by
    unfold tvOf
    rw [hiN]
    change (H.cmtOf (H.cmtIn k.tr k.h fun sl => S.commit k.rho (m sl))).map _ = _
    rw [H.cmtOf_cmtIn]
    rfl
  have hlt : s.2.n < (auxSign q s.1.2 true yZ s.2).n := by
    rw [auxSign_n, hq]
    exact Nat.lt_succ_self _
  refine ⟨rfl, hNst.trans hXst.symm, ?_, ?_, ?_, _, htv, hiX, ?_, ?_⟩
  · change (auxSign q s.1.2 true yZ s.2).n = (auxSign q s.1.2 true yX' s.2).n
    rw [auxSign_n, auxSign_n]
  · change (auxSign q s.1.2 true yZ s.2).att = (auxSign q s.1.2 true yX' s.2).att
    rw [auxSign_att_eq, auxSign_att_eq]
  · intro sid hf
    change forgot s.2.n (auxSign q s.1.2 true yZ s.2).att yNs.st.sess sid = false at hf
    change yNs.kept sid = yXs.kept sid
    rw [hNk, hXk]
    rcases eq_or_ne sid (qsid q) with rfl | hne
    · exfalso
      unfold forgot at hf
      rw [opened_att q hq, hNst] at hf
      change (decide (s.2.n = s.2.n) && isIdle (Function.update s.1.2.st.sess (qsid q) vv
        (qsid q))) = false at hf
      rw [Function.update_self, isIdle_of_committed vv hv, decide_eq_true rfl] at hf
      cases hf
    · rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · change (auxSign q s.1.2 true yX' s.2).mark s.2.n = false
    rw [opened_mark q hq, inpOf_eq s.1.2 yX' k (qsid q) _ hk hX']
    change (tabL s.1.2 (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl)))).isSome = false
    rcases hh : (tabL s.1.2 (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl)))).isSome
      with _ | _
    · rfl
    · exfalso
      refine hnb ⟨hlt, _, htv, ?_⟩
      rcases hc : s.1.2.st.tab (H.cmtIn k.tr k.h (repl v fun sl => S.commit k.rho (m sl)))
        with _ | u0
      · rw [tabL_eq, joinT_none _ _ _ hc] at hh
        obtain ⟨i, hi, hij, e⟩ := hI.2.2.1 _ hh
        exact Or.inr (Or.inr ⟨i, lt_of_lt_of_le hi (auxSign_n_ge q _ _ _ _), hij,
          by rw [auxSign_inp_of_lt q _ _ _ _ i hi]; exact e⟩)
      · refine Or.inr (Or.inl ?_)
        rw [hNst]
        change (s.1.2.st.tab _).isSome = true
        rw [hc]
        rfl
  · intro t' ht'
    change yNs.pend t' = yXs.pend t'
    rw [hNp, hXp, QueryCache.cacheQuery_of_ne _ _ ht']

/-- **The step that starts the attempt number `j`**, in the second game and in the game with
`v`, from one state: the same draws, and the two states are related unless the second game is
in a bad state. -/
theorem openJ_rel (v : S.Rk) (j : ℕ) (p : S.Piece) (q : SignQuery S)
    (hq : q.startsAttempt = true) (s : (SimTrack S × G2St H) × G2Aux H) (hn : s.2.n = j)
    (hI : InvN j s.1.2 s.2) (k : SimKey S) (hk : s.1.2.st.key = some k)
    (ans : B32 → (signSpec S).Range q) (hacc : ∀ c, accepted q (ans c) = true)
    (vf : B32 → Option (SimSess S)) (hv : ∀ c, isCommitted (vf c) = true)
    (hform : ∀ op, signWith (baseOf H (hash2 H false)) op (revealKept H) p q s.1.2 =
      op k (qsid q) s.1.2 >>= fun r => pure (ans r.1, r.2.setSess (qsid q) (vf r.1))) :
    RelLe (RelJ H v j) (fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
      ((implN H j p (Sum.inr q)).run s)
      ((implX H (opJ H j (pure v)) p (Sum.inr q)).run s) := by
  subst hn
  have hN : (implN H s.2.n p (Sum.inr q)).run s =
      openCmt H false k (qsid q) s.1.2 >>= fun r =>
        (pure (ans r.1, unKeep H s ((s.1.1.after q,
          ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H)),
          auxSign q s.1.2 true
            ({ r.2.setSess (qsid q) (vf r.1) with bad := s.1.2.bad || r.2.bad } : G2St H) s.2)) :
          ProbComp ((IdealSpec S).Range (Sum.inr q) × ((SimTrack S × G2St H) × G2Aux H))) := by
    rw [implN_run, implX_opener_run H _ _ p q s rfl k ans hacc vf hform, map_bind]
    refine bind_congr fun r => ?_
    rw [map_pure]
    exact congrArg pure (ite_eq_left ⟨rfl, by
      change (auxSign q s.1.2 true _ s.2).n = s.2.n + 1
      rw [auxSign_n, hq]
      rfl⟩)
  rw [hN, implX_opener_run H _ _ p q s (opJ_eq H _ rfl) k ans hacc vf hform, openCmt_false_eq]
  unfold openV openW
  simp only [bind_assoc, pure_bind]
  refine RelLe.bind_same _ fun m _ => RelLe.bind_same _ fun c _ => RelLe.bind_same _ fun r _ =>
    RelLe.pure _ _ _ fun hnb => ⟨fun hlt => absurd ?_ hlt, fun _ => ?_⟩
  · change s.2.n < (auxSign q s.1.2 true _ s.2).n
    rw [auxSign_n, hq]
    exact Nat.lt_succ_self _
  · exact openJ_after H v q hq s hI k hk m c (vf c) (hv c) (s.1.1.after q) _ _ _ _ _
      (Function.update_self _ _ _) (Function.update_self _ _ _) rfl rfl rfl rfl rfl rfl hnb

/-! ## Every step away from the stop -/

/-- A step that is the step of G2b in both games and starts no attempt beyond number `j`. -/
theorem same_rel (v : S.Rk) (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (hX : (implX H (opJ H j (pure v)) p t).run s =
      (implX H (fun _ => openCmt H false) p t).run s)
    (hle : ∀ w ∈ support ((implX H (fun _ => openCmt H false) p t).run s), w.2.2.n ≤ j) :
    RelLe (RelJ H v j) (fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
      ((implN H j p t).run s) ((implX H (opJ H j (pure v)) p t).run s) := by
  have hN : (implN H j p t).run s = (implX H (fun _ => openCmt H false) p t).run s := by
    rw [implN_run]
    refine (map_congr_supp _ _ id fun w hw => ite_eq_right fun h => ?_).trans (id_map _)
    have h1 := hle w hw
    have h2 := h.2
    omega
  rw [hN, hX]
  exact RelLe.same _ fun z hz _ => RelJ.same H v j z.2 (hle z hz)

/-- A signing query that is refused, or closes a session, starts no attempt. -/
theorem implX_pure_n (p : S.Piece) (q : SignQuery S) (s : (SimTrack S × G2St H) × G2Aux H)
    (a : (signSpec S).Range q) (y : G2St H) (ha : accepted q a = false)
    (hW : signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q s.1.2 =
      pure (a, y))
    (w : (IdealSpec S).Range (Sum.inr q) × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H (fun _ => openCmt H false) p (Sum.inr q)).run s)) :
    w.2.2.n = s.2.n := by
  obtain ⟨r, hr, -, e2⟩ := implX_sign_mem H _ p q s w hw
  rw [hW] at hr
  have hr' := mem_pure_eq hr
  rw [e2, auxSign_n, hr', ha, Bool.and_false]
  rfl

/-- **A step from one state in which the attempt number `j` has not started.** -/
theorem stepB_rel (v : S.Rk) (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hj : ¬j < s.2.n) (hI : InvN j s.1.2 s.2) :
    RelLe (RelJ H v j) (fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
      ((implN H j p t).run s) ((implX H (opJ H j (pure v)) p t).run s) := by
  by_cases hn : s.2.n = j
  swap
  · refine same_rel H v j p t s (by rw [implX_run, implX_run, opJ_of_ne H _ hn]) fun w hw => ?_
    have h := implX_n_le H _ p t s w hw
    split_ifs at h <;> omega
  rcases t with t | q
  · refine same_rel H v j p _ s (by rw [implX_run, implX_run, sim2_run_inl, sim2_run_inl])
      fun w hw => ?_
    have h := implX_n_le H _ p _ s w hw
    change w.2.2.n ≤ s.2.n + 0 + 0 at h
    omega
  · cases q with
    | round2 sid cmt =>
      refine same_rel H v j p _ s (by
        rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
        rfl) fun w hw => ?_
      have h := implX_n_le H _ p _ s w hw
      change w.2.2.n ≤ s.2.n + 0 + 0 at h
      omega
    | round3 sid w0 =>
      refine same_rel H v j p _ s (by
        rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
        rfl) fun w hw => ?_
      have h := implX_n_le H _ p _ s w hw
      change w.2.2.n ≤ s.2.n + 0 + 0 at h
      omega
    | finish sid z =>
      refine same_rel H v j p _ s (by
        rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
        rfl) fun w hw => ?_
      have h := implX_n_le H _ p _ s w hw
      change w.2.2.n ≤ s.2.n + 0 + 0 at h
      omega
    | start sid msg ctx =>
      by_cases hc : ∃ k, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = none
      · obtain ⟨k, hk, hss⟩ := hc
        exact openJ_rel H v j p (SignQuery.start sid msg ctx) rfl s hn hI k hk
          (fun c => (some c : Option B32)) (fun _ => rfl)
          (fun c => some ⟨msg, ctx, 1, .committed c⟩) (fun _ => rfl)
          (fun op => signWith_start_some _ op _ p sid msg ctx s.1.2 k hk hss)
      · refine same_rel H v j p _ s (by
          rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
            signWith_start_none _ _ _ p sid msg ctx s.1.2 hc,
            signWith_start_none _ _ _ p sid msg ctx s.1.2 hc]) fun w hw => ?_
        exact le_of_eq ((implX_pure_n H p (SignQuery.start sid msg ctx) s none s.1.2 rfl
          (signWith_start_none _ _ _ p sid msg ctx s.1.2 hc) w hw).trans hn)
    | next sid =>
      by_cases hc : ∃ k ss, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = some ss
      · obtain ⟨k, ss, hk, hss⟩ := hc
        by_cases hlt : ss.attempt < S.maxAttempts
        · exact openJ_rel H v j p (SignQuery.next sid) rfl s hn hI k hk
            (fun c => (some c : Option B32)) (fun _ => rfl)
            (fun c => some { ss with attempt := ss.attempt + 1, phase := .committed c })
            (fun _ => rfl)
            (fun op => signWith_next_some _ op _ p sid s.1.2 k ss hk hss hlt)
        · refine same_rel H v j p _ s (by
            rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
              signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt,
              signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt]) fun w hw => ?_
          exact le_of_eq ((implX_pure_n H p (SignQuery.next sid) s none _ rfl
            (signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt) w hw).trans hn)
      · refine same_rel H v j p _ s (by
          rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
            signWith_next_none _ _ _ p sid s.1.2 hc, signWith_next_none _ _ _ p sid s.1.2 hc])
          fun w hw => ?_
        exact le_of_eq ((implX_pure_n H p (SignQuery.next sid) s none s.1.2 rfl
          (signWith_next_none _ _ _ p sid s.1.2 hc) w hw).trans hn)

/-- **Every step away from the stop keeps the relation of the two games**, or leads the
second game to a bad state (`Sim/Plan.md`, G2, (d4), (i)). -/
theorem stepJ_rel (v : S.Rk) (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (sN sX : (SimTrack S × G2St H) × G2Aux H) (hnb : ¬BadJ H v j sN.1.2 sN.2)
    (hR : InvN j sN.1.2 sN.2 ∧ RelJ H v j sN sX) (hst : ¬stopAt j t sN = true) :
    RelLe (fun s t : (SimTrack S × G2St H) × G2Aux H => InvN j s.1.2 s.2 ∧ RelJ H v j s t)
      (fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
      ((implN H j p t).run sN) ((implX H (opJ H j (pure v)) p t).run sX) := by
  refine RelLe.and_left (fun s : (SimTrack S × G2St H) × G2Aux H => InvN j s.1.2 s.2) ?_
    (fun z hz => implN_inv H j p t sN hR.1 z hz)
  by_cases hj : j < sN.2.n
  · have hA := hR.2.2 hj
    have hnN : ¬sN.2.n = j := Nat.ne_of_gt hj
    have hnX : ¬sX.2.n = j := by
      rw [← hA.2.2.1]
      exact hnN
    have eX : (implX H (opJ H j (pure v)) p t).run sX =
        (implX H (fun _ => openCmt H false) p t).run sX := by
      rw [implX_run, implX_run, opJ_of_ne H _ hnX]
    rw [implN_of_ne H j p t sN hnN, eX]
    exact stepA_rel H v j p t sN sX hj hR.1 hnb hA hst
  · have e : sN = sX := hR.2.1 hj
    subst e
    exact stepB_rel H v j p t sN hj hR.1

end Group101Proof
