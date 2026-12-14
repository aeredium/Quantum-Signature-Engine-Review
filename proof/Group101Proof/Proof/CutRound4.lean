import Group101Proof.Proof.CutRound5

/-!
# The round 4 cut: the first stage of the reduction ends

`Proof/Plan.md`, section 13. From the answer of round 3 of the guessed ceremony both sides
run until its round 4 query (the two run equations, the reduction in its first stage). There
the first stage ends: the ideal game is handed the vectors extracted from the reduction's
list, draws its piece and forms its key, and the second stage answers the query. The last
game draws the piece at the same moment, writes the commitment into the table, puts the
piece into the state and answers the query. With the piece drawn first on both sides, the
two answers are round 4 on the one table (`log_round4_step`, `red_round4_step`), and what
follows is `cut5`: the extracted vectors are those the list of the game gives
(`extractT_agree`), and the list recorded with the commitments is the list at the query
(`logImpl_round4_sent3`).

* `firstSide_cut`, `firstRest`, `firstRest_stop`, `idealTail_inr`: the side of the ideal
  game in the first stage, cut by a rule that holds `redStop`, and what `idealTail` is where
  the first stage stopped at a query.
* `log_runUntil_logTab`: a run that stops keeps the agreement of the list and the table.
* `cut4` is `Cut4Stmt`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- An event after a bind has probability zero when it has after every result. -/
theorem prEvent_bind_zero {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (hz : ∀ a ∈ support mx, prEvent (f a) = 0) : prEvent (mx >>= f) = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_le_of_eq (prEvent_bind_mono_of_support mx f (fun _ => pure False) fun a ha => by
    rw [hz a ha]
    exact zero_le) ?_
  rw [bind_pure_comp]
  exact prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hf => hf

/-- The rule of the first stage does not read the count of the start queries. -/
theorem redStop_capStarts (i : ℕ) (t : (World S + honestSpec S).Domain) (s : RedState S) :
    redStop S t (capStarts S i s) = redStop S t s := by
  rcases t with w | q | sq
  · rfl
  · cases q <;> rfl
  · rfl

/-- Cutting the count off does not touch the phase. -/
theorem capStarts_ph (i : ℕ) (s : RedState S) (ph : Phase S) :
    capStarts S i ({ s with ph := ph } : RedState S) =
      ({ capStarts S i s with ph := ph } : RedState S) := rfl

/-- On the image of the game with the list, the rule of the first stage says stop only at
a round 4 query of the guessed ceremony. -/
theorem rule4_log (n i : ℕ) (t : (World S + honestSpec S).Domain) (ls : LogState S) :
    (isRound4 S n t || redStop S t (logMid S n i (ls, ∅)).1) = isRound4 S n t := by
  rcases t with w | q | sq
  · rfl
  · rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, dq⟩ | ⟨m, tt, sg⟩
    case round4 =>
      by_cases hm : m = n
      · have e : isRound4 S n (Sum.inr (Sum.inl (.round4 m dq))) = true := by
          subst hm
          exact isRound4_self S m dq
        rw [e]
        rfl
      · have h2 : decide ((some n : Option ℕ) = some m) = false :=
          decide_eq_false fun e => hm (Option.some.inj e).symm
        change (isRound4 S n (Sum.inr (Sum.inl (.round4 m dq))) ||
          (decide ((some n : Option ℕ) = some m) && _)) = _
        rw [h2, Bool.false_and, Bool.or_false]
    all_goals rfl
  · rfl

/-- A map on the ceremony `n`, read at `n`. -/
theorem mapLog_cer_self (n : ℕ) (φ : CerState S → CerState S) (s : LogState S) :
    (mapLog S n φ s).hon.cer n = φ (s.hon.cer n) :=
  Function.update_self _ _ _

/-- Putting the ceremony `n` aside forgets a map applied to it. -/
theorem eraseN_mapLog (n : ℕ) (φ : CerState S → CerState S) (s : LogState S) :
    eraseN S n (mapLog S n φ s).hon = eraseN S n s.hon := by
  unfold eraseN mapLog mapCer
  simp only [Function.update_idem]

/-- **A run of the game with the list that stops keeps the agreement of the list and the
table.** -/
theorem log_runUntil_logTab (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (ls : LogState S) (c : WCache S)
    (hT : LogTab S h ls.log c) :
    ∀ z ∈ support (worldRun S (runUntil (logImpl S h lpk lsk) stop oa ls) c),
      LogTab S h z.1.2.log z.2 := by
  intro z hz
  have key := runUntil_inv (tabOf S (logImpl S h lpk lsk)) (fun t x => stop t x.1)
    (fun x : LogState S × WCache S => LogTab S h x.1.log x.2)
    (fun t x hx _ w hw => by
      obtain ⟨ls', c'⟩ := x
      obtain ⟨y, hy, rfl⟩ := tabLog_step_support S h lpk lsk t ls' c' hw
      change LogTab S h (logAfter S h t ls' y.1.1.2 y.1.2).log y.2
      rw [logAfter_log]
      exact logW_run_logTab S h _ _ _ hx y hy) oa (ls, c) hT
  have hz' : (z.1.1, (z.1.2, z.2)) ∈
      support (runUntil (tabOf S (logImpl S h lpk lsk)) (fun t x => stop t x.1) oa (ls, c)) := by
    rw [tabOf_runUntil, support_map]
    exact ⟨z, hz, rfl⟩
  exact key _ hz'

/-- The vectors the first stage returns where it stopped at a round 4 query with round 3
answered: those the reduction's list gives at the commitments of the query. -/
theorem chosenKeys_round4 (n : ℕ) (d : Party → B32)
    (k : (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d))) → AdvProg S)
    (s : RedState S) (T : RedTable S) (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32)
    (dOwn : B32) (hph : s.ph = .sent3 lpks ctx c r dOwn) :
    chosenKeys S (Sum.inr ⟨Sum.inr (Sum.inl (.round4 n d)), k⟩) s T =
      fun j => extractT S T.logT ctx j (d j) := by
  unfold chosenKeys
  rw [hph]

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- **What follows a cut on the side of the ideal game, in the first stage**: the run is
taken up again until the round 4 query of the guessed ceremony, and the ideal game goes on. -/
def firstRest (rho : B32) (z : Stop1 S) : ProbComp Prop :=
  schemeRun S ((runOn (red1 S h lpk lsk i rho) (redStop S) z.1.1).run z.1.2) z.2 >>=
    idealTail S h lpk lsk i rho

/-- **The side of the ideal game in the first stage, cut by a rule that says stop wherever
the rule of the first stage does.** -/
theorem firstSide_cut (rho : B32)
    (stop' : (World S + honestSpec S).Domain → RedState S → Bool)
    (hle : ∀ t s, redStop S t s = true → stop' t s = true) (oa : AdvProg S) (s : RedState S)
    (T : RedTable S) (c₁ : S.roSpec.QueryCache) :
    firstSide S h lpk lsk i rho oa s T c₁ =
      schemeRun S ((runUntil (red1 S h lpk lsk i rho) stop' oa s).run T) c₁ >>=
        firstRest S h lpk lsk i rho := by
  unfold firstSide firstRest
  rw [runUntil_then (red1 S h lpk lsk i rho) (redStop S) stop' hle oa s, StateT.run_bind,
    schemeRun_bind, bind_assoc]

/-- Where the rule of the first stage says stop, the first stage has ended. -/
theorem firstRest_stop (rho : B32) (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) (hst : redStop S t s = true) :
    firstRest S h lpk lsk i rho
        ((((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s), T), c₁) =
      idealTail S h lpk lsk i rho
        ((((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s), T), c₁) := by
  unfold firstRest
  change schemeRun S ((runUntil (red1 S h lpk lsk i rho) (redStop S)
    ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
      k) s).run T) c₁ >>= _ = _
  rw [runUntil_query_bind, ite_eq_left hst]
  exact pure_bind _ _

/-- **What the ideal game does where the first stage stopped at a query**: the piece, the
key, and the second stage from the query. -/
theorem idealTail_inr (rho : B32) (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) :
    idealTail S h lpk lsk i rho
        ((((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s), T), c₁) =
      S.dealerPiece >>= fun piece =>
        mainSide S h lpk lsk i
          (idealKey S h rho (chosenKeys S (Sum.inr ⟨t, k⟩) s T) piece) rho
          (some (S.partialKey rho piece))
          ((liftM ((World S + honestSpec S).query t) :
            OracleComp (World S + honestSpec S) _) >>= k) s T (SignState.init S, c₁) := by
  unfold idealTail mainSide
  refine bind_congr fun piece => ?_
  simp only [stage2Prog]
  rw [(runOK_main S h _).bind_run, bind_assoc]
  refine bind_congr fun u => ?_
  rw [(runOK_main S h _).pure_run, pure_bind]
  rfl

/-- The side of the ideal game in the second stage, from a query: the answer, and the side
again. -/
theorem mainSide_query_bind (key : SigningKey S) (rho : B32) (th : Option S.Rk)
    (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : RedState S) (T : RedTable S)
    (x : SignState S × S.roSpec.QueryCache) :
    mainSide S h lpk lsk i key rho th
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k) s T x =
      mainRun S h key _ (((red2 S h lpk lsk i rho th t).run s).run T) x >>= fun u =>
        mainSide S h lpk lsk i key rho th (k u.1.1.1) u.1.1.2 u.1.2 u.2 :=
  mainRest_inr S h lpk lsk i key rho th t k s T x

/-- The rest of the last game from the answer of round 3, with what follows the cut by
name. -/
theorem g5Sent3_eq (n : ℕ) (rho : B32) (ctx : B64) (dc : B32) (oa : AdvProg S)
    (ls : LogState S) (c : WCache S) :
    g5Sent3 S h lpk lsk i n rho ctx dc oa ls c =
      worldRun S (runUntil (logImpl S h lpk lsk) (fun t _ => isRound4 S n t) oa ls) c >>=
        fun w => S.dealerPiece >>= fun p =>
          logRest S h lpk lsk i
            ((w.1.1, mapLog S n (setPiece S p (S.partialKey rho p)) w.1.2),
              w.2.cacheQuery (commitTPieceInput S h ctx rho p) dc) := by
  unfold g5Sent3
  simp only [logRest_eq]

end Sides

section Step

variable (h : Party) (lpk : S.PK) (lsk : S.LSK)

/-- **The honest party's answer to a round 4 query of a ceremony in which round 3 was
answered**: the transcript signature, then the answer and the state. -/
theorem realImpl_round4_sent3 (n : ℕ) (d : Party → B32) (st : HonestState S)
    (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32) (o : Round3Out S)
    (hs : st.cer n = .sent3 lpks ctx c r o) :
    (realImpl S h lpk lsk (Sum.inr (Sum.inl (.round4 n d)))).run st =
      round4 S (lpks h) lsk ⟨ctx, c, r, Function.update d h o.d⟩ h o.t >>= fun sg =>
        pure ((some (o.t, sg) : Option (S.Rk × S.Sig)), (⟨Function.update st.cer n
          (.sent4 lpks ⟨ctx, c, r, Function.update d h o.d⟩ o sg), st.sign⟩ :
            HonestState S)) := by
  rw [realImpl_apply_cer]
  simp only [CerQuery.handle]
  rw [hs]
  simp only [cerStep]
  refine (bind_assoc _ _ _).trans (bind_congr fun sg => ?_)
  exact pure_bind _ _

/-- **The round 4 step of the game with the list, mapped onto the middle state.** -/
theorem log_round4_step (n i : ℕ) (d : Party → B32) (ls : LogState S) (c : WCache S)
    (lpks : Party → S.PK) (ctx : B64) (cc rr : Party → B32) (o : Round3Out S)
    (hs : ls.hon.cer n = .sent3 lpks ctx cc rr o) :
    (fun w : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d))) ×
          LogState S) × WCache S => (w.1.1, logMid S n i (w.1.2, w.2))) <$>
        worldRun S ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.round4 n d)))).run ls) c =
      (fun w : S.Sig × WCache S =>
          (((some (o.t, w.1) : Option (S.Rk × S.Sig)) :
              (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d)))),
            ((⟨eraseN S n ls.hon, i + 1, some n,
              .sent4 lpks ⟨ctx, cc, rr, Function.update d h o.d⟩ o.t w.1⟩ : RedState S),
              (ls.hon.sign n, w.2)))) <$>
        worldRun S (round4 S (lpks h) lsk ⟨ctx, cc, rr, Function.update d h o.d⟩ h o.t) c := by
  have h1 := map_of_eq_map
    (logImpl_step_hon S h lpk lsk (Sum.inr (Sum.inl (.round4 n d))) ls c)
    (fun u : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d))) ×
        HonestState S) × WCache S => (u.1.1, honMid S n i (u.1.2, u.2)))
  refine h1.trans ?_
  rw [realImpl_round4_sent3 S h lpk lsk n d ls.hon lpks ctx cc rr o hs]
  refine (worldRun_bind_pure_map S _ _ _ c).trans ?_
  refine congrArg (fun f => f <$> worldRun S
    (round4 S (lpks h) lsk ⟨ctx, cc, rr, Function.update d h o.d⟩ h o.t) c)
    (funext fun w => ?_)
  refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
    (((some (o.t, w.1) : Option (S.Rk × S.Sig)) :
      (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d)))), r)) ?_
  unfold honMid eraseN
  simp only [Function.update_self, Function.update_idem]
  rfl

/-- **The round 4 answer of the reduction's second stage, mapped onto the middle state.** -/
theorem red_round4_step (key : SigningKey S) (i : ℕ) (rho : B32) (t : S.Rk) (n : ℕ)
    (d : Party → B32) (s : RedState S) (T : RedTable S)
    (x : SignState S × S.roSpec.QueryCache) (lpks : Party → S.PK) (ctx : B64)
    (c r : Party → B32) (dOwn : B32) (hch : s.chosen = some n)
    (hph : s.ph = .sent3 lpks ctx c r dOwn) :
    (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d))) ×
          RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
        (u.1.1.1, redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
          (u.1.1.2, u.1.2, u.2))) <$>
        mainRun S h key _ (((red2 S h lpk lsk i rho (some t)
          (Sum.inr (Sum.inl (.round4 n d)))).run s).run T) x =
      (fun w : S.Sig × WCache S =>
          (((some (t, w.1) : Option (S.Rk × S.Sig)) :
              (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 n d)))),
            (capStarts S i ({ s with
              ph := .sent4 lpks ⟨ctx, c, r, Function.update d h dOwn⟩ t w.1 } : RedState S),
              (x.1, w.2)))) <$>
        worldRun S (round4 S (lpks h) lsk ⟨ctx, c, r, Function.update d h dOwn⟩ h t)
          ((joinTab S x.2 T).cacheQuery (Sum.inr (.commitT ctx h t)) dOwn) := by
  have hsp : s.special n = true := by
    unfold RedState.special
    rw [hch]
    exact decide_eq_true rfl
  have hB := redCer_round4_tracks S (lf := fun _ y => liftM y) h lpk lsk i rho
    (runOK_main S h key) n d s hsp lpks ctx c r dOwn hph t T x
  refine (map_of_eq_map hB (fun u => (u.1.1, (capStarts S i u.1.2, u.2)))).trans ?_
  exact Functor.map_map _ _ _

end Step

section Cut

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i n : ℕ)

/-- In the phase after round 3 the round 4 queries are the cut. -/
theorem midLive_sent3 (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32) (d : B32)
    (t : (World S + honestSpec S).Domain)
    (hl : midLive S n t (.sent3 lpks ctx c r d) = true) : isRound4 S n t = true := by
  rcases t with w | q | sq
  · cases hl
  · cases q <;> exact hl
  · cases hl

/-- **The round 4 cut.** -/
theorem cut4 : Cut4Stmt S h lpk lsk i n := by
  intro rho oa ls c s T c₁ lpks ctx cc rr p0 t0 dc heq hcer hRT hLT hG
  have hJ : MidInv S n i false (.sent3 lpks ctx cc rr dc) (logMid S n i (ls, c)) := by
    refine ⟨rfl, rfl, ?_, Or.inl ?_, ?_, fun _ => ?_⟩
    · exact Function.update_self _ _ _
    · change phaseOf S (ls.hon.cer n) = _
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer n)).isEarly = false
      rw [hcer]
      rfl
    · change (phaseOf S (ls.hon.cer n)).isDone = false
      rw [hcer]
      rfl
  have hkey0 : ∀ cx k, ls.hon.cer n = .done cx k →
      k = idealKey S h rho (fun _ => 0) (piece0 S) := by
    intro cx k hk
    rw [hcer] at hk
    cases hk
  have hsr : ∀ (t : (World S + honestSpec S).Domain) (r : RedState S),
      midLive S n t (.sent3 lpks ctx cc rr dc) = true →
        (isRound4 S n t || redStop S t r) = true := by
    intro t r hl
    rw [midLive_sent3 S n lpks ctx cc rr dc t hl]
    rfl
  have hL := log_runUntil_mid S h lpk lsk n i (idealKey S h rho (fun _ => 0) (piece0 S)) false
    (.sent3 lpks ctx cc rr dc) (fun t r => isRound4 S n t || redStop S t r) hsr oa ls c hJ hkey0
  have hruleL : (fun (t : (World S + honestSpec S).Domain) (ls : LogState S) =>
      (isRound4 S n t || redStop S t (logMid S n i (ls, ∅)).1)) =
      (fun t _ => isRound4 S n t) :=
    funext fun t => funext fun ls => rule4_log S n i t ls
  rw [hruleL] at hL
  have hR := red_runUntil_mid S (runOK_chooseS S)
    (fwd := fun q => (pure q.refuse : SchemeComp S _)) (h := h)
    (lpk := lpk) (lsk := lsk) (i := i) (rho := rho) (th := none) (n := n)
    (key := idealKey S h rho (fun _ => 0) (piece0 S)) false
    (.sent3 lpks ctx cc rr dc) (fun h0 => absurd h0 Bool.false_ne_true)
    (fun t r => isRound4 S n t || redStop S t r) hsr oa s T c₁ (heq ▸ hJ)
  rw [g5Sent3_eq, firstSide_cut S h lpk lsk i rho
    (fun t s => isRound4 S n t || redStop S t (capStarts S i s))
    (fun t s hst => by rw [redStop_capStarts, hst]; exact Bool.or_true _) oa s T c₁]
  refine prEvent_bind_le_of_proj _ _
    (fun z : (LogStop S) × WCache S => (z.1.1, logMid S n i (z.1.2, z.2)))
    (fun u : Stop1 S =>
      (u.1.1.1, redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
        (u.1.1.2, u.1.2, u.2)))
    (hL.trans ((congrArg (runUntil (midImpl S h lpk lsk n
        (idealKey S h rho (fun _ => 0) (piece0 S)))
      (fun t (m : MidState S) => isRound4 S n t || redStop S t m.1) oa) heq).trans hR.symm))
    (fun z => GuessInv S i n z.1.2 ∧
      (z.1.2.hon.cer n = .sent3 lpks ctx cc rr ⟨rho, p0, t0, dc⟩ ∨
        z.1.2.hon.cer n = .failed) ∧
      LogTab S h z.1.2.log z.2 ∧
      ∀ (t : (World S + honestSpec S).Domain)
        (k : (World S + honestSpec S).Range t → AdvProg S),
        z.1.1 = Sum.inr ⟨t, k⟩ → isRound4 S n t = true)
    (fun u => RedTabInv S h u.1.2) (fun z hz => ?_) (fun u hu => ?_) _ _
    (fun a b ha hb hab => ?_)
  · have hz1 : z.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound4 S n t)
        oa ls) := mem_support_of_mem_support_simulateQ_run _ _ c hz
    exact ⟨log_runUntil_guessInv S h lpk lsk i n _ oa ls hG z.1 hz1,
      cut_round4_state S h lpk lsk n lpks ctx cc rr _ oa ls hcer z.1 hz1,
      log_runUntil_logTab S h lpk lsk _ oa ls c hLT z hz,
      fun t k he => runUntil_stopped (logImpl S h lpk lsk) (fun t _ => isRound4 S n t) oa ls
        z.1 hz1 t k he⟩
  · have hu1 : u.1 ∈ support ((runUntil (red1 S h lpk lsk i rho)
        (fun t s => isRound4 S n t || redStop S t (capStarts S i s)) oa s).run T) :=
      mem_support_of_mem_support_simulateQ_run _ _ c₁ hu
    exact red_runUntil_redTabInv S (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i rho none
      _ oa s T hRT u.1 hu1
  · obtain ⟨⟨st, ls'⟩, c'⟩ := a
    obtain ⟨⟨⟨st', s'⟩, T'⟩, c₁'⟩ := b
    obtain ⟨hG', hcer', hLT', hstop'⟩ := ha
    have hst : st = st' := congrArg Prod.fst hab
    have hmid : logMid S n i (ls', c') =
        redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i
          (s', T', c₁') := congrArg Prod.snd hab
    subst hst
    have hGp : ∀ p : S.Piece, GuessInv S i n
        (mapLog S n (setPiece S p (S.partialKey rho p)) ls') := fun p =>
      guessInv_mapLog S i n n _ (setPiece_rank S p _) ls' hG'
    rcases st with out | ⟨t, k⟩
    · -- the run ended before round 4: the ceremony holds no key
      refine le_of_eq_of_le (prEvent_bind_zero _ _ fun p _ =>
        logRest_ended_zero S h lpk lsk i n out _ _ (hGp p) ?_) zero_le
      intro cctx key' hd
      rw [mapLog_cer_self] at hd
      rcases hcer' with e | e <;>
      · rw [e] at hd
        cases hd
    · have ht := hstop' t k rfl
      rcases hcer' with hc3 | hcf
      swap
      · refine le_of_eq_of_le (prEvent_bind_zero _ _ fun p _ =>
          logRest_zero S h lpk lsk i n _ _ (hGp p) (Or.inl ?_)) zero_le
        change (mapLog S n (setPiece S p (S.partialKey rho p)) ls').hon.cer n = _
        rw [mapLog_cer_self, hcf]
        rfl
      rcases t with w | q | sq
      · cases ht
      swap
      · cases ht
      rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, d⟩ | ⟨m, tt, sg⟩
      case start => cases ht
      case round2 => cases ht
      case round3 => cases ht
      case round5 => cases ht
      have hm : m = n := of_decide_eq_true ht
      subst hm
      -- the facts the image gives
      have hcap : capStarts S i s' =
          (⟨eraseN S m ls'.hon, i + 1, some m, .sent3 lpks ctx cc rr dc⟩ : RedState S) := by
        have e := (congrArg (fun mm : MidState S => mm.1) hmid).symm
        change capStarts S i s' = ⟨eraseN S m ls'.hon, i + 1, some m,
          phaseOf S (ls'.hon.cer m)⟩ at e
        rw [hc3] at e
        exact e
      have hch : s'.chosen = some m := congrArg RedState.chosen hcap
      have hph : s'.ph = .sent3 lpks ctx cc rr dc := congrArg RedState.ph hcap
      have hx1 : SignState.init S = ls'.hon.sign m :=
        (congrArg (fun mm : MidState S => mm.2.1) hmid).symm
      have hc' : c' = joinTab S c₁' T' := congrArg (fun mm : MidState S => mm.2.2) hmid
      have hstop2 : redStop S (Sum.inr (Sum.inl (.round4 m d))) s' = true := by
        change (s'.special m && s'.ph.isSent3) = true
        unfold RedState.special
        rw [hch, hph, decide_eq_true (rfl : (some m : Option ℕ) = some m)]
        rfl
      rw [firstRest_stop S h lpk lsk i rho _ k s' T' c₁' hstop2, idealTail_inr]
      refine prEvent_bind_mono_of_support _ _ _ fun p _ => ?_
      by_cases hbad : LogBad S ls'
      · exact le_of_eq_of_le (logRest_zero S h lpk lsk i m _ _ (hGp p)
          (Or.inr (logBad_mono S (logLe_mapLog S m _ ls').1 hbad))) zero_le
      have hnc : ¬ LogCollision S ls'.log := fun hh => hbad (Or.inl hh)
      have hcp : (mapLog S m (setPiece S p (S.partialKey rho p)) ls').hon.cer m =
          .sent3 lpks ctx cc rr ⟨rho, p, S.partialKey rho p, dc⟩ := by
        rw [mapLog_cer_self, hc3]
        rfl
      rw [logRest_inr, mainSide_query_bind]
      refine prEvent_bind_le_of_proj _ _
        (fun w : ((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 m d))) ×
            LogState S) × WCache S => (w.1.1, logMid S m i (w.1.2, w.2)))
        (fun u : (((World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 m d))) ×
            RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache) =>
          (u.1.1.1, redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1)
            (fun x => x.2) i (u.1.1.2, u.1.2, u.2)))
        ?_
        (fun w => GuessInv S i m w.1.2 ∧
          ∃ sg : S.Sig, w.1.2.hon.cer m =
              .sent4 lpks ⟨ctx, cc, rr, Function.update d h dc⟩
                ⟨rho, p, S.partialKey rho p, dc⟩ sg ∧
            w.1.2.log = ls'.log ∧
            w.1.2.vals = (d (h + 1), ls'.log) :: (d (h + 2), ls'.log) :: ls'.vals)
        (fun _ => True) (fun w hw => ?_) (fun _ _ => trivial) _ _ (fun a b ha _ hab => ?_)
      · -- the two answers have the same image
        refine (log_round4_step S h lpk lsk m i d _ _ lpks ctx cc rr _ hcp).trans ?_
        refine Eq.trans ?_ (red_round4_step S h lpk lsk _ i rho (S.partialKey rho p) m d s' T'
          (SignState.init S, c₁') lpks ctx cc rr dc hch hph).symm
        rw [eraseN_mapLog, hc']
        refine congrArg (fun f => f <$> worldRun S (round4 S (lpks h) lsk
          ⟨ctx, cc, rr, Function.update d h dc⟩ h (S.partialKey rho p))
          ((joinTab S c₁' T').cacheQuery (Sum.inr (.commitT ctx h (S.partialKey rho p))) dc))
          (funext fun w => ?_)
        refine congrArg (fun r : RedState S × (SignState S × WCache S) =>
          (((some (S.partialKey rho p, w.1) : Option (S.Rk × S.Sig)) :
            (World S + honestSpec S).Range (Sum.inr (Sum.inl (.round4 m d)))), r)) ?_
        rw [capStarts_ph, hcap]
        exact congrArg (fun z : SignState S =>
          ((⟨eraseN S m ls'.hon, i + 1, some m, .sent4 lpks
            ⟨ctx, cc, rr, Function.update d h dc⟩ (S.partialKey rho p) w.1⟩ : RedState S),
            (z, w.2))) hx1.symm
      · have hw1 : w.1 ∈ support ((logImpl S h lpk lsk
            (Sum.inr (Sum.inl (.round4 m d)))).run
            (mapLog S m (setPiece S p (S.partialKey rho p)) ls')) :=
          mem_support_of_mem_support_simulateQ_run _ _ _ hw
        exact ⟨(logImpl_step_guess S h lpk lsk _ _ w.1 hw1).2 i m (hGp p),
          logImpl_round4_sent3 S h lpk lsk m d _ lpks ctx cc rr _ hcp w.1 hw1⟩
      · obtain ⟨⟨ans, ls''⟩, c''⟩ := a
        obtain ⟨⟨⟨ans', s''⟩, T''⟩, x''⟩ := b
        obtain ⟨hG'', sg'', hcer'', hlog'', hvals''⟩ := ha
        have hans : ans = ans' := congrArg Prod.fst hab
        have hmid'' : logMid S m i (ls'', c'') =
            redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i
              (s'', T'', x'') := congrArg Prod.snd hab
        subst hans
        refine cut5 S h lpk lsk i m rho (some (S.partialKey rho p)) _ (k ans) ls'' c'' s'' T''
          x'' lpks ⟨ctx, cc, rr, Function.update d h dc⟩ ⟨rho, p, S.partialKey rho p, dc⟩ sg''
          (chosenKeys S (Sum.inr ⟨Sum.inr (Sum.inl (.round4 m d)), k⟩) s' T') ls'.log
          hmid'' hcer'' rfl rfl (fun j hj => ?_) (fun j hj => ?_) (fun e he => ?_) hG''
        · rw [chosenKeys_round4 S m d k s' T' lpks ctx cc rr dc hph]
          change extractT S T'.logT ctx j (d j) =
            extractT S (logTOf S ls'.log) ctx j (Function.update d h dc j)
          rw [Function.update_of_ne hj]
          exact extractT_agree S h T' c₁' ls'.log hb (hc' ▸ hLT') hnc ctx j (d j) hj
        · rw [hvals'']
          change (Function.update d h dc j, ls'.log) ∈ _
          rw [Function.update_of_ne hj]
          rcases party_ne_cases h j hj with e | e
          · rw [e]
            exact List.mem_cons_self
          · rw [e]
            exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [hlog'']
          exact he

end Cut

end Group101Proof
