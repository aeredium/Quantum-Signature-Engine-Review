import Group101Proof.Proof.CutRound4

/-!
# Tools for the round 3 cut

`Proof/Plan.md`, section 13 (F28, F29).

* `runUntil_congr_inv`: two rules for stopping that agree on the states of an invariant give
  the same run. `log_step_cer_stay`: the invariant "the guessed ceremony is where it was, or
  at a fault", for one step. `redStop_logMid_false`: on the image of a state in which round 3
  is not answered, the rule of the first stage never says stop.
* `guessInv_setCer`: putting a ceremony at a state that is live only if it was keeps the
  guess. `logMid_setCer`: the image of such a state.
* `worldRun_logW_bind`: a program run with the list, when what follows does not read the
  list. `worldRun_hRho_logW_support`: after the query for the matrix seed the table answers
  that input with what was returned.
* `firstRest_inr`: in the first stage, what follows a stop at a query at which the rule of
  the first stage does not say stop.
* `pieceK_inl`: what follows the first stage of the first hop, where it is taken, is a draw
  and `g5Sent3`. `g5Sent3_zero`, `failCont_zero`: the runs that cannot be won.
* `atRound3_sent2`, `round3View_failed`: `atRound3` at a round 3 query, by where the
  ceremony stands.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}

/-- **Two rules for stopping that agree on the states of an invariant give the same run**,
when every step away from the stop keeps the invariant. -/
theorem runUntil_congr_inv (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (stop stop' : ι → σ → Bool) (I : σ → Prop)
    (heq : ∀ t s, I s → stop t s = stop' t s)
    (hstep : ∀ t s, I s → ¬ stop t s = true → ∀ w ∈ support ((impl t).run s), I w.2)
    (oa : OracleComp spec α) (s : σ) (hs : I s) :
    runUntil impl stop oa s = runUntil impl stop' oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, ← heq t s hs]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst]
    · rw [ite_eq_right hst, ite_eq_right hst]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw =>
        ih w.1 w.2 (hstep t s hs hst w hw)

end Generic

variable (S : Scheme)

/-- **One step of the game with the list leaves a ceremony that refuses every query but the
stop where it was, or at a fault.** -/
theorem log_step_cer_stay (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (cs₀ : CerState S) (sc : (World S + honestSpec S).Domain → Bool)
    (hfail : ∀ q : CerQuery S, q.handle = n → ¬ sc (.inr (.inl q)) = true →
      cerStep S h lpk lsk q cs₀ = pure (q.refuse, .failed))
    (t : (World S + honestSpec S).Domain) (s : LogState S) (hsc : ¬ sc t = true)
    (hs : s.hon.cer n = cs₀ ∨ s.hon.cer n = .failed) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s),
      w.2.hon.cer n = cs₀ ∨ w.2.hon.cer n = .failed := by
  intro w hw
  have e : runUntil (logImpl S h lpk lsk) (fun t _ => sc t)
      ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
        fun u => pure u) s =
      (logImpl S h lpk lsk t).run s >>= fun w =>
        pure ((Sum.inl w.1 : Stopped (World S + honestSpec S) _), w.2) := by
    rw [runUntil_query_bind]
    exact ite_eq_right hsc
  refine log_runUntil_cer_stay S h lpk lsk n cs₀ sc hfail
    ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
      fun u => pure u) s hs
    ((Sum.inl w.1 : Stopped (World S + honestSpec S) _), w.2) ?_
  rw [e]
  refine (mem_support_bind_iff _ _ _).mpr ⟨w, hw, ?_⟩
  rw [support_pure]
  rfl

/-- On the image of a state in which round 3 of the guessed ceremony is not answered, the
rule of the first stage never says stop. -/
theorem redStop_logMid_false (n i : ℕ) (t : (World S + honestSpec S).Domain) (ls : LogState S)
    (hns : (phaseOf S (ls.hon.cer n)).isSent3 = false) :
    redStop S t (logMid S n i (ls, ∅)).1 = false := by
  rcases t with w | q | sq
  · rfl
  · rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, cq⟩ | ⟨m, rq⟩ | ⟨m, dq⟩ | ⟨m, tt, sg⟩
    case round4 =>
      change (_ && (phaseOf S (ls.hon.cer n)).isSent3) = false
      rw [hns, Bool.and_false]
    all_goals rfl
  · rfl

/-- **Putting a ceremony at a state keeps the guess**, when the new state is in a ceremony
only if the old one was. -/
theorem guessInv_setCer (i n : ℕ) (ls : LogState S) (cs : CerState S) (l : HLog S)
    (hG : GuessInv S i n ls)
    (hlive : cerLive S cs = true → cerLive S (ls.hon.cer n) = true) :
    GuessInv S i n (setCer S ls n cs l) := by
  obtain ⟨h1, h2, h3⟩ := hG
  have hcer : ∀ m, cerLive S ((setCer S ls n cs l).hon.cer m) = true →
      cerLive S (ls.hon.cer m) = true := by
    intro m hm
    by_cases hmn : m = n
    · subst hmn
      change cerLive S (Function.update ls.hon.cer m cs m) = true at hm
      rw [Function.update_self] at hm
      exact hlive hm
    · change cerLive S (Function.update ls.hon.cer n cs m) = true at hm
      rw [Function.update_of_ne hmn] at hm
      exact hm
  exact ⟨h1, fun m hm => h2 m (hcer m hm), fun m hm hidx => h3 m (hcer m hm) hidx⟩

/-- The image in the middle of a state with the guessed ceremony put at a state. -/
theorem logMid_setCer (n i : ℕ) (ls : LogState S) (cs : CerState S) (l : HLog S)
    (c : WCache S) :
    logMid S n i (setCer S ls n cs l, c) =
      ((⟨eraseN S n ls.hon, i + 1, some n, phaseOf S cs⟩ : RedState S),
        (ls.hon.sign n, c)) := by
  unfold logMid setCer eraseN
  simp only [Function.update_self, Function.update_idem]

/-- **A program run with the list, when what follows does not read the list.** -/
theorem worldRun_logW_bind (h : Party) {α β : Type} (x : OracleComp (World S) α) (l : HLog S)
    (c : WCache S) (K : α × WCache S → ProbComp β) :
    (worldRun S ((simulateQ (logW S h) x).run l) c >>= fun y => K (y.1.1, y.2)) =
      worldRun S x c >>= K := by
  rw [← worldRun_logW_fst S h x l c, bind_map_left]

/-- **After the query for the matrix seed, the table answers that input with what was
returned.** -/
theorem worldRun_hRho_logW_support (h : Party) (ctx : B64) (R : Party → B32) (l : HLog S)
    (c : WCache S) :
    ∀ z ∈ support (worldRun S ((simulateQ (logW S h) (hRho S ctx R)).run l) c),
      z.2 (Sum.inr (.rho ctx R)) = some z.1.1 := by
  intro z hz
  have e0 := (congrArg (fun x => worldRun S x c) (logW_run_hashH S h (.rho ctx R) l)).trans
    (worldRun_bind S _ _ c)
  rw [show worldRun S ((simulateQ (logW S h) (hRho S ctx R)).run l) c = _ from e0] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hz2 : z.2 = p.2 ∧ z.1.1 = p.1 := by
    change z ∈ support (pure ((p.1, logPush S h (Sum.inr (Sum.inr (.rho ctx R))) p.1 l), p.2) :
      ProbComp ((B32 × HLog S) × WCache S)) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨rfl, rfl⟩
  rw [hz2.1, hz2.2]
  have e : worldRun S (liftM ((World S).query (Sum.inr (Sum.inr (.rho ctx R)))) :
        OracleComp (World S) _) c =
      ((unifFwdImpl (S.roSpec + cerSpec S) + (S.roSpec + cerSpec S).randomOracle)
        (Sum.inr (Sum.inr (.rho ctx R)))).run c := by
    unfold worldRun
    rw [simulateQ_spec_query]
  rw [e] at hp
  rw [QueryImpl.add_apply_inr] at hp
  rcases hc : c (Sum.inr (.rho ctx R)) with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hp
    obtain ⟨u, -, rfl⟩ := hp
    exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]
    exact hc

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- **In the first stage, what follows a stop at a query at which the rule of the first
stage does not say stop**: the answer, and the side again. -/
theorem firstRest_inr (rho : B32) (t : (World S + honestSpec S).Domain)
    (k : (World S + honestSpec S).Range t → AdvProg S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) (hns : redStop S t s = false) :
    firstRest S h lpk lsk i rho
        ((((Sum.inr ⟨t, k⟩ : Stopped (World S + honestSpec S) (AdvOut S)), s), T), c₁) =
      schemeRun S (((red1 S h lpk lsk i rho t).run s).run T) c₁ >>= fun u =>
        firstSide S h lpk lsk i rho (k u.1.1.1) u.1.1.2 u.1.2 u.2 := by
  unfold firstRest firstSide
  change schemeRun S ((runUntil (red1 S h lpk lsk i rho) (redStop S)
    ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
      k) s).run T) c₁ >>= _ = _
  have hns' : ¬ redStop S t s = true := by
    rw [hns]
    exact Bool.false_ne_true
  rw [runUntil_query_bind, ite_eq_right hns', StateT.run_bind, schemeRun_bind, bind_assoc]

/-- **What follows the first stage of the first hop, where it is taken**: the bytes of the
answer of round 3, and the rest of the last game from that answer. -/
theorem pieceK_inl (d : PrivData S) (c : WCache S) :
    (fun a : LogRes S => winIdx S i a) <$> pieceK S h (Sum.inl d, c) =
      ($ᵗ B32 : ProbComp B32) >>= fun dc =>
        g5Sent3 S h d.lpk d.lsk i d.n d.rho d.ctx dc (d.k (some dc))
          (r3State S d (piece0 S) 0 dc) c := by
  unfold g5Sent3
  simp only [pieceK, pieceD, pieceE, map_bind, worldRun_map, bind_map_left, Functor.map_map]

/-- **From the answer of round 3, a state in which a bad event holds is not won from.** -/
theorem g5Sent3_zero (n : ℕ) (rho : B32) (ctx : B64) (dc : B32) (oa : AdvProg S)
    (ls : LogState S) (c : WCache S) (hG : GuessInv S i n ls) (hb : LogBad S ls) :
    prEvent (g5Sent3 S h lpk lsk i n rho ctx dc oa ls c) = 0 := by
  rw [g5Sent3_eq]
  refine prEvent_bind_zero _ _ fun w hw => prEvent_bind_zero _ _ fun p _ => ?_
  have hw1 : w.1 ∈ support (runUntil (logImpl S h lpk lsk) (fun t _ => isRound4 S n t)
      oa ls) := mem_support_of_mem_support_simulateQ_run _ _ c hw
  exact logRest_zero S h lpk lsk i n _ _
    (guessInv_mapLog S i n n _ (setPiece_rank S p _) _
      (log_runUntil_guessInv S h lpk lsk i n _ oa ls hG w.1 hw1))
    (Or.inr (logBad_mono S (logLe_mapLog S n _ w.1.2).1
      (log_runUntil_bad S h lpk lsk _ oa ls hb w.1 hw1)))

/-- **After a round 3 in which a commitment did not open, the game is not won.** -/
theorem failCont_zero (n : ℕ) (k : Option B32 → AdvProg S) (ls : LogState S) (l : HLog S)
    (c : WCache S) (hG : GuessInv S i n ls) :
    prEvent ((fun a : LogRes S => winIdx S i a) <$>
      pieceK S h (Sum.inr (fun _ => failCont S h lpk lsk n k ls l), c)) = 0 := by
  simp only [pieceK, map_bind, Functor.map_map]
  refine prEvent_bind_zero _ _ fun kh _ => ?_
  have e : (fun a : LogRes S × WCache S => winIdx S i a.1) <$>
        worldRun S (failCont S h lpk lsk n k ls l) c =
      logSide S h lpk lsk i (k none) (setCer S ls n .failed l) c := by
    unfold failCont logSide
    rw [worldRun_bind, map_bind]
  refine Eq.trans (congrArg prEvent e) ?_
  refine logSide_zero S h lpk lsk i n _ _ c (guessInv_setCer S i n ls _ l hG ?_) (Or.inl ?_)
  · intro hl
    cases hl
  · exact Function.update_self _ _ _

/-- `atRound3` at a round 3 query of the ceremony `n` with round 2 answered there: the
check, and when it passes the matrix seed and the data of the hop. -/
theorem atRound3_sent2 (n : ℕ) (r' : Party → B32) (k' : Option B32 → AdvProg S)
    (ls : LogState S) (lpks : Party → S.PK) (ctx : B64) (kk r : B32) (cc : Party → B32)
    (hs : ls.hon.cer n = .sent2 lpks ctx kk r cc) :
    atRound3 S h lpk lsk n
        ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
          Stopped (World S + honestSpec S) (AdvOut S)), ls) =
      (simulateQ (logW S h)
          (commitROpens S ctx cc (Function.update r' h r))).run ls.log >>= fun ok =>
        if ok.1 = true then
          (simulateQ (logW S h) (hRho S ctx (Function.update r' h r))).run ok.2 >>=
            fun rho => pure (Sum.inl ⟨lpk, lsk, n, lpks, ctx, cc,
              Function.update r' h r, rho.1, k', { ls with log := rho.2 }⟩)
        else pure (Sum.inr fun _ => failCont S h lpk lsk n k' ls ok.2) := by
  have hv : round3View S n
      ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
        Stopped (World S + honestSpec S) (AdvOut S)), ls) =
      some ⟨r', k', lpks, ctx, kk, r, cc⟩ := by
    unfold round3View
    simp only [hs, ite_true]
  unfold atRound3
  rw [hv]

/-- A stopped run in which the ceremony `n` is at a fault is no round 3 query with round 2
answered. -/
theorem round3View_failed (n : ℕ) (z : LogStop S) (hf : z.2.hon.cer n = .failed) :
    round3View S n z = none := by
  unfold round3View
  split
  · rename_i hc
    rw [hf] at hc
    cases hc
  · rfl

/-- **Where the run did not stop at a round 3 query with round 2 answered**, the rest of
the last game is a private value and the rest of the game from the stopped run. -/
theorem g5r3_none (n : ℕ) (z : LogStop S) (c : WCache S) (hv : round3View S n z = none) :
    (worldRun S (atRound3 S h lpk lsk n z) c >>= fun x =>
        (fun a : LogRes S => winIdx S i a) <$> pieceK S h x) =
      ($ᵗ B32 : ProbComp B32) >>= fun kh =>
        logRest S h lpk lsk i ((z.1, mapLog S n (setPrivate S kh) z.2), c) := by
  unfold atRound3
  rw [hv]
  simp only [worldRun_pure, pure_bind, pieceK, map_bind, Functor.map_map, logRest_eq]

end Sides

end Group101Proof
