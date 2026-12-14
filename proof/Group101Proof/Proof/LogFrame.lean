import Group101Proof.Proof.LogBudget

/-!
# The cuts and the frames of the game with the list

`Proof/Plan.md`, section 8, finding F9, and section 9. The hops for the guessed ceremony cut
the run of the game at the start query of a stated number and at the round 2, round 3 and
round 4 queries of the ceremony that query opened, and between two cuts the run must not read
the hidden value. Here are the rules for stopping, the cuts, and the frames of
`Proof/Frame.lean` for the game with the list.

* `stopStart i`: stop at the start query that comes when `i` start queries were asked.
  `isRound2 n`, `isRound3 n`, `isRound4 n`: the round 2, round 3 and round 4 queries of the
  ceremony with the handle `n`.
* `log_cut`, `resume_cut`: a run is the run cut by any rule, taken up again; and what is taken
  up again can be cut by another rule after the query it stopped at is answered.
* `realImpl_step_mapCer`, `realImpl_step_keeps`: one step of the honest party commutes with a
  map on the state of one ceremony, and keeps an invariant of that ceremony.
* `logImpl_frame`: the frame for the game with the list. `log_frame_string`,
  `log_frame_private`, `log_frame_piece`: the three hidden values.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type} {m : Type → Type} [Monad m]
  [LawfulMonad m]

/-- **What is taken up again can be cut again.** A run that stopped at a query answers it and
runs on; the rest is the run cut by any other rule, taken up again. -/
theorem resume_cut (impl : QueryImpl spec (StateT σ m)) (stop' : ι → σ → Bool) (t : ι)
    (k : spec.Range t → OracleComp spec α) (s : σ) :
    resume impl ((Sum.inr ⟨t, k⟩ : Stopped spec α), s) =
      (impl t).run s >>= fun w => runUntil impl stop' (k w.1) w.2 >>= resume impl := by
  change (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s = _
  rw [simulateQ_run_query_bind]
  exact bind_congr fun w => (runUntil_resume impl stop' (k w.1) w.2).symm

end Generic

variable (S : Scheme)

/-! ## The rules for stopping -/

/-- **Stop at the start query of number `i`**: a start query asked when `i` start queries were
asked before it. -/
def stopStart (i : ℕ) : (World S + honestSpec S).Domain → LogState S → Bool
  | .inr (.inl (.start ..)), s => decide (s.sr.starts = i)
  | _, _ => false

/-- The round 2 queries of the ceremony with the handle `n`. -/
def isRound2 (n : ℕ) : (World S + honestSpec S).Domain → Bool
  | .inr (.inl (.round2 m _)) => decide (m = n)
  | _ => false

/-- The round 3 queries of the ceremony with the handle `n`. -/
def isRound3 (n : ℕ) : (World S + honestSpec S).Domain → Bool
  | .inr (.inl (.round3 m _)) => decide (m = n)
  | _ => false

/-- The round 4 queries of the ceremony with the handle `n`. -/
def isRound4 (n : ℕ) : (World S + honestSpec S).Domain → Bool
  | .inr (.inl (.round4 m _)) => decide (m = n)
  | _ => false

theorem isRound2_self (n : ℕ) (c : Party → B32) :
    isRound2 S n (Sum.inr (Sum.inl (.round2 n c))) = true := by
  simp [isRound2]

theorem isRound3_self (n : ℕ) (r : Party → B32) :
    isRound3 S n (Sum.inr (Sum.inl (.round3 n r))) = true := by
  simp [isRound3]

theorem isRound4_self (n : ℕ) (d : Party → B32) :
    isRound4 S n (Sum.inr (Sum.inl (.round4 n d))) = true := by
  simp [isRound4]

/-- **The cut.** A run of the game with the list is the run that stops by any rule, taken up
again. -/
theorem log_cut (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S) :
    (simulateQ (logImpl S h lpk lsk) oa).run s =
      runUntil (logImpl S h lpk lsk) stop oa s >>= resume (logImpl S h lpk lsk) :=
  (runUntil_resume (logImpl S h lpk lsk) stop oa s).symm

/-! ## One step of the honest party and a map on the state of one ceremony -/

/-- **One step of the honest party commutes with a map on the state of one ceremony**, when
the map keeps how far the ceremony has come and keeps a key, and commutes with the steps of
that ceremony away from the stop, on the states of an invariant. -/
theorem realImpl_step_mapCer (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (φ : CerState S → CerState S) (J : CerState S → Prop)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs)
    (hdone : ∀ ctx key, φ (.done ctx key) = .done ctx key)
    (hcer : ∀ (q : CerQuery S) cs, q.handle = n → J cs → sc (.inr (.inl q)) = false →
      cerStep S h lpk lsk q (φ cs) =
        (fun w : CerQuery.Out S q × CerState S => (w.1, φ w.2)) <$> cerStep S h lpk lsk q cs)
    (t : (World S + honestSpec S).Domain) (st : HonestState S) (hJst : J (st.cer n))
    (hsc : sc t = false) :
    (realImpl S h lpk lsk t).run (mapCer S n φ st) =
      (fun w : (World S + honestSpec S).Range t × HonestState S => (w.1, mapCer S n φ w.2)) <$>
        (realImpl S h lpk lsk t).run st := by
  rcases t with w | q | ⟨n', q⟩
  · have e : ∀ st' : HonestState S, (realImpl S h lpk lsk (Sum.inl w)).run st' =
        (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u => pure (u, st') :=
      fun _ => rfl
    rw [e, e, map_bind]
    rfl
  · change (cerStep S h lpk lsk q ((mapCer S n φ st).cer q.handle) >>= fun ac =>
        (pure (ac.1, ({ mapCer S n φ st with
          cer := Function.update (mapCer S n φ st).cer q.handle ac.2 } : HonestState S)) :
          OracleComp (World S) (CerQuery.Out S q × HonestState S))) =
      (fun w : CerQuery.Out S q × HonestState S => (w.1, mapCer S n φ w.2)) <$>
        (cerStep S h lpk lsk q (st.cer q.handle) >>= fun ac =>
          (pure (ac.1, ({ st with cer := Function.update st.cer q.handle ac.2 } :
            HonestState S)) : OracleComp (World S) (CerQuery.Out S q × HonestState S)))
    rw [map_bind]
    by_cases hq : q.handle = n
    · have hc : (mapCer S n φ st).cer q.handle = φ (st.cer q.handle) := by
        rw [hq]
        simp [mapCer]
      rw [hc, hcer q (st.cer q.handle) hq (hq ▸ hJst) hsc, bind_map_left]
      refine bind_congr fun ac => ?_
      rw [map_pure]
      congr 2
      subst hq
      simp [mapCer]
    · have hc : (mapCer S n φ st).cer q.handle = st.cer q.handle := by
        simp [mapCer, Function.update_of_ne hq]
      rw [hc]
      refine bind_congr fun ac => ?_
      rw [map_pure]
      congr 2
      have hn : n ≠ q.handle := fun e => hq e.symm
      simp [mapCer, Function.update_of_ne hn, Function.update_comm hn]
  · exact signStep_mapCer S h n φ hrank hdone n' q st

/-- **One step of the honest party keeps an invariant of one ceremony** that the steps of that
ceremony keep. -/
theorem realImpl_step_keeps (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (J : CerState S → Prop)
    (hJ : ∀ (q : CerQuery S) cs, q.handle = n → J cs →
      ∀ out ∈ support (cerStep S h lpk lsk q cs), J out.2)
    (t : (World S + honestSpec S).Domain) (st : HonestState S) (hJst : J (st.cer n)) :
    ∀ w ∈ support ((realImpl S h lpk lsk t).run st), J (w.2.cer n) := by
  intro w hw
  rcases t with w' | q | ⟨n', q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run st =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    rw [e] at hw
    obtain ⟨u, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact hJst
  · rw [realImpl_apply_cer] at hw
    obtain ⟨ac, hac, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    erw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    by_cases hq : q.handle = n
    · subst hq
      change J (Function.update st.cer q.handle ac.2 q.handle)
      rw [Function.update_self]
      exact hJ q _ rfl hJst ac hac
    · have hn : n ≠ q.handle := fun e => hq e.symm
      change J (Function.update st.cer q.handle ac.2 n)
      rw [Function.update_of_ne hn]
      exact hJst
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n', q)))).run st =
        signStep S h n' q st := rfl
    rw [e] at hw
    have hcer' := signStep_cer S h n' q st hw
    change J (w.2.cer n)
    rw [hcer']
    exact hJst

/-! ## The frame for the game with the list -/

/-- A map on the state of the ceremony with the handle `n`, as a map on the state of the game
with the list. The list and the counts stay. -/
def mapLog (n : ℕ) (φ : CerState S → CerState S) (s : LogState S) : LogState S :=
  { s with hon := mapCer S n φ s.hon }

/-- Whether a ceremony is not started is read from how far it has come. -/
theorem cerUnopened_of_rank {a b : CerState S} (hab : cerRank S a = cerRank S b) :
    cerUnopened S a = cerUnopened S b := by
  cases a <;> cases b <;> simp [cerRank] at hab <;> rfl

/-- A map on one ceremony that keeps how far it has come keeps it for every handle. -/
theorem mapCer_rank (n : ℕ) (φ : CerState S → CerState S)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs) (st : HonestState S) (m : ℕ) :
    cerRank S ((mapCer S n φ st).cer m) = cerRank S (st.cer m) := by
  by_cases hm : m = n
  · subst hm
    simp [mapCer, hrank]
  · simp [mapCer, Function.update_of_ne hm]

/-- The record of the start queries reads only whether the ceremony is started. -/
theorem startAdd_of_rank (rec : StartRec) (q : CerQuery S) {a b : CerState S}
    (hab : cerRank S a = cerRank S b) : startAdd S rec q a = startAdd S rec q b := by
  unfold startAdd
  rw [cerUnopened_of_rank S hab]

/-- Bringing the state up to date commutes with a map on one ceremony that keeps how far it
has come. -/
theorem logAfter_mapLog (h : Party) (n : ℕ) (φ : CerState S → CerState S)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs)
    (t : (World S + honestSpec S).Domain) (s : LogState S) (hon' : HonestState S)
    (l' : HLog S) :
    logAfter S h t (mapLog S n φ s) (mapCer S n φ hon') l' =
      mapLog S n φ (logAfter S h t s hon' l') := by
  rcases t with w | q | sq
  · rfl
  · change (⟨mapCer S n φ hon', startAdd S s.sr q ((mapCer S n φ s.hon).cer q.handle), l',
        logVals S h l' s.vals q (cerRank S ((mapCer S n φ s.hon).cer q.handle))
          (cerRank S ((mapCer S n φ hon').cer q.handle))⟩ : LogState S) =
      ⟨mapCer S n φ hon', startAdd S s.sr q (s.hon.cer q.handle), l',
        logVals S h l' s.vals q (cerRank S (s.hon.cer q.handle))
          (cerRank S (hon'.cer q.handle))⟩
    rw [mapCer_rank S n φ hrank s.hon, mapCer_rank S n φ hrank hon',
      startAdd_of_rank S s.sr q (mapCer_rank S n φ hrank s.hon q.handle)]
  · rfl

/-- Writing to the list, for a program that ends by applying a function. -/
theorem logW_run_map (h : Party) {α β : Type} (f : α → β) (x : OracleComp (World S) α) (l : HLog S) :
    (simulateQ (logW S h) (f <$> x)).run l =
      (fun p : α × HLog S => (f p.1, p.2)) <$> (simulateQ (logW S h) x).run l := by
  rw [map_eq_bind_pure_comp, logW_run_bind, map_eq_bind_pure_comp]
  rfl

/-- **The frame for the game with the list.** Under the hypotheses of `realImpl_frame`, the run
of any program against the honest party with the list that stops by a rule `sc` on the query
alone commutes with the map `φ` on the state of the ceremony `n`. -/
theorem logImpl_frame (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (φ : CerState S → CerState S) (J : CerState S → Prop)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs)
    (hdone : ∀ ctx key, φ (.done ctx key) = .done ctx key)
    (hJ : ∀ (q : CerQuery S) cs, q.handle = n → J cs →
      ∀ out ∈ support (cerStep S h lpk lsk q cs), J out.2)
    (hcer : ∀ (q : CerQuery S) cs, q.handle = n → J cs → sc (.inr (.inl q)) = false →
      cerStep S h lpk lsk q (φ cs) =
        (fun w : CerQuery.Out S q × CerState S => (w.1, φ w.2)) <$> cerStep S h lpk lsk q cs)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : J (s.hon.cer n)) :
    runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa (mapLog S n φ s) =
      (fun z : Stopped (World S + honestSpec S) α × LogState S =>
          (z.1, mapLog S n φ z.2)) <$>
        runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa s := by
  refine runUntil_frame (logImpl S h lpk lsk) (fun t _ => sc t) (mapLog S n φ)
    (fun s => J (s.hon.cer n)) (fun _ _ _ => rfl) ?_ ?_ oa s hs
  · intro t s hJs hsc
    rw [logImpl_apply, logImpl_apply]
    change (simulateQ (logW S h) ((realImpl S h lpk lsk t).run (mapCer S n φ s.hon))).run s.log >>=
      _ = _
    rw [realImpl_step_mapCer S h lpk lsk n φ J sc hrank hdone hcer t s.hon hJs hsc,
      logW_run_map, bind_map_left, map_bind]
    refine bind_congr fun w => ?_
    rw [map_pure]
    change (pure (w.1.1, logAfter S h t (mapLog S n φ s) (mapCer S n φ w.1.2) w.2) :
      OracleComp (World S) _) = _
    rw [logAfter_mapLog S h n φ hrank]
  · intro t s hJs _ w hw
    rw [logImpl_apply] at hw
    obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    change J ((logAfter S h t s y.1.2 y.2).hon.cer n)
    rw [logAfter_hon]
    exact realImpl_step_keeps S h lpk lsk n J hJ t s.hon hJs y.1
      (mem_support_of_mem_support_simulateQ_run _ _ s.log hy)

/-! ## The three hidden values of the ceremony -/

/-- **The frame of the honest random string, for the game with the list.** From a state in
which the ceremony `n` is started, the run that stops at every round 2 query of that ceremony
does not read the honest party's random string of that ceremony. -/
theorem log_frame_string (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (r : B32)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ c, sc (.inr (.inl (.round2 n c))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : 1 ≤ cerRank S (s.hon.cer n)) :
    runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa (mapLog S n (setString S r) s) =
      (fun z : Stopped (World S + honestSpec S) α × LogState S =>
          (z.1, mapLog S n (setString S r) z.2)) <$>
        runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa s := by
  refine logImpl_frame S h lpk lsk n (setString S r) (fun cs => 1 ≤ cerRank S cs) sc
    (setString_rank S r) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa s hs
  intro q cs hq hJ hsc'
  rcases cs with _ | ⟨lpks, ctx, k, r', c⟩ | _ | _ | _ | _ | _
  case idle => simp [cerRank] at hJ
  case sent1 =>
    rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, s⟩
    case round2 =>
      have hm : m = n := hq
      subst hm
      rw [hsc] at hsc'
      cases hsc'
    all_goals rfl
  all_goals
    exact cerStep_map_of_fixed S h lpk lsk q _ _ 2 (by simp [cerRank])
      (setString_of_rank S r)

/-- **The frame of the private value, for the game with the list.** From a state in which the
ceremony `n` is started, the run that stops at every round 3 query of that ceremony does not
read the honest party's private value of that ceremony. -/
theorem log_frame_private (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (k : B32)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ r, sc (.inr (.inl (.round3 n r))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : 1 ≤ cerRank S (s.hon.cer n)) :
    runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa (mapLog S n (setPrivate S k) s) =
      (fun z : Stopped (World S + honestSpec S) α × LogState S =>
          (z.1, mapLog S n (setPrivate S k) z.2)) <$>
        runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa s := by
  refine logImpl_frame S h lpk lsk n (setPrivate S k) (fun cs => 1 ≤ cerRank S cs) sc
    (setPrivate_rank S k) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa s hs
  intro q cs hq hJ hsc'
  rcases cs with _ | ⟨lpks, ctx, k', r', c⟩ | ⟨lpks, ctx, k', r', c⟩ | _ | _ | _ | _
  case idle => simp [cerRank] at hJ
  case sent1 =>
    rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, s⟩
    all_goals rfl
  case sent2 =>
    rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t, s⟩
    case round3 =>
      have hm : m = n := hq
      subst hm
      rw [hsc] at hsc'
      cases hsc'
    all_goals rfl
  all_goals
    exact cerStep_map_of_fixed S h lpk lsk q _ _ 3 (by simp [cerRank])
      (setPrivate_of_rank S k)

/-- **The frame of the honest piece, for the game with the list.** From a state in which the
ceremony `n` has passed round 3, the run that stops at every round 4 query of that ceremony
does not read the honest party's piece or its partial public key. -/
theorem log_frame_piece (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (p : S.Piece)
    (t : S.Rk) (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ d, sc (.inr (.inl (.round4 n d))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : 3 ≤ cerRank S (s.hon.cer n)) :
    runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa (mapLog S n (setPiece S p t) s) =
      (fun z : Stopped (World S + honestSpec S) α × LogState S =>
          (z.1, mapLog S n (setPiece S p t) z.2)) <$>
        runUntil (logImpl S h lpk lsk) (fun t _ => sc t) oa s := by
  refine logImpl_frame S h lpk lsk n (setPiece S p t) (fun cs => 3 ≤ cerRank S cs) sc
    (setPiece_rank S p t) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa s hs
  intro q cs hq hJ hsc'
  rcases cs with _ | _ | _ | ⟨lpks, ctx, c, r, o⟩ | _ | _ | _
  case idle => simp [cerRank] at hJ
  case sent1 => simp [cerRank] at hJ
  case sent2 => simp [cerRank] at hJ
  case sent3 =>
    rcases q with ⟨m, cid, group, lpks'⟩ | ⟨m, c'⟩ | ⟨m, r''⟩ | ⟨m, d⟩ | ⟨m, t', s⟩
    case round4 =>
      have hm : m = n := hq
      subst hm
      rw [hsc] at hsc'
      cases hsc'
    all_goals rfl
  all_goals
    exact cerStep_map_of_fixed S h lpk lsk q _ _ 4 (by simp [cerRank])
      (setPiece_of_rank S p t)

end Group101Proof
