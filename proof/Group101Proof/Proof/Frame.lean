import Group101Proof.Proof.CutBudget

/-!
# The frame: a run does not read a value it is not asked to reveal

`Proof/Plan.md`, sections 6.3 and 7.4, part c. Between its commitment and its reveal the honest
party's state holds a hidden value: the random string in `sent1`, the private value in `sent1`
and `sent2`, the piece and its partial public key in `sent3`. The lemmas about hiding give the
second stage the state and not the hidden value. So each hop needs: the run from the state that
holds the value is the run from the state that holds another value in its place, with the
value put back at the end, as long as the run stops at the query that reveals it.

* `runUntil_frame`: the general statement, for any handler over an oracle computation. A map
  `f` on states that every step commutes with, on the states of an invariant and away from the
  stop, commutes with the run that stops.
* `realImpl_frame`: the case of the honest party, for a map `φ` on the state of one ceremony.
  What must be shown of `φ` is a statement about one step of that ceremony.
* `frame_string`, `frame_private`, `frame_piece`: the three hidden values of the ceremony.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

section Generic

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}

/-- **The frame, for any handler.** `f` is a map on states, `I` an invariant that every step
away from the stop keeps. If the rule for stopping does not see `f`, and every step away from
the stop commutes with `f`, then the run that stops commutes with `f`: from `f s` it is the run
from `s` with `f` applied to the state it ends in. -/
theorem runUntil_frame (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (stop : ι → σ → Bool) (f : σ → σ) (I : σ → Prop)
    (hstop : ∀ t s, I s → stop t (f s) = stop t s)
    (hstep : ∀ t s, I s → stop t s = false →
      (impl t).run (f s) = (fun w => (w.1, f w.2)) <$> (impl t).run s)
    (hI : ∀ t s, I s → stop t s = false → ∀ w ∈ support ((impl t).run s), I w.2)
    (oa : OracleComp spec α) (s : σ) (hs : I s) :
    runUntil impl stop oa (f s) =
      (fun z : Stopped spec α × σ => (z.1, f z.2)) <$> runUntil impl stop oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, runUntil_pure, map_pure]
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, hstop t s hs]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst, map_pure]
    · have hst' : stop t s = false := by simpa using hst
      rw [ite_eq_right hst, ite_eq_right hst, hstep t s hs hst', bind_map_left, map_bind]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw =>
        ih w.1 w.2 (hI t s hs hst' w hw)

/-- A map that fixes every possible outcome changes nothing. -/
theorem map_eq_self_of_support {β : Type} (mx : OracleComp spec' β) (f : β → β)
    (h : ∀ w ∈ support mx, f w = w) : f <$> mx = mx := by
  rw [map_eq_bind_pure_comp]
  refine (OracleComp.bind_congr_of_forall_mem_support mx fun w hw => ?_).trans (bind_pure mx)
  change pure (f w) = pure w
  rw [h w hw]

end Generic

open Statement

variable (S : Scheme)

/-! ## How far a ceremony has come -/

/-- How far a ceremony has come, as a number: the rounds sent, then 5 for a key and 6 for a
fault. -/
def cerRank : CerState S → ℕ
  | .idle => 0
  | .sent1 .. => 1
  | .sent2 .. => 2
  | .sent3 .. => 3
  | .sent4 .. => 4
  | .done .. => 5
  | .failed => 6

/-- **A step moves a ceremony on, or leaves it finished.** After a step of the honest party the
ceremony has come further, or it stands where it stood and that is at a key or at a fault. -/
theorem cerStep_rank (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S) (cs : CerState S) :
    ∀ out ∈ support (cerStep S h lpk lsk q cs),
      cerRank S cs < cerRank S out.2 ∨ (out.2 = cs ∧ 5 ≤ cerRank S cs) := by
  have refuse : ∀ (q : CerQuery S) (cs : CerState S),
      cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) →
      ∀ out ∈ support (cerStep S h lpk lsk q cs),
        cerRank S cs < cerRank S out.2 ∨ (out.2 = cs ∧ 5 ≤ cerRank S cs) := by
    intro q cs e out hout
    rw [e, support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    cases cs <;> simp [cerRank, CerState.afterRefusal]
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, s⟩
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case idle =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨ctx, -, x, -, rfl⟩ := hout
      simp [cerRank]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | ⟨lpks, ctx, k, r, cOwn⟩ | _ | _ | _ | _ | _
    case sent1 =>
      intro out hout
      simp only [cerStep, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      simp [cerRank]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | ⟨lpks, ctx, k, rOwn, c⟩ | _ | _ | _ | _
    case sent2 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff] at hout
      obtain ⟨o, -, hout⟩ := hout
      cases o <;>
        · simp only [support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          simp [cerRank]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | ⟨lpks, ctx, c, r, o⟩ | _ | _ | _
    case sent3 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨s, -, rfl⟩ := hout
      simp [cerRank]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | ⟨lpks, tr, o, sOwn⟩ | _ | _
    case sent4 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff] at hout
      obtain ⟨pk, -, hout⟩ := hout
      cases pk <;>
        · simp only [support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          simp [cerRank]
    all_goals exact refuse _ _ rfl

/-- A step never brings a ceremony back. -/
theorem cerStep_rank_le (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S)
    (cs : CerState S) :
    ∀ out ∈ support (cerStep S h lpk lsk q cs), cerRank S cs ≤ cerRank S out.2 := by
  intro out hout
  rcases cerStep_rank S h lpk lsk q cs out hout with hlt | ⟨he, -⟩
  · exact hlt.le
  · rw [he]

/-! ## The frame for the honest party -/

/-- A map on the state of the ceremony with the handle `n`, as a map on the honest party's
state. -/
def mapCer (n : ℕ) (φ : CerState S → CerState S) (st : HonestState S) : HonestState S :=
  { st with cer := Function.update st.cer n (φ (st.cer n)) }

/-- A signing step does not see a map on the state of a ceremony that keeps a key a key and
keeps how far the ceremony has come. -/
theorem signStep_mapCer (h : Party) (n : ℕ) (φ : CerState S → CerState S)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs)
    (hdone : ∀ ctx key, φ (.done ctx key) = .done ctx key)
    (n' : ℕ) (q : SignQuery S) (st : HonestState S) :
    signStep S h n' q (mapCer S n φ st) =
      (fun w : SignQuery.Out S q × HonestState S => (w.1, mapCer S n φ w.2)) <$>
        signStep S h n' q st := by
  by_cases hn : n' = n
  · subst hn
    have hcer : (mapCer S n' φ st).cer n' = φ (st.cer n') := by
      simp [mapCer]
    unfold signStep
    rw [hcer]
    rcases hst : st.cer n' with _ | _ | _ | _ | _ | ⟨ctx, key⟩ | _
    case done =>
      rw [hdone]
      simp only [map_bind, map_pure]
      rfl
    all_goals
      have hr := hrank (st.cer n')
      rw [hst] at hr
      rcases hφ : φ _ with _ | _ | _ | _ | _ | ⟨ctx, key⟩ | _ <;> rw [hφ] at hr <;>
        simp [cerRank] at hr
      simp only [map_pure]
  · have hcer : (mapCer S n φ st).cer n' = st.cer n' := by
      simp [mapCer, Function.update_of_ne hn]
    unfold signStep
    rw [hcer]
    rcases hst : st.cer n' with _ | _ | _ | _ | _ | ⟨ctx, key⟩ | _
    case done =>
      simp only [map_bind, map_pure]
      rfl
    all_goals simp only [map_pure]

/-- **The frame for the honest party.** `φ` is a map on the state of the ceremony `n` that
keeps how far the ceremony has come and keeps a key. `J` is an invariant of that ceremony's
state which its steps keep. The run stops by a rule `sc` on the query alone. If every step of
the ceremony `n` away from the stop, from a state of `J`, commutes with `φ`, then the run of
any program against the honest party that stops by `sc` commutes with `φ`. -/
theorem realImpl_frame (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (φ : CerState S → CerState S) (J : CerState S → Prop)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hrank : ∀ cs, cerRank S (φ cs) = cerRank S cs)
    (hdone : ∀ ctx key, φ (.done ctx key) = .done ctx key)
    (hJ : ∀ (q : CerQuery S) cs, q.handle = n → J cs →
      ∀ out ∈ support (cerStep S h lpk lsk q cs), J out.2)
    (hcer : ∀ (q : CerQuery S) cs, q.handle = n → J cs → sc (.inr (.inl q)) = false →
      cerStep S h lpk lsk q (φ cs) =
        (fun w : CerQuery.Out S q × CerState S => (w.1, φ w.2)) <$> cerStep S h lpk lsk q cs)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (st : HonestState S)
    (hst : J (st.cer n)) :
    runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa (mapCer S n φ st) =
      (fun z : Stopped (World S + honestSpec S) α × HonestState S =>
          (z.1, mapCer S n φ z.2)) <$>
        runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa st := by
  refine runUntil_frame (realImpl S h lpk lsk) (fun t _ => sc t) (mapCer S n φ)
    (fun st => J (st.cer n)) (fun _ _ _ => rfl) ?_ ?_ oa st hst
  · -- one step commutes with the map
    intro t st hJst hsc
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
  · -- the invariant of the ceremony is kept
    intro t st hJst hsc w hw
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

/-! ## The three hidden values of the ceremony -/

/-- Put a random string in the place of the honest party's own, where round 1 is sent and
round 2 is not. -/
def setString (r : B32) : CerState S → CerState S
  | .sent1 lpks ctx k _ c => .sent1 lpks ctx k r c
  | cs => cs

/-- Put a private value in the place of the honest party's own, where it is still held. -/
def setPrivate (k : B32) : CerState S → CerState S
  | .sent1 lpks ctx _ r c => .sent1 lpks ctx k r c
  | .sent2 lpks ctx _ r c => .sent2 lpks ctx k r c
  | cs => cs

/-- Put a piece and its partial public key in the place of the honest party's own, where
round 3 is sent and round 4 is not. -/
def setPiece (p : S.Piece) (t : S.Rk) : CerState S → CerState S
  | .sent3 lpks ctx c r o => .sent3 lpks ctx c r ⟨o.rho, p, t, o.d⟩
  | cs => cs

theorem setString_rank (r : B32) (cs : CerState S) :
    cerRank S (setString S r cs) = cerRank S cs := by
  cases cs <;> rfl

theorem setPrivate_rank (k : B32) (cs : CerState S) :
    cerRank S (setPrivate S k cs) = cerRank S cs := by
  cases cs <;> rfl

theorem setPiece_rank (p : S.Piece) (t : S.Rk) (cs : CerState S) :
    cerRank S (setPiece S p t cs) = cerRank S cs := by
  cases cs <;> rfl

theorem setString_of_rank (r : B32) (cs : CerState S) (h : 2 ≤ cerRank S cs) :
    setString S r cs = cs := by
  cases cs <;> first | rfl | simp [cerRank] at h

theorem setPrivate_of_rank (k : B32) (cs : CerState S) (h : 3 ≤ cerRank S cs) :
    setPrivate S k cs = cs := by
  cases cs <;> first | rfl | simp [cerRank] at h

theorem setPiece_of_rank (p : S.Piece) (t : S.Rk) (cs : CerState S) (h : 4 ≤ cerRank S cs) :
    setPiece S p t cs = cs := by
  cases cs <;> first | rfl | simp [cerRank] at h

/-- A step from a state far enough on commutes with a map that only changes earlier states. -/
theorem cerStep_map_of_fixed (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S)
    (cs : CerState S) (φ : CerState S → CerState S) (m : ℕ) (hm : m ≤ cerRank S cs)
    (hφ : ∀ cs', m ≤ cerRank S cs' → φ cs' = cs') :
    cerStep S h lpk lsk q (φ cs) =
      (fun w : CerQuery.Out S q × CerState S => (w.1, φ w.2)) <$> cerStep S h lpk lsk q cs := by
  rw [hφ cs hm]
  refine (map_eq_self_of_support _ _ fun w hw => ?_).symm
  rw [hφ w.2 (hm.trans (cerStep_rank_le S h lpk lsk q cs w hw))]

/-- **The frame of the honest random string.** From a state in which the ceremony `n` is
started, the run that stops at every round 2 query of that ceremony does not read the honest
party's random string of that ceremony: the run from the state with the string `r` in its
place is the run from the state as it is, with `r` put in at the end. -/
theorem frame_string (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (r : B32)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ c, sc (.inr (.inl (.round2 n c))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (st : HonestState S)
    (hst : 1 ≤ cerRank S (st.cer n)) :
    runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa (mapCer S n (setString S r) st) =
      (fun z : Stopped (World S + honestSpec S) α × HonestState S =>
          (z.1, mapCer S n (setString S r) z.2)) <$>
        runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa st := by
  refine realImpl_frame S h lpk lsk n (setString S r) (fun cs => 1 ≤ cerRank S cs) sc
    (setString_rank S r) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa st hst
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

/-- **The frame of the private value.** From a state in which the ceremony `n` is started, the
run that stops at every round 3 query of that ceremony does not read the honest party's
private value of that ceremony. -/
theorem frame_private (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (k : B32)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ r, sc (.inr (.inl (.round3 n r))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (st : HonestState S)
    (hst : 1 ≤ cerRank S (st.cer n)) :
    runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa (mapCer S n (setPrivate S k) st) =
      (fun z : Stopped (World S + honestSpec S) α × HonestState S =>
          (z.1, mapCer S n (setPrivate S k) z.2)) <$>
        runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa st := by
  refine realImpl_frame S h lpk lsk n (setPrivate S k) (fun cs => 1 ≤ cerRank S cs) sc
    (setPrivate_rank S k) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa st hst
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

/-- **The frame of the honest piece.** From a state in which the ceremony `n` has passed
round 3, the run that stops at every round 4 query of that ceremony does not read the honest
party's piece or its partial public key. -/
theorem frame_piece (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (p : S.Piece) (t : S.Rk)
    (sc : (World S + honestSpec S).Domain → Bool)
    (hsc : ∀ d, sc (.inr (.inl (.round4 n d))) = true)
    {α : Type} (oa : OracleComp (World S + honestSpec S) α) (st : HonestState S)
    (hst : 3 ≤ cerRank S (st.cer n)) :
    runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa (mapCer S n (setPiece S p t) st) =
      (fun z : Stopped (World S + honestSpec S) α × HonestState S =>
          (z.1, mapCer S n (setPiece S p t) z.2)) <$>
        runUntil (realImpl S h lpk lsk) (fun t _ => sc t) oa st := by
  refine realImpl_frame S h lpk lsk n (setPiece S p t) (fun cs => 3 ≤ cerRank S cs) sc
    (setPiece_rank S p t) (fun _ _ => rfl)
    (fun q cs _ hJ out hout => hJ.trans (cerStep_rank_le S h lpk lsk q cs out hout))
    ?_ oa st hst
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
