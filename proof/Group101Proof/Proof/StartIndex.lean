import Group101Proof.Proof.Extraction

/-!
# A ceremony is named by its place among the start queries

`Proof/Plan.md`, hop G8 and section 6.3, "The cut". The reduction guesses one of the at most
`nC` start queries, and the adversary names a ceremony by a handle of its choice. Here the two
are tied: the record kept beside the real game gives every ceremony the number of the start
query that opened it.

`recorded_run_start_index`: in a run that starts at most `nC` ceremonies, every ceremony that
the honest party is in or has finished (round 1 sent and no fault) was opened by a start query
whose number is below `nC`. A forgery names a ceremony that passed round 5, so it names a
start query below `nC`: the guess of the reduction can be right.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The record: for each handle, the number of the start query that opened its ceremony, and
the number of start queries so far. -/
structure StartRec where
  /-- The number of the start query that opened the ceremony with a handle. -/
  idx : ℕ → Option ℕ
  /-- The start queries so far. -/
  starts : ℕ

/-- Whether the honest party is in a ceremony or has finished it: round 1 sent, and no
fault. -/
def cerLive : CerState S → Bool
  | .idle => false
  | .failed => false
  | _ => true

/-- Whether a ceremony is not started. -/
def cerUnopened : CerState S → Bool
  | .idle => true
  | _ => false

/-- The record after a ceremony query, from where the ceremony stood: a start query is counted,
and it gives its number to the handle when the ceremony was not started. -/
def startAdd (rec : StartRec) (q : CerQuery S) (cs : CerState S) : StartRec :=
  if cerIsStart S q = true then
    ⟨if cerUnopened S cs = true then Function.update rec.idx q.handle (some rec.starts)
      else rec.idx, rec.starts + 1⟩
  else rec

/-- The update of the record: only ceremony queries change it. -/
def startUpdate : (t : (World S + honestSpec S).Domain) →
    HonestState S × WCache S → (World S + honestSpec S).Range t →
    HonestState S × WCache S → StartRec → StartRec
  | .inr (.inl q), s, _, _, rec => startAdd S rec q (s.1.cer q.handle)
  | _, _, _, _, rec => rec

/-- **A ceremony the honest party is in was in before, or was just opened by a start query.** -/
theorem cerStep_live (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S) (cs : CerState S) :
    ∀ out ∈ support (cerStep S h lpk lsk q cs), cerLive S out.2 = true →
      cerLive S cs = true ∨ (cerIsStart S q = true ∧ cerUnopened S cs = true) := by
  have refuse : ∀ (q : CerQuery S) (cs : CerState S),
      cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) →
      ∀ out ∈ support (cerStep S h lpk lsk q cs), cerLive S out.2 = true →
        cerLive S cs = true ∨ (cerIsStart S q = true ∧ cerUnopened S cs = true) := by
    intro q cs e out hout
    rw [e, support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    cases cs <;> simp [cerLive, CerState.afterRefusal]
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, s⟩
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case idle => exact fun _ _ _ => Or.inr ⟨rfl, rfl⟩
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case sent1 => exact fun _ _ _ => Or.inl rfl
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case sent2 => exact fun _ _ _ => Or.inl rfl
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case sent3 => exact fun _ _ _ => Or.inl rfl
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case sent4 => exact fun _ _ _ => Or.inl rfl
    all_goals exact refuse _ _ rfl

/-- The invariant: every ceremony the honest party is in has the number of a start query that
was asked. -/
def StartInv (s : (HonestState S × WCache S) × StartRec) : Prop :=
  ∀ n, cerLive S (s.1.1.cer n) = true → ∃ i, s.2.idx n = some i ∧ i < s.2.starts

/-- The invariant after a ceremony step. -/
theorem startInv_cer (st : HonestState S) (c c' : WCache S) (rec : StartRec) (q : CerQuery S)
    (cs' : CerState S)
    (hlive : cerLive S cs' = true →
      cerLive S (st.cer q.handle) = true ∨
        (cerIsStart S q = true ∧ cerUnopened S (st.cer q.handle) = true))
    (hJ : StartInv S ((st, c), rec)) :
    StartInv S ((({ st with cer := Function.update st.cer q.handle cs' } : HonestState S), c'),
      startAdd S rec q (st.cer q.handle)) := by
  intro n hn
  have hn' : cerLive S (Function.update st.cer q.handle cs' n) = true := hn
  by_cases hq : cerIsStart S q = true
  · -- a start query: the count grows, and a ceremony that was not started gets its number
    have hadd : startAdd S rec q (st.cer q.handle) =
        ⟨if cerUnopened S (st.cer q.handle) = true then
            Function.update rec.idx q.handle (some rec.starts) else rec.idx, rec.starts + 1⟩ := by
      unfold startAdd
      rw [ite_eq_left hq]
    rw [hadd]
    by_cases hidle : cerUnopened S (st.cer q.handle) = true
    · by_cases hnq : n = q.handle
      · subst hnq
        exact ⟨rec.starts, by simp [hidle], Nat.lt_succ_self _⟩
      · rw [Function.update_of_ne hnq] at hn'
        obtain ⟨i, hi, hlt⟩ := hJ n hn'
        refine ⟨i, ?_, Nat.lt_succ_of_lt hlt⟩
        change (if cerUnopened S (st.cer q.handle) = true then
          Function.update rec.idx q.handle (some rec.starts) else rec.idx) n = some i
        rw [ite_eq_left hidle, Function.update_of_ne hnq]
        exact hi
    · have hold : cerLive S (st.cer n) = true := by
        by_cases hnq : n = q.handle
        · subst hnq
          rw [Function.update_self] at hn'
          rcases hlive hn' with hl | ⟨-, hi⟩
          · exact hl
          · exact absurd hi hidle
        · rwa [Function.update_of_ne hnq] at hn'
      obtain ⟨i, hi, hlt⟩ := hJ n hold
      refine ⟨i, ?_, Nat.lt_succ_of_lt hlt⟩
      change (if cerUnopened S (st.cer q.handle) = true then
        Function.update rec.idx q.handle (some rec.starts) else rec.idx) n = some i
      rw [ite_eq_right hidle]
      exact hi
  · -- any other query: the record stays, and no ceremony is opened
    have hadd : startAdd S rec q (st.cer q.handle) = rec := by
      unfold startAdd
      rw [ite_eq_right hq]
    rw [hadd]
    have hold : cerLive S (st.cer n) = true := by
      by_cases hnq : n = q.handle
      · subst hnq
        rw [Function.update_self] at hn'
        rcases hlive hn' with hl | ⟨hs, -⟩
        · exact hl
        · exact absurd hs hq
      · rwa [Function.update_of_ne hnq] at hn'
    exact hJ n hold

/-- The count of start queries after a ceremony query. -/
theorem startAdd_starts (rec : StartRec) (q : CerQuery S) (cs : CerState S) :
    (startAdd S rec q cs).starts =
      rec.starts + if isCeremonyStart S (Sum.inr (Sum.inl q)) = true then 1 else 0 := by
  cases q <;> rfl

/-- One step of the game with any record: the honest party's step run with the table, then the
update of the record. -/
theorem recorded_step_eq {ρ : Type} (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (upd : (t : (World S + honestSpec S).Domain) → HonestState S × WCache S →
      (World S + honestSpec S).Range t → HonestState S × WCache S → ρ → ρ)
    (t : (World S + honestSpec S).Domain) (st : HonestState S) (c : WCache S) (rec : ρ) :
    ((withRecord (gameImpl S h lpk lsk) upd) t).run ((st, c), rec) =
      worldRun S ((realImpl S h lpk lsk t).run st) c >>= fun p =>
        pure (p.1.1, ((p.1.2, p.2), upd t (st, c) p.1.1 (p.1.2, p.2) rec)) := by
  rw [withRecord_run, gameImpl_step, bind_map_left]

/-- **One step keeps the invariant and counts a start query once.** -/
theorem start_index_step (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (s : (HonestState S × WCache S) × StartRec)
    (hJ : StartInv S s) :
    ∀ w ∈ support (((withRecord (gameImpl S h lpk lsk) (startUpdate S)) t).run s),
      StartInv S w.2 ∧
        w.2.2.starts = s.2.starts + if isCeremonyStart S t = true then 1 else 0 := by
  obtain ⟨⟨st, c⟩, rec⟩ := s
  intro w hw
  rw [recorded_step_eq] at hw
  obtain ⟨p, hp, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  have hx : p.1 ∈ support ((realImpl S h lpk lsk t).run st) :=
    mem_support_of_mem_support_simulateQ_run _ _ c hp
  rcases t with w' | q | ⟨n, q⟩
  · have e : (realImpl S h lpk lsk (Sum.inl w')).run st =
        (liftM ((World S).query w') : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    rw [e] at hx
    obtain ⟨u, -, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
    rw [support_pure, Set.mem_singleton_iff] at hx
    refine ⟨?_, rfl⟩
    intro n hn
    have hn' : cerLive S (p.1.2.cer n) = true := hn
    rw [hx] at hn'
    exact hJ n hn'
  · rw [realImpl_apply_cer] at hx
    obtain ⟨ac, hac, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
    erw [support_pure, Set.mem_singleton_iff] at hx
    refine ⟨?_, startAdd_starts S rec q (st.cer q.handle)⟩
    have key := startInv_cer S st c p.2 rec q ac.2
      (cerStep_live S h lpk lsk q (st.cer q.handle) ac hac) hJ
    intro n hn
    have hn' : cerLive S (p.1.2.cer n) = true := hn
    rw [hx] at hn'
    exact key n hn'
  · have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n, q)))).run st = signStep S h n q st :=
      rfl
    rw [e] at hx
    have hcer := signStep_cer S h n q st hx
    refine ⟨?_, rfl⟩
    intro m hm
    have hm' : cerLive S (p.1.2.cer m) = true := hm
    rw [hcer] at hm'
    exact hJ m hm'

/-- The invariant and the count of start queries, through a whole run. -/
theorem start_index_run (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {nC : ℕ}
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : (HonestState S × WCache S) × StartRec) (hJ : StartInv S s) :
    ∀ z ∈ support ((simulateQ (withRecord (gameImpl S h lpk lsk) (startUpdate S)) oa).run s),
      StartInv S z.2 ∧ z.2.2.starts ≤ s.2.starts + nC := by
  induction oa using OracleComp.inductionOn generalizing nC s with
  | pure a =>
    intro z hz
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hJ, Nat.le_add_right _ _⟩
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at hC
    have hrun : (simulateQ (withRecord (gameImpl S h lpk lsk) (startUpdate S))
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k)).run s =
        ((withRecord (gameImpl S h lpk lsk) (startUpdate S)) t).run s >>= fun w =>
          (simulateQ (withRecord (gameImpl S h lpk lsk) (startUpdate S)) (k w.1)).run w.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [hrun] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hJw, hsw⟩ := start_index_step S h lpk lsk t s hJ w hw
    obtain ⟨hJz, hsz⟩ := ih w.1 (hC.2 w.1) w.2 hJw z hz
    refine ⟨hJz, ?_⟩
    by_cases hp : isCeremonyStart S t = true
    · have hpos : 0 < nC := hC.1.resolve_left (not_not.mpr hp)
      rw [ite_eq_left hp] at hsw hsz
      omega
    · rw [ite_eq_right hp] at hsw hsz
      omega

/-- **Every ceremony the honest party is in was opened by a start query below `nC`.** A program
that starts at most `nC` ceremonies is run against the honest party and the table, with the
record of the start queries, from the start. At the end, every ceremony in which round 1 was
sent and no fault occurred, and so every ceremony that passed round 5, has the number of the
start query that opened it, and that number is below `nC`. -/
theorem recorded_run_start_index (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {nC : ℕ}
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC) (c : WCache S) :
    ∀ z ∈ support ((simulateQ (withRecord (gameImpl S h lpk lsk) (startUpdate S)) oa).run
        ((HonestState.init S, c), ⟨fun _ => none, 0⟩)),
      ∀ n, cerLive S (z.2.1.1.cer n) = true → ∃ i, z.2.2.idx n = some i ∧ i < nC := by
  intro z hz n hn
  obtain ⟨hJ, hs⟩ := start_index_run S h lpk lsk oa hC
    ((HonestState.init S, c), ⟨fun _ => none, 0⟩) (fun n hn => by cases hn) z hz
  obtain ⟨i, hi, hlt⟩ := hJ n hn
  exact ⟨i, hi, by
    have hs' : z.2.2.starts ≤ 0 + nC := hs
    omega⟩

end Group101Proof
