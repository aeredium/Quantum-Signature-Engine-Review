import Group101Proof.Sim.G4RelR2F

/-!
# The game G3 against the game G4, up to three events of the game G4a with marks

`Sim/Plan.md`, section 5, game G4, goal E3. Every kind of step of the game G4a with marks
and of the game G4 keeps the relation `Rel4` of the two states while they make the same
draws, until the state of G4a is bad (`Bad4m`): its flag is raised, or `ValClash` holds, or
a mark is set. A bad state stays bad. So the two runs compare, and with the equality of the
game G4a and the game G3 on the outcome and the flag, the game G3 is won with its flag down
at most as often as the game G4 is won with its flag down, plus the probabilities of three
events of the run `g4mRun`: a mark of a slot is set, a mark of an attempt is set, and
`ValClash` holds with the flag down.

* `BadA.setKey`, `Bad4m.step`, `sign4a_badA_of_not_round2`, `round2M_bad`, `implM_bad`,
  `implM_run_bad`: a bad state stays bad at every step of the game G4a with marks;
* `implM_step_rel`: every query of the adversary keeps the relation;
* `g4m_rel`: the two runs compare;
* `g4m_good_le_g4`: the game G4a with marks, won in a state that is not bad, against G4;
* `g3_le_g4_add_events`: **the theorem**.

No hypothesis is used. The three events are not bounded here.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## A bad state stays bad -/

/-- A bad state stays bad when the signer is told the key. -/
theorem BadA.setKey {X : G3St H} (hX : BadA X) (k : SimKey S) : BadA (X.setKey k) := by
  rcases hX with hf | hc
  · exact Or.inl hf
  · exact Or.inr (hc.mono rfl fun _ hv => hv)

/-- A bad state with marks stays bad along a step that keeps a bad state bad and leaves the
marks. -/
theorem Bad4m.step {y y' : G3St H} {a : G4Aux S} (hb : Bad4m y a) (hstep : BadA y → BadA y') :
    Bad4m y' a := by
  rcases hb with hf | hv | h3
  · exact Bad4m.of_badA (hstep (Or.inl hf)) a
  · exact Bad4m.of_badA (hstep (Or.inr hv)) a
  · exact Or.inr (Or.inr h3)

variable (H)

/-- A signing query of G4a that is no `round2` keeps a bad state bad. -/
theorem sign4a_badA_of_not_round2 (p : S.Piece) (q : SignQuery S)
    (hq : ∀ sid cmt, q ≠ .round2 sid cmt) (y : G3St H) (hy : BadA y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign4a H true p q y)) :
    BadA z.2 := by
  cases q with
  | round2 sid cmt => exact absurd rfl (hq sid cmt)
  | start sid msg ctx => exact sign3_open_badA H p _ rfl y hy z hz
  | next sid => exact sign3_open_badA H p _ rfl y hy z hz
  | round3 sid w => exact round3B_badA H p sid w y hy z hz
  | finish sid zz => exact finishB_badA H sid zz y hy z hz

/-- **A `round2` of the game G4a with marks keeps a bad state bad.** Where the answer kept
that made `ValClash` hold is taken out, the mark of the attempt is set. -/
theorem round2M_bad (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H) (a : G4Aux S)
    (hb : Bad4m y a) (z : Option (Slot S → S.Rk) × (G3St H × G4Aux S))
    (hz : z ∈ support (round2M H p sid cmt y a)) : Bad4m z.2.1 z.2.2 := by
  by_cases hc : ∃ k msg ctx n c, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    rw [round2M_some H p sid cmt y a k msg ctx n c hk hs] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hd, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨m, hm, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change Bad4m m.2 (a.reveal (some fun s => S.commit k.rho (hd.1 s)) m.1
      (y.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)
    rcases hb with hf | hv | ⟨i, hi, s, hs'⟩ | ⟨i, hi, hci⟩
    · refine Bad4m.of_badA (sideStepM_badA H seed sid _ _ (Or.inl ?_) m hm) _
      have hf' : (y.g.bad || y.hit || y.late) = true := hf
      change ((y.g.bad || (y.g.bad ||
        (y.g.st.tab (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s))).isSome)) || y.hit ||
          y.late) = true
      rcases Bool.or_eq_true_iff.mp hf' with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · rw [h1]
          rfl
        · rw [h2, Bool.or_true]
          rfl
      · rw [h3, Bool.or_true]
    · rcases hp : y.g.pend (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) with _ | u0
      · rw [G3St.dropP_of_none (revSt H y k sid cmt msg ctx n c hd) _ hp] at hm
        exact Bad4m.of_badA (sideStepM_badA H seed sid _ (revSt H y k sid cmt msg ctx n c hd)
          (Or.inr (hv.mono rfl fun v hv' =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv'))) m hm) _
      · refine Or.inr (Or.inr (Or.inr ⟨a.n, Nat.lt_succ_self _, ?_⟩))
        change Function.update a.cmtMark a.n _ a.n = true
        rw [Function.update_self]
        rfl
    · refine Or.inr (Or.inr (Or.inl ⟨i, Nat.lt_succ_of_lt hi, s, ?_⟩))
      change Function.update a.seedMark a.n _ i s = true
      rw [Function.update_of_ne (Nat.ne_of_lt hi)]
      exact hs'
    · refine Or.inr (Or.inr (Or.inr ⟨i, Nat.lt_succ_of_lt hi, ?_⟩))
      change Function.update a.cmtMark a.n _ i = true
      rw [Function.update_of_ne (Nat.ne_of_lt hi)]
      exact hci
  · rw [round2M_none H p sid cmt y a hc] at hz
    obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    change Bad4m (y.see none (y.g.kb y.g)) a
    refine hb.step fun hy => ?_
    rcases hy with hf | hv
    · left
      have hf' : (y.g.bad || y.hit || y.late) = true := hf
      change ((y.g.bad || y.g.bad) || y.hit || y.late) = true
      rw [Bool.or_self]
      exact hf'
    · exact Or.inr (hv.mono rfl fun _ h => h)

/-- A signing query of the adversary that is no `round2` keeps a bad state bad. -/
theorem implM_bad_inr (p : S.Piece) (q : SignQuery S) (hq : ∀ sid cmt, q ≠ .round2 sid cmt)
    (s : (SimTrack S × G3St H) × G4Aux S) (hb : Bad4M s)
    (z : (signSpec S).Range q × ((SimTrack S × G3St H) × G4Aux S))
    (hz : z ∈ support ((implM H p (Sum.inr q)).run s)) : Bad4M z.2 := by
  rw [implM_run_inr, signM_of_not_round2 H p q hq] at hz
  unfold liftAux at hz
  rw [support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [support_map] at hw
  obtain ⟨w0, hw0, rfl⟩ := hw
  exact Bad4m.step hb fun hy => sign4a_badA_of_not_round2 H p q hq s.1.2 hy w0 hw0

/-- **Every query of the adversary against the game G4a with marks keeps a bad state
bad.** -/
theorem implM_bad (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) (hb : Bad4M s)
    (z : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hz : z ∈ support ((implM H p t).run s)) : Bad4M z.2 := by
  rcases t with t | q
  · rw [implM_run_inl, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact Bad4m.step hb fun hy => base4a_badA H t s.1.2 hy w hw
  · cases q with
    | round2 sid cmt =>
      rw [implM_run_inr, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact round2M_bad H p sid cmt s.1.2 s.2 hb w hw
    | start sid msg ctx =>
      exact implM_bad_inr H p (.start sid msg ctx) (fun _ _ e => by cases e) s hb z hz
    | next sid =>
      exact implM_bad_inr H p (.next sid) (fun _ _ e => by cases e) s hb z hz
    | round3 sid w =>
      exact implM_bad_inr H p (.round3 sid w) (fun _ _ e => by cases e) s hb z hz
    | finish sid zz =>
      exact implM_bad_inr H p (.finish sid zz) (fun _ _ e => by cases e) s hb z hz

/-- A run of the adversary against the game G4a with marks keeps a bad state bad. -/
theorem implM_run_bad (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : (SimTrack S × G3St H) × G4Aux S) (hb : Bad4M s)
    (z : α × ((SimTrack S × G3St H) × G4Aux S))
    (hz : z ∈ support ((simulateQ (implM H p) oa).run s)) : Bad4M z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (implM H p) Bad4M (fun t s hs w hw => implM_bad H p t s hs w hw) oa hb z hz

/-! ## The two runs -/

/-- **Every query of the adversary keeps the relation of the game G4a with marks and the
game G4** (`Sim/Plan.md`, G4, goal E2). -/
theorem implM_step_rel (h : Party) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p t).run s) ((simRunImpl (sim4 H p) t).run s') := by
  rcases t with t | q
  · exact implM_inl_rel H h p t s s' hR
  · cases q with
    | round2 sid cmt => exact implM_round2_rel H h p sid cmt s s' hR
    | start sid msg ctx => exact implM_start_rel H h p sid msg ctx s s' hR
    | next sid => exact implM_next_rel H h p sid s s' hR
    | round3 sid w => exact implM_round3_rel H h p sid w s s' hR
    | finish sid zz => exact implM_finish_rel H h p sid zz s s' hR

/-- **The run of the game G4a with marks and the run of the game G4 compare**: with the same
outcome and related last states, unless the last state of G4a with its marks is bad. -/
theorem g4m_rel (A : IdealAdversary S) :
    RelLe (Rel4S H A.honest) Bad4S (g4mRun H A) (g4Run H A) := by
  unfold g4mRun gameM g4Run
  rw [game4_eq]
  unfold tail4
  refine RelLe.bind_same _ fun rho _ => ?_
  refine RelLe.bind (base4_run_rel H A.honest (A.choose rho) (G3St.init H) (G3St.init H)
    (Rel4.init H A.honest)) (fun a ya yb _ _ hR => ?_) (fun z hz w hw => ?_)
  · refine RelLe.bind_same _ fun piece _ => ?_
    refine RelLe.bind (RelLe.simulateQ_run (implM H piece) (simRunImpl (sim4 H piece))
      (fun t s s' _ hRs => implM_step_rel H A.honest piece t s s' hRs)
      (fun t s hs z hz => implM_bad H piece t s hs z hz) _ _ _
      (fun _ => ⟨rfl, hR.setKey _ rfl⟩)) (fun r s s' _ _ hRs => ?_) (fun z hz w hw => ?_)
    · rcases s with ⟨⟨tr, sa⟩, aux⟩
      rcases s' with ⟨tr', sb⟩
      obtain ⟨e, hRs⟩ := hRs
      change tr = tr' at e
      subst e
      refine RelLe.bind (base4_run_rel H A.honest _ sa sb hRs)
        (fun v va vb _ _ hRv => RelLe.pure _ _ _ fun _ => hRv) (fun z hz w hw => ?_)
      rw [mem_pure_eq hw]
      exact Bad4m.of_badA hz _
    · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
      rw [mem_pure_eq hw]
      exact Bad4m.step hz fun hy => base4a_run_badA H _ _ hy v hv
  · obtain ⟨piece, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    have hby : Bad4M y.2 := implM_run_bad H piece _ _ (Bad4M.of_badA (hz.setKey _)) y hy
    exact Bad4m.step hby fun hy' => base4a_run_badA H _ _ hy' v hv

/-- **The game G4a with marks, won in a last state that is not bad, against the game G4 won
with its flag down.** -/
theorem g4m_good_le_g4 (A : IdealAdversary S) :
    Pr{let z ← g4mRun H A}[z.1 = true ∧ ¬Bad4m z.2.1 z.2.2] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] := by
  have e1 : Pr{let z ← g4mRun H A}[z.1 = true ∧ ¬Bad4m z.2.1 z.2.2] =
      prEvent (g4mRun H A >>= fun z => pure (z.1 = true ∧ ¬Bad4m z.2.1 z.2.2)) := by
    rw [bind_pure_comp]
  have e2 : Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] =
      prEvent (g4Run H A >>= fun z => pure (z.1 = true ∧ ¬z.2.flag4 = true)) := by
    rw [bind_pure_comp]
  rw [e1, e2]
  refine g4m_rel H A _ _ (fun z hz => prEvent_pure_false fun h => h.2 hz)
    fun a s t _ _ hR => prEvent_pure_mono fun h => ⟨h.1, ?_⟩
  have hR' : Rel4 H A.honest s.1 t := hR
  change ¬((t.g.bad || t.hit || t.late) || t.seedBad) = true
  rw [hR'.bad, hR'.hit, hR'.late, hR'.seedBad]
  exact Bool.false_ne_true

/-- **The game G3 against the game G4, up to three events of the game G4a with marks**
(`Sim/Plan.md`, G4, goal E3). The game G3 is won with its flag down at most as often as the
game G4 is won with its flag down, plus the probabilities, in the run `g4mRun`, that a mark
of a slot is set (a seed was to be kept at an input that was held), that a mark of an
attempt is set (an answer was kept at the input written at a `round2`), and that, with the
flag down, an answer kept carries a 32-byte value that is seen or kept twice. No
hypothesis. The three events are not bounded here. -/
theorem g3_le_g4_add_events (A : IdealAdversary S) :
    Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] ≤
      Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] +
        (Pr{let z ← g4mRun H A}[z.2.2.SeedMarked] +
          (Pr{let z ← g4mRun H A}[z.2.2.CmtMarked] +
            Pr{let z ← g4mRun H A}[¬z.2.1.flag = true ∧ ValClash z.2.1])) := by
  have e : Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] =
      Pr{let z ← g4mRun H A}[z.1 = true ∧ ¬z.2.1.flag = true] := by
    rw [← g4a_good_eq_g3 H A, ← g4m_proj H A, prEvent_map]
  rw [e]
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _
    (fun z => (z.1 = true ∧ ¬Bad4m z.2.1 z.2.2) ∨ (z.2.2.SeedMarked ∨ (z.2.2.CmtMarked ∨
      (¬z.2.1.flag = true ∧ ValClash z.2.1)))) fun z _ hw => ?_) ?_
  · by_cases hs : z.2.2.SeedMarked
    · exact Or.inr (Or.inl hs)
    · by_cases hc : z.2.2.CmtMarked
      · exact Or.inr (Or.inr (Or.inl hc))
      · by_cases hv : ValClash z.2.1
        · exact Or.inr (Or.inr (Or.inr ⟨hw.2, hv⟩))
        · refine Or.inl ⟨hw.1, fun hb => ?_⟩
          rcases hb with hf | hv' | hs' | hc'
          · exact hw.2 hf
          · exact hv hv'
          · exact hs hs'
          · exact hc hc'
  · refine le_trans (prEvent_or_le _ _ _) (add_le_add (g4m_good_le_g4 H A) ?_)
    exact le_trans (prEvent_or_le _ _ _) (add_le_add le_rfl (prEvent_or_le _ _ _))

end Group101Proof
