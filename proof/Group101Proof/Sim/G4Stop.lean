import Group101Proof.Sim.G4Clash

/-!
# The marks of an attempt revealed are fixed by its `round2`

`Sim/Plan.md`, section 5, game G4, the two events with marks of `g3_le_g4_add_events`. In the
game G4a with marks, the mark of a slot of the attempt number `i` and the mark of that
attempt are set by the `round2` query that is answered while `i` attempts have been
revealed, and by no other query: an earlier query leaves them down, and a later one sets the
marks of a later number. This file reads them on the run that is stopped at that query:

* `runUntil_inv_stop`: a run that stops ends in a state of every invariant of the steps that are
  made, and where it stopped at a query the rule for stopping holds;
* `UnsetM`, `FixedM`: the marks of the number `i` before and after that query;
* `implM_aux`, `implM_aux_stop`: what a query does to what is beside the state;
* `stopAtM`: the rule "the query is a `round2` of a session that waits, the signer was told
  the key, and `i` attempts have been revealed";
* `stopEndM`, `stopM`: the game stopped by that rule. Where the run stopped, the query at the
  stop is made and the marks of the number `i` are read after it; where the run ended
  without a stop, the game says no;
* `g4m_mark_eq_stop`: an event of the marks of the attempt number `i`, with `i` attempts
  revealed and more, is as likely in the whole game as in the game stopped.

No hypothesis is used. Nothing here bounds a probability: the distinguisher that is handed a
vector at the stop, its two worlds and its uniform world are not in this file
(`Sim/G4Dist.lean` gives the distinguisher, `maskDist4`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A run that stops ends in a state of every invariant of the steps that are made**: the
invariant is asked only of the steps at which the run does not stop. Where the run stopped
at a query, the rule for stopping holds in that state. -/
theorem runUntil_inv_stop {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : ι → σ → Bool) (P : σ → Prop)
    (hP : ∀ t s, P s → ¬stop t s = true → ∀ w ∈ support ((impl t).run s), P w.2)
    (oa : OracleComp spec α) (s : σ) (hs : P s) (z : Stopped spec α × σ)
    (hz : z ∈ support (runUntil impl stop oa s)) :
    P z.2 ∧ ∀ t k, z.1 = Sum.inr ⟨t, k⟩ → stop t z.2 = true := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runUntil_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hs, fun t k h => by cases h⟩
  | query_bind t k ih =>
    rw [runUntil_query_bind] at hz
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      refine ⟨hs, fun t' k' h => ?_⟩
      have e := congrArg Sigma.fst (Sum.inr.inj h)
      dsimp only at e
      rw [← e]
      exact hst
    · rw [ite_eq_right hst] at hz
      obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih w.1 w.2 (hP t s hs hst w hw) hz

variable {S : Scheme} {H : HashShape S}

/-! ## The marks of one number -/

/-- **The marks of the number `i` are not set yet**: at most `i` attempts have been revealed,
and the marks of the number `i` are down. -/
def UnsetM (i : ℕ) (a : G4Aux S) : Prop :=
  a.n ≤ i ∧ (∀ s, a.seedMark i s = false) ∧ a.cmtMark i = false

/-- **The marks of the number `i` are fixed**: more than `i` attempts have been revealed, and
the marks of the number `i` are the given ones. -/
def FixedM (i : ℕ) (bs : Slot S → Bool) (bc : Bool) (a : G4Aux S) : Prop :=
  i < a.n ∧ a.seedMark i = bs ∧ a.cmtMark i = bc

theorem FixedM.reveal {i : ℕ} {bs : Slot S → Bool} {bc : Bool} {a : G4Aux S}
    (h : FixedM i bs bc a) (o : Option (Slot S → S.Rk)) (bits : Slot S → Bool) (b : Bool) :
    FixedM i bs bc (a.reveal o bits b) := by
  rcases o with _ | w
  · exact h
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Nat.lt_succ_of_lt h1, ?_, ?_⟩
    · change Function.update a.seedMark a.n bits i = bs
      rw [Function.update_of_ne (Nat.ne_of_lt h1)]
      exact h2
    · change Function.update a.cmtMark a.n b i = bc
      rw [Function.update_of_ne (Nat.ne_of_lt h1)]
      exact h3

theorem UnsetM.reveal {i : ℕ} {a : G4Aux S} (h : UnsetM i a) (o : Option (Slot S → S.Rk))
    (bits : Slot S → Bool) (b : Bool) (hn : o.isSome = true → a.n ≠ i) :
    UnsetM i (a.reveal o bits b) := by
  rcases o with _ | w
  · exact h
  · obtain ⟨h1, h2, h3⟩ := h
    have hne : a.n ≠ i := hn rfl
    refine ⟨Nat.succ_le_of_lt (lt_of_le_of_ne h1 hne), fun s => ?_, ?_⟩
    · change Function.update a.seedMark a.n bits i s = false
      rw [Function.update_of_ne (Ne.symm hne)]
      exact h2 s
    · change Function.update a.cmtMark a.n b i = false
      rw [Function.update_of_ne (Ne.symm hne)]
      exact h3

variable (H)

/-- **What a query does to what is beside the state**: it is left, or an attempt is
revealed; and an attempt is revealed only by a `round2` on a session that waits, when the
signer was told the key. -/
theorem implM_aux (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) :
    ∃ (o : Option (Slot S → S.Rk)) (bits : Slot S → Bool) (b : Bool),
      w.2.2 = s.2.reveal o bits b ∧
      (o.isSome = true → ∃ sid cmt, t = Sum.inr (.round2 sid cmt) ∧
        isCommitted (s.1.2.g.st.sess sid) = true ∧ (s.1.2.g.st.key).isSome = true) := by
  have hsame : w.2.2 = s.2 → ∃ (o : Option (Slot S → S.Rk)) (bits : Slot S → Bool) (b : Bool),
      w.2.2 = s.2.reveal o bits b ∧
      (o.isSome = true → ∃ sid cmt, t = Sum.inr (.round2 sid cmt) ∧
        isCommitted (s.1.2.g.st.sess sid) = true ∧ (s.1.2.g.st.key).isSome = true) :=
    fun e => ⟨none, fun _ => false, false, e, fun h => by cases h⟩
  rcases t with t | q
  · rw [implM_run_inl, support_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    exact hsame rfl
  · by_cases hq : ∀ sid cmt, q ≠ .round2 sid cmt
    · rw [implM_run_inr, signM_of_not_round2 H p q hq] at hw
      unfold liftAux at hw
      rw [support_map] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      rw [support_map] at ha
      obtain ⟨a0, -, rfl⟩ := ha
      exact hsame rfl
    · have hq' : ∃ sid cmt, q = .round2 sid cmt := by
        by_contra hno
        exact hq fun sid cmt e => hno ⟨sid, cmt, e⟩
      obtain ⟨sid, cmt, rfl⟩ := hq'
      rw [implM_run_inr, support_map] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      change a ∈ support (round2M H p sid cmt s.1.2 s.2) at ha
      unfold round2M at ha
      obtain ⟨seed, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨m, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [mem_pure_eq ha]
      refine ⟨r.1, m.1, cmtKept H r.1 s.1.2, rfl, fun ho => ⟨sid, cmt, rfl, ?_⟩⟩
      by_cases hcs : ∃ k msg ctx n c, s.1.2.g.st.key = some k ∧
          s.1.2.g.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
      · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hcs
        exact ⟨by rw [hs]; rfl, by rw [hk]; rfl⟩
      · rw [sign3_r2_none H p sid cmt s.1.2 hcs] at hr
        rw [mem_pure_eq hr] at ho
        cases ho

variable {H}

/-! ## The stop -/

/-- **The rule for stopping**: the query is a `round2` of a session that waits, the signer
was told the key, and `i` attempts have been revealed. That query is answered, and it is the
one that reveals the attempt number `i`. -/
def stopAtM (i : ℕ) : (IdealSpec S).Domain → (SimTrack S × G3St H) × G4Aux S → Bool
  | .inr (.round2 sid _), s =>
    isCommitted (s.1.2.g.st.sess sid) && (s.1.2.g.st.key).isSome && decide (s.2.n = i)
  | _, _ => false

variable (H)

/-- A query that reveals an attempt at which the run does not stop is made while another
number of attempts has been revealed. -/
theorem implM_unset (p : S.Piece) (i : ℕ) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) (hs : UnsetM i s.2) (hst : ¬stopAtM i t s = true)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) : UnsetM i w.2.2 := by
  obtain ⟨o, bits, b, e, ho⟩ := implM_aux H p t s w hw
  rw [e]
  refine hs.reveal o bits b fun hsome hn => hst ?_
  obtain ⟨sid, cmt, rfl, h1, h2⟩ := ho hsome
  change (isCommitted (s.1.2.g.st.sess sid) && (s.1.2.g.st.key).isSome && decide (s.2.n = i)) =
    true
  rw [h1, h2, decide_eq_true hn]
  rfl

/-- Every query keeps the marks of a number fixed. -/
theorem implM_fixed (p : S.Piece) (i : ℕ) (bs : Slot S → Bool) (bc : Bool)
    (t : (IdealSpec S).Domain) (s : (SimTrack S × G3St H) × G4Aux S) (hs : FixedM i bs bc s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) : FixedM i bs bc w.2.2 := by
  obtain ⟨o, bits, b, e, -⟩ := implM_aux H p t s w hw
  rw [e]
  exact hs.reveal o bits b

/-- **The query at the stop reveals the attempt number `i`.** -/
theorem implM_aux_stop (p : S.Piece) (i : ℕ) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S) (hst : stopAtM i t s = true)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) : i < w.2.2.n := by
  rcases t with t | q
  · cases hst
  · cases q with
    | start sid msg ctx => cases hst
    | next sid => cases hst
    | round3 sid w0 => cases hst
    | finish sid z => cases hst
    | round2 sid cmt =>
      change (isCommitted (s.1.2.g.st.sess sid) && (s.1.2.g.st.key).isSome &&
        decide (s.2.n = i)) = true at hst
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hst
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      have hn : s.2.n = i := of_decide_eq_true h3
      obtain ⟨msg, ctx, n, c, hs⟩ := (isCommitted_iff _).mp h1
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
      rw [implM_run_inr, support_map] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      change a ∈ support (round2M H p sid cmt s.1.2 s.2) at ha
      rw [round2M_some H p sid cmt s.1.2 s.2 k msg ctx n c hk hs] at ha
      obtain ⟨seed, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨hd, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨m, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [mem_pure_eq ha]
      change i < s.2.n + 1
      omega

/-- **What the game stopped says**, for a test `Q` of the marks of the attempt number `i`:
where the run stopped, the query at the stop is made, and the test is read on the marks
after it; where the run ended without a stop, no. -/
def stopEndM (p : S.Piece) (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool)
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G3St H) × G4Aux S)) :
    ProbComp Bool :=
  match y.1 with
  | Sum.inl _ => pure false
  | Sum.inr ⟨t, _⟩ =>
    (fun w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S) =>
      Q (w.2.2.seedMark i) (w.2.2.cmtMark i)) <$> (implM H p t).run y.2

/-- **The game G4a with marks, stopped at the `round2` that reveals the attempt number `i`**
(`Sim/Plan.md`, G4). It makes that query and says whether the test `Q` holds of the marks of
that attempt. -/
def stopM (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool) (A : IdealAdversary S) : ProbComp Bool :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (base4a H) (A.choose rho)).run (G3St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        runUntil (implM H piece) (stopAtM i)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G4Aux.init) >>= fun y =>
        stopEndM H piece i Q y

/-- The second stage keeps the marks of a number fixed. -/
theorem implM_run_fixed (p : S.Piece) (i : ℕ) (bs : Slot S → Bool) (bc : Bool) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : (SimTrack S × G3St H) × G4Aux S)
    (hs : FixedM i bs bc s.2) (z : α × ((SimTrack S × G3St H) × G4Aux S))
    (hz : z ∈ support ((simulateQ (implM H p) oa).run s)) : FixedM i bs bc z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (implM H p) (fun y => FixedM i bs bc y.2)
    (fun t s hs w hw => implM_fixed H p i bs bc t s hs w hw) oa hs z hz

/-- **An event of the marks of the attempt number `i` is as likely in the whole game as in
the game stopped at the `round2` that reveals that attempt** (`Sim/Plan.md`, G4). The event
is: more than `i` attempts have been revealed, and the test `Q` holds of the marks of the
slots of the attempt number `i` and of its own mark. No hypothesis. -/
theorem g4m_mark_eq_stop (i : ℕ) (Q : (Slot S → Bool) → Bool → Bool) (A : IdealAdversary S) :
    Pr{let z ← g4mRun H A}[i < z.2.2.n ∧ Q (z.2.2.seedMark i) (z.2.2.cmtMark i) = true] =
      Pr{let b ← stopM H i Q A}[b = true] := by
  unfold g4mRun gameM stopM
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind, ← runUntil_resume (implM H piece) (stopAtM i), bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y hy => ?_
  have h0 : UnsetM i (G4Aux.init : G4Aux S) := ⟨Nat.zero_le _, fun _ => rfl, rfl⟩
  obtain ⟨hUy, hstop⟩ := runUntil_inv_stop (implM H piece) (stopAtM i)
    (fun s => UnsetM i s.2) (fun t s hs hst w hw => implM_unset H piece i t s hs hst w hw) _ _ h0
    y hy
  rcases y with ⟨out | ⟨t, k⟩, s⟩
  · -- the run ended without a stop: at most `i` attempts were revealed
    change prEvent ((pure (out, s) : ProbComp _) >>= _) =
      prEvent ((fun b => b = true) <$> (pure false : ProbComp Bool))
    rw [pure_bind, map_pure, map_bind]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (false = true) : ProbComp Prop)) fun v _ => ?_)
      (OracleComp.prEvent_bind_const _ _)
    rw [map_pure]
    refine congrArg (fun q : Prop => prEvent (pure q : ProbComp Prop)) (propext ⟨fun h => ?_,
      fun h => by cases h⟩)
    exact absurd h.1 (not_lt.2 hUy.1)
  · have hst := hstop t k rfl
    change prEvent ((simulateQ (implM H piece)
      ((liftM ((IdealSpec S).query t) : OracleComp (IdealSpec S) _) >>= k)).run s >>= _) =
        prEvent ((fun b => b = true) <$>
          ((fun w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S) =>
            Q (w.2.2.seedMark i) (w.2.2.cmtMark i)) <$> (implM H piece t).run s))
    rw [simulateQ_run_query_bind, bind_assoc, Functor.map_map, map_eq_bind_pure_comp]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
    have hF : FixedM i (w.2.2.seedMark i) (w.2.2.cmtMark i) w.2.2 :=
      ⟨implM_aux_stop H piece i t s hst w hw, rfl, rfl⟩
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (Q (w.2.2.seedMark i) (w.2.2.cmtMark i) = true) : ProbComp Prop))
      fun y hy => ?_) (OracleComp.prEvent_bind_const _ _)
    obtain ⟨g1, g2, g3⟩ := implM_run_fixed H piece i _ _ _ _ hF y hy
    rw [map_bind]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (Q (w.2.2.seedMark i) (w.2.2.cmtMark i) = true) : ProbComp Prop))
      fun v _ => ?_) (OracleComp.prEvent_bind_const _ _)
    rw [map_pure]
    refine congrArg (fun q : Prop => prEvent (pure q : ProbComp Prop)) (propext ⟨fun h => ?_,
      fun h => ⟨g1, ?_⟩⟩)
    · have h2 := h.2
      change Q (y.2.2.seedMark i) (y.2.2.cmtMark i) = true at h2
      rw [g2, g3] at h2
      exact h2
    · change Q (y.2.2.seedMark i) (y.2.2.cmtMark i) = true
      rw [g2, g3]
      exact h

end Group101Proof
