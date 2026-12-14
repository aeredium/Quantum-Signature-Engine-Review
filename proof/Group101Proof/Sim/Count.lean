import Group101Proof.Sim.Round2
import Group101Proof.Sim.Hole

/-!
# The slots of a run, counted, and the hybrid over them

`Sim/Plan.md`, section 5, hop G8 (the paper's Appendix G, Game 9). The slots of a run are
drawn at the `round2` queries that are answered. To change them one at a time they are
numbered: the handler `cntImpl` carries the number of `round2` queries that have drawn their
slots, and the slot `s` of the query number `n` is at the place `n * K + s`. The hybrid `hybD`
draws by `new` before a place `i`, by an open draw at the place `i`, and by `old` after it.

* `normOut`, `simSignD_shape`, `drawSim_shape`: a step of the signer either does not depend on
  the slot draw, or it is the draws of the `K` slots followed by a program that reads a draw
  only through `normOut`, which forgets the vector drawn beside a full response;
* `cntImpl`, `cnt_const`: the handler that counts, and that it is the signer with one draw
  when the draw does not depend on the count;
* `cnt_past`: from a count beyond the open place the run does not depend on the filling;
* `cnt_aff`: the run of the hybrid has the property `Aff` of `Sim/Hole.lean` in its filling;
* `cnt_reach`: for a program that starts at most `qS` attempts, the hybrid whose open place
  is `qS * K` is the run in which every slot is drawn by `new`: no slot is drawn at or beyond
  that place.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S)

/-- **What a step of the signer reads of a slot draw**: the seed, the full response if there
is one, and the vector drawn beside only where there is no full response. -/
def normOut (a : H.Seed × Option S.Mask × S.Rk) : H.Seed × Option S.Mask × S.Rk :=
  match a.2.1 with
  | some z => (a.1, some z, 0)
  | none => a

/-- The seed is read. -/
theorem normOut_seed (a : H.Seed × Option S.Mask × S.Rk) : (normOut H a).1 = a.1 := by
  rcases a with ⟨seed, _ | z, v⟩ <;> rfl

/-- The full response is read. -/
theorem normOut_resp (a : H.Seed × Option S.Mask × S.Rk) : (normOut H a).2.1 = a.2.1 := by
  rcases a with ⟨seed, _ | z, v⟩ <;> rfl

/-- The vectors of the slots are read off what `normOut` keeps. -/
theorem ownOf_normOut (k : SimKey S) (d : Slot S → H.Seed × Option S.Mask × S.Rk) :
    ownOf H F k (fun s => normOut H (d s)) = ownOf H F k d := by
  funext s
  unfold ownOf
  dsimp only
  generalize d s = a
  rcases a with ⟨seed, _ | z, v⟩ <;> rfl

/-- **The shape of a signing query in its slot draw.** Either the answer does not depend on
the slot draw, or the query is a `round2` that draws its slots, and the answer is the `K`
draws followed by a program that reads them through `normOut`. -/
theorem simSignD_shape (q : SignQuery S) (st : SimState H) :
    (∀ D D' : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk),
        (simSignD H F D q).run st = (simSignD H F D' q).run st) ∨
      (signCost H q st = 1 ∧
        ∃ R : (Slot S → H.Seed × Option S.Mask × S.Rk) →
            ProbComp ((signSpec S).Range q × SimState H),
          ∀ D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk),
            (simSignD H F D q).run st =
              finMapM S.slots D >>= fun d => R (fun s => normOut H (d s))) := by
  cases q with
  | round2 sid cmt =>
    by_cases hf : ∃ k msg ctx n own w1 w2, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩ ∧
        findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
        findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
    · obtain ⟨k, msg, ctx, n, own, w1, w2, hk, hs, h1, h2⟩ := hf
      refine Or.inr ⟨?_, fun d' => round2Found H k msg ctx n own cmt sid w1 w2 st
        (fun s => (d' s).1) (ownOf H F k d') (fun s => (d' s).2.1), fun D => ?_⟩
      · simp only [signCost, hs, hk, isCommitted, Option.isSome_some, and_self, ite_true]
      · rw [simSignD_round2_found H F D sid cmt st k msg ctx n own w1 w2 hk hs h1 h2]
        refine bind_congr fun d => ?_
        have e1 : (fun s => (normOut H (d s)).1) = fun s => (d s).1 :=
          funext fun s => normOut_seed H (d s)
        have e2 : (fun s => (normOut H (d s)).2.1) = fun s => (d s).2.1 :=
          funext fun s => normOut_resp H (d s)
        dsimp only
        rw [ownOf_normOut, e1, e2]
    · refine Or.inl fun D D' => ?_
      by_cases hc : ∃ k msg ctx n own, st.key = some k ∧
          st.sess sid = some ⟨msg, ctx, n, .committed own⟩
      · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
        have hnf : ¬ ∃ w1 w2,
            findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
            findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2 :=
          fun ⟨w1, w2, h1, h2⟩ => hf ⟨k, msg, ctx, n, own, w1, w2, hk, hs, h1, h2⟩
        rw [simSignD_round2_lost H F D sid cmt st k msg ctx n own hk hs hnf,
          simSignD_round2_lost H F D' sid cmt st k msg ctx n own hk hs hnf]
      · rw [simSignD_round2_none H F D sid cmt st hc, simSignD_round2_none H F D' sid cmt st hc]
  | start sid msg ctx => exact Or.inl fun _ _ => rfl
  | next sid => exact Or.inl fun _ _ => rfl
  | round3 sid w => exact Or.inl fun _ _ => rfl
  | finish sid z => exact Or.inl fun _ _ => rfl

/-- **The shape of a query of the adversary in the slot draw of the signer.** -/
theorem drawSim_shape (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H) :
    (∀ D D' : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk),
        (simRunImpl (drawSim H F D) t).run s = (simRunImpl (drawSim H F D') t).run s) ∨
      (runCost H t s = 1 ∧
        ∃ R : (Slot S → H.Seed × Option S.Mask × S.Rk) →
            ProbComp ((IdealSpec S).Range t × (SimTrack S × SimState H)),
          ∀ D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk),
            (simRunImpl (drawSim H F D) t).run s =
              finMapM S.slots D >>= fun d => R (fun s => normOut H (d s))) := by
  rcases t with t | q
  · exact Or.inl fun _ _ => rfl
  · have hrun : ∀ D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk),
        (simRunImpl (drawSim H F D) (Sum.inr q)).run s =
          flatSt <$> ((simSignD H F D q).run s.2 >>= fun a =>
            pure ((a.1, s.1.after q), a.2)) := fun _ => rfl
    rcases simSignD_shape H F q s.2 with h | ⟨hc, R, hR⟩
    · exact Or.inl fun D D' => by rw [hrun, hrun, h D D']
    · exact Or.inr ⟨hc, fun d' => flatSt <$> (R d' >>= fun a =>
        pure ((a.1, s.1.after q), a.2)), fun D => by rw [hrun, hR D, bind_assoc, map_bind]⟩

/-- A session that waits is counted. It is stated for sessions named by the values of any
finite type, as `waiting` is. -/
theorem waiting_pos {ι : Type} [Fintype ι] (f : ι → Option (SimSess S)) (a : ι)
    (h : isCommitted (f a) = true) : 1 ≤ waiting f := by
  have hmem : a ∈ Finset.univ.filter fun a : ι => isCommitted (f a) = true :=
    Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩
  exact Finset.card_pos.2 ⟨a, hmem⟩

/-- A query that draws slots is made on a session that waits for it. -/
theorem waiting_pos_of_runCost (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (h : runCost H t s = 1) : 1 ≤ waiting s.2.sess := by
  rcases t with t | q
  · exact absurd h Nat.zero_ne_one
  · cases q with
    | round2 sid cmt =>
      change (if isCommitted (s.2.sess sid) = true ∧ s.2.key.isSome = true then 1 else 0) = 1
        at h
      by_cases hP : isCommitted (s.2.sess sid) = true ∧ s.2.key.isSome = true
      · exact waiting_pos s.2.sess sid hP.1
      · rw [ite_eq_right hP] at h
        exact absurd h Nat.zero_ne_one
    | start sid msg ctx => exact absurd h Nat.zero_ne_one
    | next sid => exact absurd h Nat.zero_ne_one
    | round3 sid w => exact absurd h Nat.zero_ne_one
    | finish sid z => exact absurd h Nat.zero_ne_one

/-- **The signer whose slot draw depends on the number of `round2` queries that have drawn
their slots.** Its state is the state of the signer with that number beside. -/
def cntImpl (D : ℕ → Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × SimState H) × ℕ) ProbComp) :=
  ⟨fun t x => (fun z => (z.1, (z.2, x.2 + runCost H t x.1))) <$>
    (simRunImpl (drawSim H F (D x.2)) t).run x.1⟩

/-- A run of the handler that counts, at a query: the step of the signer with the draw of
the count, then the run from the next count. -/
theorem cnt_run_query_bind (D : ℕ → Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    {α : Type} (t : (IdealSpec S).Domain) (k : (IdealSpec S).Range t → OracleComp (IdealSpec S) α)
    (s : SimTrack S × SimState H) (n : ℕ) :
    (simulateQ (cntImpl H F D) (liftM ((IdealSpec S).query t) >>= k)).run (s, n) =
      (simRunImpl (drawSim H F (D n)) t).run s >>= fun z =>
        (simulateQ (cntImpl H F D) (k z.1)).run (z.2, n + runCost H t s) := by
  rw [simulateQ_run_query_bind]
  exact bind_map_left _ _ _

/-- **When the draw does not depend on the count, the handler that counts is the signer with
that draw.** -/
theorem cnt_const (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (x : (SimTrack S × SimState H) × ℕ) :
    (fun z : α × ((SimTrack S × SimState H) × ℕ) => (z.1, z.2.1)) <$>
        (simulateQ (cntImpl H F (fun _ => D)) oa).run x =
      (simulateQ (simRunImpl (drawSim H F D)) oa).run x.1 :=
  simulateQ_run_map_state (cntImpl H F (fun _ => D)) (simRunImpl (drawSim H F D)) Prod.fst
    (fun t s => by
      change (fun w : (IdealSpec S).Range t × ((SimTrack S × SimState H) × ℕ) => (w.1, w.2.1)) <$>
        ((fun z => (z.1, (z.2, s.2 + runCost H t s.1))) <$>
          (simRunImpl (drawSim H F D) t).run s.1) = _
      rw [Functor.map_map]
      exact id_map _) oa x

/-- **The draws of a hybrid**: the slot `s` of the `round2` query number `n` is at the place
`n * K + s`; it is drawn by `new` before the place `i`, by `X` at the place `i`, and by `old`
after it. -/
def hybD (new old X : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ) :
    ℕ → Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  fun n s => famDraw new old X i (n * S.slots + s)

/-- The hybrid whose open place is the first, filled by `old`, draws every slot by `old`. -/
theorem hybD_zero (new old : ProbComp (H.Seed × Option S.Mask × S.Rk)) :
    hybD H new old old 0 = fun _ _ => old := by
  funext n s
  unfold hybD famDraw
  rw [ite_eq_right (Nat.not_lt_zero _), ite_self]

/-- A hybrid filled by `new` is the hybrid one place on filled by `old`. -/
theorem hybD_new (new old : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ) :
    hybD H new old new i = hybD H new old old (i + 1) := by
  funext n s
  exact famDraw_new new old i _

/-- **From a count beyond the open place the run does not depend on the filling.** -/
theorem cnt_past (new old X X' : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × SimState H) (n : ℕ)
    (h : i < n * S.slots) :
    (simulateQ (cntImpl H F (hybD H new old X i)) oa).run (s, n) =
      (simulateQ (cntImpl H F (hybD H new old X' i)) oa).run (s, n) := by
  induction oa using OracleComp.inductionOn generalizing s n with
  | pure a => rfl
  | query_bind t k ih =>
    have hD : hybD H new old X i n = hybD H new old X' i n := funext fun sl =>
      (famDraw_of_lt new old X (by omega)).trans (famDraw_of_lt new old X' (by omega)).symm
    rw [cnt_run_query_bind, cnt_run_query_bind, hD]
    refine bind_congr fun z => ih z.1 z.2 (n + runCost H t s) ?_
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **The run of a hybrid has the property `Aff` in its filling**: the open draw is made at
most once, and what follows it reads it through `normOut`. -/
theorem cnt_aff (new old : ProbComp (H.Seed × Option S.Mask × S.Rk)) (i : ℕ) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × SimState H) (n : ℕ)
    (fin : α × ((SimTrack S × SimState H) × ℕ) → ProbComp Prop) :
    Aff (normOut H) (fun X =>
      prEvent ((simulateQ (cntImpl H F (hybD H new old X i)) oa).run (s, n) >>= fin)) := by
  induction oa using OracleComp.inductionOn generalizing s n with
  | pure a => exact Aff.const (fin (a, (s, n)))
  | query_bind t k ih =>
    by_cases hpast : i < n * S.slots
    · refine (Aff.const (N := normOut H)
        ((simulateQ (cntImpl H F (hybD H new old old i))
          (liftM ((IdealSpec S).query t) >>= k)).run (s, n) >>= fin)).congr fun X => ?_
      rw [cnt_past H F new old X old i _ s n hpast]
    · rcases drawSim_shape H F t s with hind | ⟨hc, R, hR⟩
      · refine (Aff.bind ((simRunImpl (drawSim H F (fun _ => old)) t).run s)
          (fun X z => (simulateQ (cntImpl H F (hybD H new old X i)) (k z.1)).run
            (z.2, n + runCost H t s) >>= fin)
          (fun z => ih z.1 z.2 (n + runCost H t s))).congr fun X => ?_
        rw [cnt_run_query_bind, hind (hybD H new old X i n) (fun _ => old)]
        erw [bind_assoc]
        rfl
      · by_cases hfut : (n + 1) * S.slots ≤ i
        · have hD : ∀ X, hybD H new old X i n = fun _ => new := fun X => funext fun sl =>
            famDraw_of_gt new old X (by
              have := sl.isLt
              rw [Nat.succ_mul] at hfut
              omega)
          refine (Aff.bind ((simRunImpl (drawSim H F (fun _ => new)) t).run s)
            (fun X z => (simulateQ (cntImpl H F (hybD H new old X i)) (k z.1)).run
              (z.2, n + runCost H t s) >>= fin)
            (fun z => ih z.1 z.2 (n + runCost H t s))).congr fun X => ?_
          rw [cnt_run_query_bind, hD X]
          erw [bind_assoc]
        · have hnext : i < (n + 1) * S.slots := by omega
          refine (aff_finMapM (normOut H) new old i S.slots (n * S.slots)
            (fun d' => R d' >>= fun z =>
              (simulateQ (cntImpl H F (hybD H new old old i)) (k z.1)).run (z.2, n + 1) >>=
                fin)).congr fun X => ?_
          rw [cnt_run_query_bind, hR, hc]
          erw [bind_assoc, bind_assoc]
          refine congrArg prEvent (bind_congr fun d => bind_congr fun z => ?_)
          rw [cnt_past H F new old X old i _ z.2 (n + 1) hnext]

/-- **No slot is drawn at or beyond the place `qS * K`.** For a program that starts at most
`q` attempts, from a count `n` and a state with `w` waiting sessions such that
`n + w + q ≤ qS`: the run of the hybrid whose open place is `qS * K` is the run in which every
slot is drawn by `new`. -/
theorem cnt_reach (new old X : ProbComp (H.Seed × Option S.Mask × S.Rk)) (qS : ℕ) {α : Type}
    (oa : OracleComp (IdealSpec S) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isIdealAttemptStart S t = true) q)
    (s : SimTrack S × SimState H) (n : ℕ) (hb : n + waiting s.2.sess + q ≤ qS) :
    (simulateQ (cntImpl H F (hybD H new old X (qS * S.slots))) oa).run (s, n) =
      (simulateQ (cntImpl H F (fun _ _ => new)) oa).run (s, n) := by
  induction oa using OracleComp.inductionOn generalizing q s n with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    rw [cnt_run_query_bind, cnt_run_query_bind]
    have hstep : (simRunImpl (drawSim H F (hybD H new old X (qS * S.slots) n)) t).run s =
        (simRunImpl (drawSim H F (fun _ => new)) t).run s := by
      rcases drawSim_shape H F t s with hind | ⟨hc, R, hR⟩
      · exact hind _ _
      · have hw := waiting_pos_of_runCost H t s hc
        have hn : n + 1 ≤ qS := by omega
        have hD : hybD H new old X (qS * S.slots) n = fun _ => new := funext fun sl =>
          famDraw_of_gt new old X (by
            have h1 := sl.isLt
            have h2 := Nat.mul_le_mul_right S.slots hn
            rw [Nat.succ_mul] at h2
            omega)
        rw [hD]
    rw [hstep]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz =>
      ih z.1 (hcont z.1) z.2 (n + runCost H t s) ?_
    have hp := drawSim_wait H F _ t s z hz
    by_cases hC : isIdealAttemptStart S t = true
    · have hpos : 0 < q := hcan.resolve_left (not_not.2 hC)
      simp only [hC, ↓reduceIte] at hp ⊢
      omega
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      omega

end Group101Proof
