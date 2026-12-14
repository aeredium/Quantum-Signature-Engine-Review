import Group101Proof.Sim.G4Stop

/-!
# The two events with marks, as sums over the attempts revealed and the slots

`Sim/Plan.md`, section 5, game G4, goal (m1). In the game G4a with marks an attempt is
revealed by a `round2` on a session that waits, and a session waits only after a `start` or
a `next`. So an adversary that starts at most `qS` attempts has at most `qS` attempts
revealed, and an event of the marks is at most the sum, over the numbers below `qS`, of the
event of that number, which `g4m_mark_eq_stop` reads on the game stopped.

* `round3B_wait`, `finishB_wait`, `sideStepM_sess`, `implM_wait`: the number of the attempts
  revealed and the number of the sessions that wait rise together by at most one, at a query
  that starts an attempt;
* `gameM_mem`, `g4m_n_le`: at most `qS` attempts are revealed;
* `seedTest`, `cmtTest`, `markTest`: the tests of the marks of one attempt that one distinguisher can read: the mark
  of the slot whose index is `j` is set, or the mark of the attempt is set;
* `g4m_exists_le_stop`: an event of the marks of some attempt revealed and some index below a
  number, as a sum over the attempts and the indices of the games stopped;
* `g4m_seedMarked_le_stop`, `g4m_cmtMarked_le_stop`: the two events, each as such a sum;
* `g4m_marked_le_stop`: the two events together, as one sum over the attempts and the slots
  of the game stopped with the test `markTest`. It is the form in which one distinguisher
  that draws an attempt and a slot serves both events.

The hypotheses are the number of attempts of the adversary and, for the last, a slot.
Nothing here bounds a probability by a number.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The attempts revealed and the sessions that wait -/

/-- A `round3` of G4a lets no new session wait. -/
theorem round3B_wait (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) :
    waiting z.2.g.st.sess ≤ waiting y.g.st.sess := by
  have hset : ∀ (X : G3St H) (v : Option (SimSess S)), Shrink y X → isCommitted v = false →
      waiting (y.keep (X.setSess sid v)).g.st.sess ≤ waiting y.g.st.sess := fun X v hX hv => by
    change waiting (Function.update X.g.st.sess sid v) ≤ _
    rw [hX.2]
    exact waiting_update_of_not _ sid v hv
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hc
    rw [round3B_some H p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkept] at hz
    unfold r3Form at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_shrink H _ y r hr
    unfold r3Rest at hz
    split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact hset (r.2.mark false) _ s1 rfl
      · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have s2 := base4a_run_shrink H _ _ z1 hz1
        rw [mem_pure_eq hz]
        exact hset z1.2 _ (s1.trans (Shrink.trans ⟨fun _ ht => ht, rfl⟩ s2)) rfl
    · rw [mem_pure_eq hz]
      exact hset r.2 _ s1 rfl
  · rw [round3B_else H p sid w y hc] at hz
    rw [mem_pure_eq hz]
    exact Nat.le_refl _

/-- A `finish` of G4a lets no new session wait. -/
theorem finishB_wait (sid : B32) (zz : Party → Slot S → Option S.Resp) (y : G3St H)
    (z : Option S.Sig × G3St H) (hz : z ∈ support (finishB (base4a H) sid zz y)) :
    waiting z.2.g.st.sess ≤ waiting y.g.st.sess := by
  by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    rw [finishB_some H sid zz y k msg ctx n w zOwn hk hs] at hz
    unfold finForm at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_shrink H _ y r hr
    rw [mem_pure_eq hz]
    change waiting (Function.update r.2.g.st.sess sid _) ≤ _
    rw [s1.2]
    exact waiting_update_of_not _ sid _ rfl
  · rw [finishB_else H sid zz y hc] at hz
    rw [mem_pure_eq hz]
    exact Nat.le_refl _

/-- What G4a adds at a `round2`, with the marks, leaves the sessions. -/
theorem sideStepM_sess (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (m : (Slot S → Bool) × G3St H) (hm : m ∈ support (sideStepM H seed sid o y)) :
    m.2.g.st.sess = y.g.st.sess := by
  have hv : ((), m.2) ∈ support (sideStepV H seed sid o y) := by
    rw [← sideStepM_proj H seed sid o y, support_map]
    exact ⟨m, hm, rfl⟩
  exact (sideStepV_kept H seed sid o y ((), m.2) hv).1

variable {H} in
/-- The number of the attempts revealed after a `round2`: one more where it was answered. -/
theorem G4Aux.reveal_n (a : G4Aux S) (o : Option (Slot S → S.Rk)) (bits : Slot S → Bool)
    (b : Bool) : (a.reveal o bits b).n = a.n + (if o.isSome = true then 1 else 0) := by
  rcases o with _ | w <;> rfl

/-- **The attempts revealed and the sessions that wait, after a query of the adversary**:
together they are at most what they were, and one more after a query that starts an
attempt. -/
theorem implM_wait (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G3St H) × G4Aux S)
    (w : (IdealSpec S).Range t × ((SimTrack S × G3St H) × G4Aux S))
    (hw : w ∈ support ((implM H p t).run s)) :
    w.2.2.n + waiting w.2.1.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess +
      (if isIdealAttemptStart S t = true then 1 else 0) +
      (if isIdealAttemptStart S t = true then 0 else 0) := by
  rcases t with t | q
  · rw [implM_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have e := (base4a_shrink H t s.1.2 a ha).2
    have h0 : s.2.n + waiting a.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess := by rw [e]
    exact le_trans h0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [implM_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    cases q with
    | start sid msg ctx =>
      change a ∈ support (liftAux H s.2 (sign4a H true p (.start sid msg ctx) s.1.2)) at ha
      unfold liftAux at ha
      rw [support_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h := (sign3_open_kept H true p (.start sid msg ctx) rfl s.1.2 b hb).2
      change s.2.n + waiting b.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess + 1 + 0
      omega
    | next sid =>
      change a ∈ support (liftAux H s.2 (sign4a H true p (.next sid) s.1.2)) at ha
      unfold liftAux at ha
      rw [support_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h := (sign3_open_kept H true p (.next sid) rfl s.1.2 b hb).2
      change s.2.n + waiting b.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess + 1 + 0
      omega
    | round3 sid w0 =>
      change a ∈ support (liftAux H s.2 (sign4a H true p (.round3 sid w0) s.1.2)) at ha
      unfold liftAux at ha
      rw [support_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h := round3B_wait H p sid w0 s.1.2 b hb
      change s.2.n + waiting b.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess + 0 + 0
      omega
    | finish sid zz =>
      change a ∈ support (liftAux H s.2 (sign4a H true p (.finish sid zz) s.1.2)) at ha
      unfold liftAux at ha
      rw [support_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h := finishB_wait H sid zz s.1.2 b hb
      change s.2.n + waiting b.2.g.st.sess ≤ s.2.n + waiting s.1.2.g.st.sess + 0 + 0
      omega
    | round2 sid cmt =>
      change a ∈ support (round2M H p sid cmt s.1.2 s.2) at ha
      unfold round2M at ha
      obtain ⟨seed, -, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      obtain ⟨m, hm, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [mem_pure_eq ha]
      have e1 := sideStepM_sess H seed sid r.1 _ m hm
      have e2 := (dropWritten_shrink H r.1 r.2).2
      have hcase := (sign3_round2_kept H true p sid cmt s.1.2 r hr).2
      have hn := s.2.reveal_n r.1 m.1 (cmtKept H r.1 s.1.2)
      have h0 : (s.2.reveal r.1 m.1 (cmtKept H r.1 s.1.2)).n + waiting m.2.g.st.sess ≤
          s.2.n + waiting s.1.2.g.st.sess := by
        rw [e1, e2, hn]
        rcases hcase with ⟨hnone, hs⟩ | hlt
        · rw [hnone, hs]
          exact Nat.le_refl _
        · split <;> omega
      exact le_trans h0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-! ## At most `qS` attempts are revealed -/

/-- What the game G4a with marks is made of: the first stage, the second stage against the
handler with marks, and the verification. -/
theorem gameM_mem (A : IdealAdversary S) (z : Bool × G3St H × G4Aux S)
    (hz : z ∈ support (gameM H A)) :
    ∃ (rho : B32) (z1 : ((Party → S.Rk) × A.St) × G3St H) (piece : S.Piece) (k : SimKey S)
      (st : A.St) (th : S.Rk) (pk : S.PK)
      (y : (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G3St H) × G4Aux S)) (v : Bool × G3St H),
      z1 ∈ support ((simulateQ (base4a H) (A.choose rho)).run (G3St.init H)) ∧
      y ∈ support ((simulateQ (implM H piece) (A.main st th pk)).run
        ((⟨[], []⟩, z1.2.setKey k), G4Aux.init)) ∧
      v ∈ support ((simulateQ (base4a H)
        (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2) ∧
      z.2 = (v.2, y.2.2) := by
  unfold gameM at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  exact ⟨rho, z1, piece, _, _, _, _, y, v, hz1, hy, hv, rfl⟩

/-- **An adversary that starts at most `qS` attempts has at most `qS` attempts revealed**
(`Sim/Plan.md`, G4, (m1)). -/
theorem g4m_n_le (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO)
    (z : Bool × G3St H × G4Aux S) (hz : z ∈ support (g4mRun H A)) : z.2.2.n ≤ qS := by
  obtain ⟨rho, z1, piece, k, st, th, pk, y, v, h1, h2, -, e⟩ := gameM_mem H A z hz
  rw [e]
  have h := run_count (implM H piece)
    (fun s : (SimTrack S × G3St H) × G4Aux S => s.2.n + waiting s.1.2.g.st.sess)
    (fun t => isIdealAttemptStart S t = true) (fun t => isIdealAttemptStart S t = true) 0
    (fun t s w hw => implM_wait H piece t s w hw) _ (hA.1 st th pk) (hA.1 st th pk) _ y h2
  have e0 : waiting (z1.2.setKey k).g.st.sess = 0 := by
    change waiting z1.2.g.st.sess = 0
    rw [(base4a_run_shrink H _ _ z1 h1).2]
    exact waiting_none
  change y.2.2.n + waiting y.2.1.2.g.st.sess ≤
    0 + waiting (z1.2.setKey k).g.st.sess + qS + 0 * qS at h
  rw [e0] at h
  change y.2.2.n ≤ qS
  omega

/-! ## The events as sums over the games stopped -/

/-- **The test of the marks of one attempt that the distinguisher reads**: the mark of the
slot whose index is `j` is set, or the mark of the attempt is set. -/
def markTest (j : ℕ) (bs : Slot S → Bool) (bc : Bool) : Bool :=
  decide (∃ s : Slot S, s.val = j ∧ bs s = true) || bc

/-- The test "the mark of the slot whose index is `j` is set". -/
def seedTest (j : ℕ) (bs : Slot S → Bool) (_ : Bool) : Bool :=
  decide (∃ s : Slot S, s.val = j ∧ bs s = true)

/-- The test "the mark of the attempt is set". -/
def cmtTest (_ : Slot S → Bool) (bc : Bool) : Bool := bc

/-- **An event of the marks of some attempt revealed, at some index below a number, as a
sum over the games stopped** (`Sim/Plan.md`, G4, (m1)). For an adversary that starts at most
`qS` attempts and a family `Q` of tests of the marks of one attempt: the probability that
some attempt revealed and some index below `K'` meet their test is at most the sum, over the
numbers below `qS` and the indices below `K'`, of the probability that the game stopped at
the `round2` that reveals the attempt of that number says that the test holds. -/
theorem g4m_exists_le_stop (Q : ℕ → (Slot S → Bool) → Bool → Bool) (K' : ℕ)
    (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[∃ i, i < z.2.2.n ∧ ∃ j, j < K' ∧
        Q j (z.2.2.seedMark i) (z.2.2.cmtMark i) = true] ≤
      ∑ i ∈ Finset.range qS, ∑ j ∈ Finset.range K',
        Pr{let b ← stopM H i (Q j) A}[b = true] := by
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _
    (fun z => ∃ i, i < qS ∧ ∃ j, j < K' ∧
      (i < z.2.2.n ∧ Q j (z.2.2.seedMark i) (z.2.2.cmtMark i) = true)) fun z hz hE => ?_) ?_
  · obtain ⟨i, hi, j, hj, hq⟩ := hE
    exact ⟨i, lt_of_lt_of_le hi (g4m_n_le H A hA z hz), j, hj, hi, hq⟩
  · refine le_trans (prEvent_exists_lt_le (g4mRun H A) _ qS) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (prEvent_exists_lt_le (g4mRun H A)
      (fun j z => i < z.2.2.n ∧ Q j (z.2.2.seedMark i) (z.2.2.cmtMark i) = true) K')
      (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    exact g4m_mark_eq_stop H i (Q j) A

/-- **A mark of a slot is set, as a sum over the attempts and the slots of the games
stopped** (`Sim/Plan.md`, G4, (m1)). -/
theorem g4m_seedMarked_le_stop (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[z.2.2.SeedMarked] ≤
      ∑ i ∈ Finset.range qS, ∑ j ∈ Finset.range S.slots,
        Pr{let b ← stopM H i (seedTest j) A}[b = true] := by
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _ _ fun z _ hE => ?_)
    (g4m_exists_le_stop H (fun j => seedTest j) S.slots A hA)
  obtain ⟨i, hi, s, hs⟩ := hE
  exact ⟨i, hi, s.val, s.isLt, decide_eq_true ⟨s, rfl, hs⟩⟩

/-- **The mark of an attempt is set, as a sum over the attempts of the games stopped**
(`Sim/Plan.md`, G4, (m1)). -/
theorem g4m_cmtMarked_le_stop (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[z.2.2.CmtMarked] ≤
      ∑ i ∈ Finset.range qS, Pr{let b ← stopM H i cmtTest A}[b = true] := by
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _ _ fun z _ hE => ?_)
    (le_trans (g4m_exists_le_stop H (fun _ => cmtTest) 1 A hA)
      (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
  · obtain ⟨i, hi, hc⟩ := hE
    exact ⟨i, hi, 0, Nat.lt_succ_self 0, hc⟩
  · rw [Finset.sum_range_one]

/-- **A mark of a slot or of an attempt is set, as one sum over the attempts and the slots
of the game stopped with the test `markTest`** (`Sim/Plan.md`, G4, (m1)). In a scheme with a
slot, for an adversary that starts at most `qS` attempts. One test serves both events: the
mark of an attempt is read with every slot of it. -/
theorem g4m_marked_le_stop (hK : 0 < S.slots) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4mRun H A}[z.2.2.SeedMarked ∨ z.2.2.CmtMarked] ≤
      ∑ i ∈ Finset.range qS, ∑ j ∈ Finset.range S.slots,
        Pr{let b ← stopM H i (markTest j) A}[b = true] := by
  refine le_trans (prEvent_mono_of_support (g4mRun H A) _ _ fun z _ hE => ?_)
    (g4m_exists_le_stop H (fun j => markTest j) S.slots A hA)
  rcases hE with ⟨i, hi, s, hs⟩ | ⟨i, hi, hc⟩
  · exact ⟨i, hi, s.val, s.isLt,
      Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true ⟨s, rfl, hs⟩))⟩
  · exact ⟨i, hi, 0, hK, Bool.or_eq_true_iff.mpr (Or.inr hc)⟩

end Group101Proof
