import Group101Proof.Sim.G2Marks

/-!
# The count with the attempts that were left

`Sim/Plan.md`, section 5, game G2, point (c), and section 8, goal 5, (d5). The input of the
commitments of an attempt is counted against three things: the list of the inputs asked, the
attempts that wait, and the attempts that were left while they waited. `Sim/G2Count.lean` and
`Sim/G2Mono.lean` bound the first two. This file bounds the three together, in the game G2b
with its attempts counted (`Sim/G2Marks.lean`), where the number of attempts left is carried
beside the state:

* `leftInc`, `auxUpd_left`: the number of attempts left rises by one at a `next` on a session
  that waits, once the signer is told the key, and at no other query;
* `implX_left_count`: a query of the adversary raises the length of the list, the sum over the
  sessions and the number of attempts left together by at most 1 if it is a hash query, by at
  most the cost of an attempt if it starts one, and by nothing otherwise. A `next` on a
  session that waits leaves the sum as it was and counts one attempt left, which the cost of
  an attempt pays for, since it is at least 1;
* `gameX_left_le`, `g2m_left_le`: under `HashCostBound` and `SimBudget`, for an adversary
  bounded as the lemma asks, at the end of the game the list, the sum over the sessions and
  the attempts left are together at most `qROs`;
* `g2m_three_le`: so are the list, the sessions that wait and the attempts left.

No constant fell short: the count stays within `qROs`, the number of the budget.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- By how much a query raises the number of attempts left: by one if it is a `next` on a
session that waits and the signer was told the key. -/
def leftInc : (IdealSpec S).Domain → G2St H → ℕ
  | .inr (.next sid), x => if x.st.key.isSome && isCommitted (x.st.sess sid) then 1 else 0
  | _, _ => 0

/-- The number of attempts left after a query. -/
theorem auxUpd_left (t : (IdealSpec S).Domain) (x y : G2St H) (o : (IdealSpec S).Range t)
    (a : G2Aux H) : (auxUpd t x o y a).left = a.left + leftInc t x := by
  rcases t with t | q
  · rfl
  · cases q with
    | start sid msg ctx =>
      change (if accepted (SignQuery.start sid msg ctx) o = true then a.opened x y sid else a).left =
        a.left + 0
      split <;> rfl
    | next sid =>
      have e : (a.leave x sid).left = a.left +
          (if x.st.key.isSome && isCommitted (x.st.sess sid) then 1 else 0) := by
        unfold G2Aux.leave
        split <;> rfl
      change (if accepted (SignQuery.next sid) o = true then (a.leave x sid).opened x y sid
        else a.leave x sid).left = _
      split
      · exact e
      · exact e
    | round2 sid cmt => rfl
    | round3 sid w => rfl
    | finish sid z => rfl

/-- A session that waits counts the cost of an attempt. -/
theorem remCost_committed {c : HashCost} (v : Option (SimSess S)) (h : isCommitted v = true) :
    remCost S c v = attCost S c := by
  obtain ⟨msg, ctx, n, c0, rfl⟩ := (isCommitted_iff v).mp h
  rfl

variable (H)

include H in
/-- The cost of an attempt is at least 1. -/
theorem attCost_pos {c : HashCost} (hc : HashCostBound S c) : 0 < attCost S c := by
  have h := hashCommit_pos H hc
  unfold attCost
  omega

/-- **What a query of the adversary adds to the list, the sum over the sessions and the
attempts left together** (`Sim/Plan.md`, G2, (d5)): at most 1 if it is a hash query, at most
the cost of an attempt if it starts one, and nothing otherwise. -/
theorem implX_left_count (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) :
    w.2.1.2.st.asked.length + pot S c w.2.1.2.st.sess + w.2.2.left ≤
      s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  obtain ⟨ha, hsh⟩ := implX_cases H op hop p t s w hw
  have hproj : (w.1, w.2.1) ∈
      support ((simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1) := by
    change w ∈ support ((fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
      (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
        (simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1) at hw
    rw [support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact hb
  have hcnt := sim2_count_gen H (hash2 H false) (op s.2) (revealKept H)
    (fun t x z hz => ⟨(hash2_inert H false t x z hz).1, hash2_asked_le H false t x z hz⟩)
    (fun k sid x z hz => by
      obtain ⟨r1, u, -, e⟩ := hop s.2 k sid x z hz
      rw [e])
    (fun k sid c0 x z hz => ⟨(revealKept_keeps H k sid c0 x z hz).1,
      revealKept_asked H k sid c0 x z hz⟩) hc p t s.1 (w.1, w.2.1) hproj
  change w.2.1.2.st.asked.length + pot S c w.2.1.2.st.sess ≤ _ at hcnt
  rw [ha, auxUpd_left]
  by_cases h0 : leftInc t s.1.2 = 0
  · rw [h0]
    omega
  · rcases t with t | q
    · exact absurd rfl h0
    · cases q with
      | start sid msg ctx => exact absurd rfl h0
      | round2 sid cmt => exact absurd rfl h0
      | round3 sid w0 => exact absurd rfl h0
      | finish sid z => exact absurd rfl h0
      | next sid =>
        have hcond : (s.1.2.st.key.isSome && isCommitted (s.1.2.st.sess sid)) = true := by
          by_contra hne
          apply h0
          change (if (s.1.2.st.key.isSome && isCommitted (s.1.2.st.sess sid)) = true then 1
            else 0) = 0
          rw [ite_eq_right hne]
        have hcom : isCommitted (s.1.2.st.sess sid) = true := by
          rcases h : isCommitted (s.1.2.st.sess sid) with _ | _
          · rw [h, Bool.and_false] at hcond
            cases hcond
          · rfl
        have hinc : leftInc (Sum.inr (SignQuery.next sid)) s.1.2 = 1 := by
          change (if (s.1.2.st.key.isSome && isCommitted (s.1.2.st.sess sid)) = true then 1
            else 0) = 1
          rw [ite_eq_left hcond]
        have hpos := attCost_pos H hc
        have e1 : isIdealSchemeHash S (Sum.inr (SignQuery.next sid)) = false := rfl
        have e2 : isIdealAttemptStart S (Sum.inr (SignQuery.next sid)) = true := rfl
        rw [hinc, e1, e2, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
        have hsh' : StepShape (SignQuery.next sid) s.1.2 (accepted (SignQuery.next sid) w.1)
          w.2.1.2 := hsh
        rcases hsh' with ⟨-, -, hno, -⟩ | ⟨k, r1, u, v, -, -, -, hv, -, hy⟩ |
          ⟨sid', ss, k, hq, -, -, hs, hy⟩ | ⟨k, r1, v, ⟨sid', cmt, hq⟩, -⟩ | ⟨r, v, hq, -⟩
        · have h := hno sid rfl
          rw [hcond] at h
          cases h
        · rw [hy]
          have hp := pot_update c s.1.2.st.sess sid v
          rw [remCost_committed v hv, remCost_committed _ hcom] at hp
          change s.1.2.st.asked.length + pot S c (Function.update s.1.2.st.sess sid v) + _ ≤ _
          omega
        · cases hq
          rw [hy]
          have hp := pot_update c s.1.2.st.sess sid (some { ss with phase := SimPhase.closed })
          rw [remCost_committed _ hcom] at hp
          have hz : remCost S c (some { ss with phase := SimPhase.closed }) = 0 := rfl
          change s.1.2.st.asked.length + pot S c (Function.update s.1.2.st.sess sid
            (some { ss with phase := SimPhase.closed })) + _ ≤ _
          omega
        · cases hq
        · cases hq

/-- **The list, the sum over the sessions and the attempts left, at the end of a game with
its attempts counted** (`Sim/Plan.md`, G2, (d5)). Under `HashCostBound` and `SimBudget`, for
an adversary that starts at most `qS` attempts and asks the hash functions at most `qRO`
times: together they are at most `qROs`. -/
theorem gameX_left_le (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H × G2Aux H) (hz : z ∈ support (gameX H op A)) :
    z.2.1.st.asked.length + pot S c z.2.1.st.sess + z.2.2.left ≤ qROs := by
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  obtain ⟨rho, z1, piece, k, st, th, pk, y, v, h1, h2, h3, e⟩ := gameX_mem H op A z hz
  rw [e]
  change v.2.st.asked.length + pot S c v.2.st.sess + y.2.2.left ≤ qROs
  have e1 := base2_asked_le H false _ (ha rho) (G2St.init H) z1 h1
  have i1 := (base2_run_rel H _ _ z1 h1).2.2.2.1
  have e2 := run_count (implX H op piece)
    (fun s : (SimTrack S × G2St H) × G2Aux H =>
      s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s w hw => implX_left_count H op hop hc piece t s w hw) _
    (hbm st th pk) (hS st th pk) _ y h2
  have e3 := base2_asked_le H false _ (hc.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.1.2 v h3
  have i3 := (base2_run_rel H _ _ v h3).2.2.2.1
  rw [i3]
  have e0 : (G2St.init H).st.asked.length = 0 := rfl
  have ep : pot S c (z1.2.setKey k).st.sess = 0 := by
    change pot S c z1.2.st.sess = 0
    rw [i1]
    exact pot_none c
  dsimp only at e2
  rw [ep] at e2
  change y.2.1.2.st.asked.length + pot S c y.2.1.2.st.sess + y.2.2.left ≤
    z1.2.st.asked.length + 0 + 0 + b + attCost S c * qS at e2
  rw [attCost_eq] at e2
  unfold SimBudget at hb
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  omega

/-- **The count of G2b with the attempts that were left** (`Sim/Plan.md`, G2, (d5)): at the
end of the game G2b with its attempts counted, the list of the inputs asked, the sum over the
sessions of what the signer may still add to it, and the attempts that were left while they
waited, are together at most `qROs`. -/
theorem g2m_left_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H × G2Aux H) (hz : z ∈ support (g2mRun H A)) :
    z.2.1.st.asked.length + pot S c z.2.1.st.sess + z.2.2.left ≤ qROs :=
  gameX_left_le H (fun _ => openCmt H false) (opSpec_openCmt H) hc hb A hA z hz

/-- **The three things the input of an attempt is counted against** (`Sim/Plan.md`, G2,
point (c)): at the end of the game G2b with its attempts counted, the list of the inputs
asked, the sessions that wait and the attempts that were left are together at most `qROs`. -/
theorem g2m_three_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G2St H × G2Aux H) (hz : z ∈ support (g2mRun H A)) :
    z.2.1.st.asked.length + waiting z.2.1.st.sess + z.2.2.left ≤ qROs :=
  le_trans (Nat.add_le_add_right
    (Nat.add_le_add_left (waiting_le_pot (hashCommit_pos H hc) _) _) _)
    (g2m_left_le H hc hb A hA z hz)

end Group101Proof
