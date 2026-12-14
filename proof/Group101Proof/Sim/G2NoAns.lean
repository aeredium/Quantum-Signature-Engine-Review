import Group101Proof.Sim.G2Until

/-!
# The game in which the attempt number `j` keeps no answer

`Sim/Plan.md`, section 5, game G2, goal (d4), the second game of sub-goal (i). The game G2b
with its attempts counted is changed at one step: the step that starts the attempt number `j`
puts the answers kept and the flag back as they were before it. So that attempt keeps no
answer, and no vector of it is an input that the game watches. Every other step is the step of
G2b. The game does not depend on any vector handed in from outside.

* `auxSign_n`, `auxSign_att_eq`, `auxSign_bad`, `auxSign_inp_of_lt`, `auxSign_mark_of_lt`:
  what is beside the state after a signing query, written out;
* `unKeep`, `implN`, `implN_mem`: the handler of the second game, and what a step of it is;
* `InvN`, `implN_inv`: the invariant of the second game. A session that waits and whose
  attempt is not number `j` keeps what the party holds after round 1, with an answer kept at
  the input recorded for its attempt; every attempt that was started, but for number `j`,
  waits, or was left and is counted among the attempts left, or has its input in the table;
  an answer is kept only at the input of an attempt that was started and is not number `j`;
  and nothing is recorded for an attempt that has not started;
* `implN_listed`, `implN_suffix`, `implN_tab_mono`: every input of the table is on the list,
  the list never shrinks and the table loses no input;
* `implN_left_count`: the count of `Sim/G2Left.lean` for a step of the second game;
* `endN`, `stopN`: the second game stopped at the `round2` of the attempt number `j`, which
  gives its last state and what is beside it.

No hypothesis on the scheme is used but in the count, which uses `HashCostBound`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-! ## What is beside the state after a signing query, written out -/

/-- The number of attempts after a signing query: one more if the query starts an attempt and
is answered. -/
theorem auxSign_n (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) :
    (auxSign q x ans y a).n = a.n + (if (q.startsAttempt && ans) = true then 1 else 0) := by
  cases q with
  | start sid msg ctx => cases ans <;> rfl
  | next sid =>
    cases ans
    · exact (leave_frame a x sid).1
    · change (a.leave x sid).n + 1 = a.n + 1
      rw [(leave_frame a x sid).1]
  | round2 sid cmt => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- The numbers of the attempts of the sessions after a signing query: the session of a query
that starts an attempt and is answered takes the next number. -/
theorem auxSign_att_eq (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) :
    (auxSign q x ans y a).att =
      if (q.startsAttempt && ans) = true then Function.update a.att (qsid q) a.n else a.att := by
  cases q with
  | start sid msg ctx => cases ans <;> rfl
  | next sid =>
    cases ans
    · exact (leave_frame a x sid).2.2.2
    · change Function.update (a.leave x sid).att sid (a.leave x sid).n = Function.update a.att sid a.n
      rw [(leave_frame a x sid).1, (leave_frame a x sid).2.2.2]
  | round2 sid cmt => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- What is beside the state after a signing query does not read the flag of the state
after. -/
theorem auxSign_bad (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) (b : Bool) :
    auxSign q x ans ({ y with bad := b } : G2St H) a = auxSign q x ans y a := by
  cases q <;> rfl

/-- A signing query leaves the input recorded for an attempt that was started. -/
theorem auxSign_inp_of_lt (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) (i : ℕ)
    (hi : i < a.n) : (auxSign q x ans y a).inp i = a.inp i := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · rfl
    · exact Function.update_of_ne (Nat.ne_of_lt hi) _ _
  | next sid =>
    cases ans
    · exact congrFun (leave_frame a x sid).2.1 i
    · change Function.update (a.leave x sid).inp (a.leave x sid).n _ i = a.inp i
      rw [(leave_frame a x sid).1, Function.update_of_ne (Nat.ne_of_lt hi),
        (leave_frame a x sid).2.1]
  | round2 sid cmt => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- A query of the adversary leaves the input recorded for an attempt that was started. -/
theorem auxUpd_inp_of_lt (t : (IdealSpec S).Domain) (x y : G2St H) (o : (IdealSpec S).Range t)
    (a : G2Aux H) (i : ℕ) (hi : i < a.n) : (auxUpd t x o y a).inp i = a.inp i := by
  rcases t with t | q
  · rfl
  · exact auxSign_inp_of_lt q x y _ a i hi

/-- The mark of an attempt that was started is set after a signing query only if it was set,
or its input was met by the query. -/
theorem auxSign_mark_of_lt (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) (i : ℕ)
    (hi : i < a.n) (h : (auxSign q x ans y a).mark i = true) :
    a.mark i = true ∨ hitAt x y (a.inp i) = true := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · exact Or.inl h
    · change Function.update a.mark a.n _ i = true at h
      rw [Function.update_of_ne (Nat.ne_of_lt hi)] at h
      exact Or.inl h
  | next sid =>
    cases ans
    · change (a.leave x sid).mark i = true at h
      rw [(leave_frame a x sid).2.2.1] at h
      exact Or.inl h
    · change Function.update (a.leave x sid).mark (a.leave x sid).n _ i = true at h
      rw [(leave_frame a x sid).1, Function.update_of_ne (Nat.ne_of_lt hi),
        (leave_frame a x sid).2.2.1] at h
      exact Or.inl h
  | round2 sid cmt => exact Or.inl h
  | round3 sid w => exact Bool.or_eq_true_iff.mp h
  | finish sid z => exact Bool.or_eq_true_iff.mp h

/-- What a `next` does to the number of attempts left: it never lowers it, and it raises it
when the signer was told a key and the session waits. -/
theorem leave_left (a : G2Aux H) (x : G2St H) (sid : B32) :
    a.left ≤ (a.leave x sid).left ∧
      (x.st.key.isSome = true → isCommitted (x.st.sess sid) = true →
        a.left < (a.leave x sid).left) := by
  unfold G2Aux.leave
  split
  · exact ⟨Nat.le_succ _, fun _ _ => Nat.lt_succ_self _⟩
  · rename_i h
    refine ⟨le_refl _, fun h1 h2 => ?_⟩
    rw [h1, h2] at h
    exact absurd rfl h

/-- Every shape of a signing query leaves the table with every input it held. -/
theorem StepShape.tab_mono {q : SignQuery S} {x y : G2St H} {ans : Bool}
    (h : StepShape q x ans y) (t : S.ιRO) (ht : (x.st.tab t).isSome = true) :
    (y.st.tab t).isSome = true := by
  rcases h with ⟨rfl, -, -, -⟩ | ⟨k, r1, u, v, -, -, -, -, -, rfl⟩ | ⟨sid, ss, k, -, -, -, -, rfl⟩ |
    ⟨k, r1, v, -, -, -, -, -, rfl⟩ | ⟨r, v, -, -, hr, -, -, -, rfl⟩
  · exact ht
  · exact ht
  · exact ht
  · exact (writeKept_tab H _ x).1 t ht
  · exact hr.2.2.2.2.1 t ht

/-! ## The invariant of the second game -/

/-- **The invariant of the game in which the attempt number `j` keeps no answer.** -/
def InvN (j : ℕ) (x : G2St H) (a : G2Aux H) : Prop :=
  (∀ sid, isCommitted (x.st.sess sid) = true → a.att sid ≠ j → a.att sid < a.n ∧
    ∃ (k : SimKey S) (r1 : Round1State S), x.st.key = some k ∧ x.kept sid = some r1 ∧
      a.inp (a.att sid) = some (H.cmtIn k.tr k.h r1.w) ∧
      (x.pend (H.cmtIn k.tr k.h r1.w)).isSome = true) ∧
  (∃ F : Finset ℕ, F.card ≤ a.left ∧ ∀ i, i < a.n → i ≠ j →
    i ∈ F ∨ (∃ sid, isCommitted (x.st.sess sid) = true ∧ a.att sid = i) ∨
      ∃ t, a.inp i = some t ∧ (x.st.tab t).isSome = true) ∧
  (∀ t, (x.pend t).isSome = true → ∃ i, i < a.n ∧ i ≠ j ∧ a.inp i = some t) ∧
  (∀ i, a.n ≤ i → a.inp i = none ∧ a.mark i = false)

/-- **What keeps the invariant when no attempt starts**: one session may stop waiting, and
then its attempt is counted among the attempts left or has its input in the table. -/
theorem InvN.frame {j : ℕ} {x y : G2St H} {a a' : G2Aux H} (h : InvN j x a) (sid0 : B32)
    (hs : ∀ sid, sid ≠ sid0 → y.st.sess sid = x.st.sess sid)
    (hs0 : isCommitted (y.st.sess sid0) = true → isCommitted (x.st.sess sid0) = true)
    (hk : y.st.key = x.st.key) (hkept : y.kept = x.kept) (hp : y.pend = x.pend)
    (ht : ∀ t, (x.st.tab t).isSome = true → (y.st.tab t).isSome = true)
    (hn : a'.n = a.n) (hatt : a'.att = a.att) (hinp : a'.inp = a.inp)
    (hleft : a.left ≤ a'.left) (hmark : ∀ i, a.n ≤ i → a'.mark i = false)
    (hacc : isCommitted (x.st.sess sid0) = true → isCommitted (y.st.sess sid0) = false →
      a.att sid0 ≠ j → a.left < a'.left ∨
        ∃ t, a.inp (a.att sid0) = some t ∧ (y.st.tab t).isSome = true) : InvN j y a' := by
  obtain ⟨h1, ⟨F, hF, h2⟩, h3, h4⟩ := h
  have hcom : ∀ sid, isCommitted (y.st.sess sid) = true → isCommitted (x.st.sess sid) = true :=
    fun sid hc => by
      rcases eq_or_ne sid sid0 with rfl | hne
      · exact hs0 hc
      · rwa [hs sid hne] at hc
  refine ⟨fun sid hc hj => ?_, ?_, fun t ht' => ?_, fun i hi => ?_⟩
  · rw [hatt] at hj ⊢
    rw [hn, hinp, hk, hkept, hp]
    exact h1 sid (hcom sid hc) hj
  · by_cases hc : isCommitted (x.st.sess sid0) = true ∧ isCommitted (y.st.sess sid0) = false ∧
        a.att sid0 ≠ j ∧ a.left < a'.left
    · refine ⟨insert (a.att sid0) F, le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.succ_le_succ hF) hc.2.2.2), fun i hi hij => ?_⟩
      rw [hn] at hi
      rw [hatt, hinp]
      rcases h2 i hi hij with hF' | ⟨sid, hw, hat⟩ | ⟨t, e1, e2⟩
      · exact Or.inl (Finset.mem_insert_of_mem hF')
      · rcases eq_or_ne sid sid0 with rfl | hne
        · rw [← hat]
          exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr (Or.inl ⟨sid, by rw [hs sid hne]; exact hw, hat⟩)
      · exact Or.inr (Or.inr ⟨t, e1, ht t e2⟩)
    · refine ⟨F, le_trans hF hleft, fun i hi hij => ?_⟩
      rw [hn] at hi
      rw [hatt, hinp]
      rcases h2 i hi hij with hF' | ⟨sid, hw, hat⟩ | ⟨t, e1, e2⟩
      · exact Or.inl hF'
      · rcases eq_or_ne sid sid0 with rfl | hne
        · rcases hy : isCommitted (y.st.sess sid) with _ | _
          · rcases hacc hw hy (by rw [hat]; exact hij) with hl | ⟨t, e1, e2⟩
            · exact absurd ⟨hw, hy, by rw [hat]; exact hij, hl⟩ hc
            · rw [hat] at e1
              exact Or.inr (Or.inr ⟨t, e1, e2⟩)
          · exact Or.inr (Or.inl ⟨sid, hy, hat⟩)
        · exact Or.inr (Or.inl ⟨sid, by rw [hs sid hne]; exact hw, hat⟩)
      · exact Or.inr (Or.inr ⟨t, e1, ht t e2⟩)
  · rw [hp] at ht'
    rw [hn, hinp]
    exact h3 t ht'
  · rw [hn] at hi
    rw [hinp]
    exact ⟨(h4 i hi).1, hmark i hi⟩

/-- **The invariant after an attempt has started.** The session `sid` waits with what the
party holds after round 1; an answer is kept at the input of its commitments unless the
attempt is number `j`; an attempt that waited on that session is counted among the attempts
left. -/
theorem InvN.opened {j : ℕ} {x y : G2St H} {a a0 : G2Aux H} (h : InvN j x a) (k : SimKey S)
    (hk : x.st.key = some k) (sid : B32) (r1 : Round1State S) (v : Option (SimSess S))
    (hv : isCommitted v = true) (h0n : a0.n = a.n) (h0a : a0.att = a.att)
    (h0i : a0.inp = a.inp) (h0m : a0.mark = a.mark) (h0l : a.left ≤ a0.left)
    (h0acc : isCommitted (x.st.sess sid) = true → a.left < a0.left)
    (hyk : y.st.key = x.st.key) (hyt : y.st.tab = x.st.tab)
    (hys : y.st.sess = Function.update x.st.sess sid v)
    (hykept : y.kept = Function.update x.kept sid (some r1))
    (hp1 : ∀ t, (x.pend t).isSome = true → (y.pend t).isSome = true)
    (hp2 : a.n ≠ j → (y.pend (H.cmtIn k.tr k.h r1.w)).isSome = true)
    (hp3 : ∀ t, (y.pend t).isSome = true →
      (x.pend t).isSome = true ∨ (a.n ≠ j ∧ t = H.cmtIn k.tr k.h r1.w)) :
    InvN j y (a0.opened x y sid) := by
  obtain ⟨h1, ⟨F, hF, h2⟩, h3, h4⟩ := h
  have he : inpOf x y sid = some (H.cmtIn k.tr k.h r1.w) :=
    inpOf_eq x y k sid r1 hk (by rw [hykept]; exact Function.update_self _ _ _)
  have hinp : ∀ i, i ≠ a.n → (a0.opened x y sid).inp i = a.inp i := fun i hi => by
    change Function.update a0.inp a0.n _ i = a.inp i
    rw [h0n, Function.update_of_ne hi, h0i]
  have hinpn : (a0.opened x y sid).inp a.n = some (H.cmtIn k.tr k.h r1.w) := by
    change Function.update a0.inp a0.n _ a.n = _
    rw [h0n, Function.update_self, he]
  have hattn : (a0.opened x y sid).att sid = a.n := by
    change Function.update a0.att sid a0.n sid = a.n
    rw [Function.update_self, h0n]
  have hatt : ∀ s, s ≠ sid → (a0.opened x y sid).att s = a.att s := fun s hs => by
    change Function.update a0.att sid a0.n s = a.att s
    rw [Function.update_of_ne hs, h0a]
  have hnn : (a0.opened x y sid).n = a.n + 1 := by
    change a0.n + 1 = a.n + 1
    rw [h0n]
  refine ⟨fun s hc hj => ?_, ?_, fun t ht' => ?_, fun i hi => ?_⟩
  · rw [hnn]
    rcases eq_or_ne s sid with rfl | hne
    · rw [hattn] at hj ⊢
      refine ⟨Nat.lt_succ_self _, k, r1, hyk.trans hk, by rw [hykept]; exact Function.update_self _ _ _,
        hinpn, hp2 hj⟩
    · rw [hatt s hne] at hj ⊢
      rw [hys, Function.update_of_ne hne] at hc
      obtain ⟨hlt, k', r1', e1, e2, e3, e4⟩ := h1 s hc hj
      refine ⟨Nat.lt_succ_of_lt hlt, k', r1', hyk.trans e1,
        by rw [hykept, Function.update_of_ne hne]; exact e2,
        by rw [hinp _ (Nat.ne_of_lt hlt)]; exact e3, hp1 _ e4⟩
  · by_cases hc : isCommitted (x.st.sess sid) = true
    · refine ⟨insert (a.att sid) F, le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.succ_le_succ hF) (h0acc hc)), fun i hi hij => ?_⟩
      rw [hnn] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rcases h2 i hlt hij with hF' | ⟨s, hw, hat⟩ | ⟨t, e1, e2⟩
        · exact Or.inl (Finset.mem_insert_of_mem hF')
        · rcases eq_or_ne s sid with rfl | hne
          · rw [← hat]
            exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (Or.inl ⟨s, by rw [hys, Function.update_of_ne hne]; exact hw,
              by rw [hatt s hne]; exact hat⟩)
        · exact Or.inr (Or.inr ⟨t, by rw [hinp i (Nat.ne_of_lt hlt)]; exact e1,
            by rw [hyt]; exact e2⟩)
      · exact Or.inr (Or.inl ⟨sid, by rw [hys, Function.update_self]; exact hv, hattn⟩)
    · refine ⟨F, le_trans hF h0l, fun i hi hij => ?_⟩
      rw [hnn] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rcases h2 i hlt hij with hF' | ⟨s, hw, hat⟩ | ⟨t, e1, e2⟩
        · exact Or.inl hF'
        · rcases eq_or_ne s sid with rfl | hne
          · exact absurd hw hc
          · exact Or.inr (Or.inl ⟨s, by rw [hys, Function.update_of_ne hne]; exact hw,
              by rw [hatt s hne]; exact hat⟩)
        · exact Or.inr (Or.inr ⟨t, by rw [hinp i (Nat.ne_of_lt hlt)]; exact e1,
            by rw [hyt]; exact e2⟩)
      · exact Or.inr (Or.inl ⟨sid, by rw [hys, Function.update_self]; exact hv, hattn⟩)
  · rw [hnn]
    rcases hp3 t ht' with hold | ⟨hnj, rfl⟩
    · obtain ⟨i, hi, hij, e⟩ := h3 t hold
      exact ⟨i, Nat.lt_succ_of_lt hi, hij, by rw [hinp i (Nat.ne_of_lt hi)]; exact e⟩
    · exact ⟨a.n, Nat.lt_succ_self _, hnj, hinpn⟩
  · rw [hnn] at hi
    have hlt : a.n < i := hi
    refine ⟨by rw [hinp i (Nat.ne_of_gt hlt)]; exact (h4 i (Nat.le_of_lt hlt)).1, ?_⟩
    change Function.update a0.mark a0.n _ i = false
    rw [h0n, Function.update_of_ne (Nat.ne_of_gt hlt), h0m]
    exact (h4 i (Nat.le_of_lt hlt)).2

/-- The marks of the attempts that have not started stay down after a step that asks the
hash functions. -/
theorem InvN.hit_mark {j : ℕ} {x : G2St H} {a : G2Aux H} (h : InvN j x a) (x' y' : G2St H)
    (i : ℕ) (hi : a.n ≤ i) : (a.hit x' y').mark i = false := by
  change (a.mark i || hitAt x' y' (a.inp i)) = false
  rw [(h.2.2.2 i hi).1, (h.2.2.2 i hi).2]
  rfl

/-- The invariant after a step that asks the hash functions. -/
theorem InvN.hit {j : ℕ} {x y : G2St H} {a : G2Aux H} (h : InvN j x a) (hr : BaseRel x y)
    (x' y' : G2St H) : InvN j y (a.hit x' y') :=
  h.frame default (fun sid _ => by rw [hr.2.2.2.1]) (fun hc => by rwa [hr.2.2.2.1] at hc)
    hr.2.2.1 hr.2.1 hr.1 hr.2.2.2.2.1 rfl rfl rfl (le_refl _) (fun i hi => h.hit_mark x' y' i hi)
    (fun hc hn => by rw [hr.2.2.2.1, hc] at hn; cases hn)

/-- **A signing query of G2b keeps the invariant.** -/
theorem InvN.sign {j : ℕ} {q : SignQuery S} {x y : G2St H} {ans : Bool} {a : G2Aux H}
    (h : InvN j x a) (hsh : StepShape q x ans y) (hnj : (q.startsAttempt && ans) = true → a.n ≠ j) :
    InvN j y (auxSign q x ans y a) := by
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, hv, hst, rfl⟩ |
    ⟨sid, ss, k, rfl, rfl, hk, hss, rfl⟩ | ⟨k, r1, v, ⟨sid, cmt, rfl⟩, hk, hcom, hkp, hv, rfl⟩ |
    ⟨r, v, hq, hn2, hr, hv, hncom, -, rfl⟩
  · -- refused
    have hf : ∀ a' : G2Aux H, a'.n = a.n → a'.att = a.att → a'.inp = a.inp → a.left ≤ a'.left →
        (∀ i, a.n ≤ i → a'.mark i = false) → InvN j y a' := fun a' e1 e2 e3 e4 e5 =>
      h.frame default (fun _ _ => rfl) (fun hc => hc) rfl rfl rfl (fun _ ht => ht) e1 e2 e3 e4 e5
        (fun hc hn => by rw [hc] at hn; cases hn)
    cases q with
    | start sid msg ctx => exact h
    | next sid =>
      exact hf _ (leave_frame a y sid).1 (leave_frame a y sid).2.2.2 (leave_frame a y sid).2.1
        (leave_left a y sid).1 (fun i hi => by
          change (a.leave y sid).mark i = false
          rw [(leave_frame a y sid).2.2.1]; exact (h.2.2.2 i hi).2)
    | round2 sid cmt => exact h
    | round3 sid w => exact hf _ rfl rfl rfl (le_refl _) (fun i hi => h.hit_mark _ _ i hi)
    | finish sid z => exact hf _ rfl rfl rfl (le_refl _) (fun i hi => h.hit_mark _ _ i hi)
  · -- an attempt started
    have hn := hnj (by rw [hq]; rfl)
    have hp3 : ∀ t, ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) t).isSome = true →
        (x.pend t).isSome = true ∨ (a.n ≠ j ∧ t = H.cmtIn k.tr k.h r1.w) := fun t ht => by
      rcases eq_or_ne t (H.cmtIn k.tr k.h r1.w) with e | e
      · exact Or.inr ⟨hn, e⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at ht
        exact Or.inl ht
    have hp1 : ∀ t, (x.pend t).isSome = true →
        ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) t).isSome = true := fun t ht => by
      rcases eq_or_ne t (H.cmtIn k.tr k.h r1.w) with e | e
      · rw [e, QueryCache.cacheQuery_self]
        rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ e]
        exact ht
    have hp2 : ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) (H.cmtIn k.tr k.h r1.w)).isSome =
        true := by
      rw [QueryCache.cacheQuery_self]
      rfl
    cases q with
    | start sid msg ctx =>
      exact h.opened k hk sid r1 v hv rfl rfl rfl rfl (le_refl _)
        (fun hc => by
          have hno : x.st.sess sid = none := hst rfl
          rw [hno] at hc
          cases hc) rfl rfl rfl rfl hp1 (fun _ => hp2) hp3
    | next sid =>
      exact h.opened k hk sid r1 v hv (leave_frame a x sid).1 (leave_frame a x sid).2.2.2
        (leave_frame a x sid).2.1 (leave_frame a x sid).2.2.1 (leave_left a x sid).1
        (fun hc => (leave_left a x sid).2 (by rw [hk]; rfl) hc) rfl rfl rfl rfl hp1
        (fun _ => hp2) hp3
    | round2 sid cmt => cases hq
    | round3 sid w => cases hq
    | finish sid z => cases hq
  · -- a session closed by a `next`
    refine h.frame sid (fun s hs => Function.update_of_ne hs _ _) (fun hc => ?_) rfl rfl rfl
      (fun _ ht => ht) (leave_frame a x sid).1 (leave_frame a x sid).2.2.2
      (leave_frame a x sid).2.1 (leave_left a x sid).1 (fun i hi => by
        change (a.leave x sid).mark i = false
        rw [(leave_frame a x sid).2.2.1]; exact (h.2.2.2 i hi).2)
      (fun hc _ _ => Or.inl ((leave_left a x sid).2 (by rw [hk]; rfl) hc))
    change isCommitted (Function.update x.st.sess sid _ sid) = true at hc
    rw [Function.update_self] at hc
    cases hc
  · -- the commitments revealed
    obtain ⟨e1, e2, -, e4, e5⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) x
    refine h.frame sid (fun s hs => ?_) (fun hc => ?_) e4 e2 e1
      (writeKept_tab H (H.cmtIn k.tr k.h r1.w) x).1 rfl rfl rfl (le_refl _)
      (fun i hi => (h.2.2.2 i hi).2) (fun hc _ hj => Or.inr ?_)
    · change Function.update (writeKept H (H.cmtIn k.tr k.h r1.w) x).st.sess sid v s = _
      rw [Function.update_of_ne hs, e5]
    · change isCommitted (Function.update (writeKept H (H.cmtIn k.tr k.h r1.w) x).st.sess sid v
        sid) = true at hc
      rw [Function.update_self, hv] at hc
      cases hc
    · obtain ⟨-, k', r1', f1, f2, f3, f4⟩ := h.1 sid hc hj
      rw [hk] at f1
      cases f1
      change x.kept sid = some r1 at hkp
      rw [hkp] at f2
      cases f2
      exact ⟨_, f3, (writeKept_tab H (H.cmtIn k.tr k.h r1.w) x).2 f4⟩
  · -- a public operation of the scheme
    have hf : ∀ a' : G2Aux H, a'.n = a.n → a'.att = a.att → a'.inp = a.inp → a.left ≤ a'.left →
        (∀ i, a.n ≤ i → a'.mark i = false) → InvN j (r.setSess (qsid q) v) a' :=
      fun a' e1 e2 e3 e4 e5 =>
        h.frame (qsid q) (fun s hs => by
            change Function.update r.st.sess (qsid q) v s = _
            rw [Function.update_of_ne hs, hr.2.2.2.1])
          (fun hc => by
            change isCommitted (Function.update r.st.sess (qsid q) v (qsid q)) = true at hc
            rw [Function.update_self, hv] at hc
            cases hc) hr.2.2.1 hr.2.1 hr.1 hr.2.2.2.2.1 e1 e2 e3 e4 e5
          (fun hc => by rw [hncom] at hc; cases hc)
    cases q with
    | start sid msg ctx => cases hq
    | next sid => cases hq
    | round2 sid cmt => exact absurd rfl (hn2 sid cmt)
    | round3 sid w => exact hf _ rfl rfl rfl (le_refl _) (fun i hi => h.hit_mark _ _ i hi)
    | finish sid z => exact hf _ rfl rfl rfl (le_refl _) (fun i hi => h.hit_mark _ _ i hi)

variable (H)

/-! ## The handler of the second game -/

/-- A state with the answers kept and the flag of an earlier state put back. -/
def unKeep (s w : (SimTrack S × G2St H) × G2Aux H) : (SimTrack S × G2St H) × G2Aux H :=
  ((w.1.1, ({ w.1.2 with pend := s.1.2.pend, bad := s.1.2.bad } : G2St H)), w.2)

/-- **The handler of the game in which the attempt number `j` keeps no answer.** It is the
handler of G2b with its attempts counted; after the step that starts the attempt number `j`
the answers kept and the flag are put back as they were before the step. -/
def implN (j : ℕ) (p : S.Piece) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × G2St H) × G2Aux H) ProbComp) :=
  ⟨fun t s => (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
      if s.2.n = j ∧ w.2.2.n = j + 1 then (w.1, unKeep H s w.2) else w) <$>
    (implX H (fun _ => openCmt H false) p t).run s⟩

/-- A step of the second game, written out. -/
theorem implN_run (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) :
    (implN H j p t).run s =
      (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
        if s.2.n = j ∧ w.2.2.n = j + 1 then (w.1, unKeep H s w.2) else w) <$>
      (implX H (fun _ => openCmt H false) p t).run s := rfl

/-- **What a step of the second game gives**: what the step of G2b gives, or, when the step
starts the attempt number `j`, that with the answers kept and the flag put back. -/
theorem implN_mem (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) :
    ∃ w0 ∈ support ((implX H (fun _ => openCmt H false) p t).run s),
      (w = w0 ∧ ¬(s.2.n = j ∧ w0.2.2.n = j + 1)) ∨
        (s.2.n = j ∧ w0.2.2.n = j + 1 ∧ w = (w0.1, unKeep H s w0.2)) := by
  rw [implN_run, support_map] at hw
  obtain ⟨w0, hw0, rfl⟩ := hw
  refine ⟨w0, hw0, ?_⟩
  by_cases hc : s.2.n = j ∧ w0.2.2.n = j + 1
  · exact Or.inr ⟨hc.1, hc.2, ite_eq_left hc⟩
  · exact Or.inl ⟨ite_eq_right hc, hc⟩

/-- Away from the attempt number `j` a step of the second game is the step of G2b. -/
theorem implN_of_ne (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hn : ¬s.2.n = j) :
    (implN H j p t).run s = (implX H (fun _ => openCmt H false) p t).run s := by
  rw [implN_run]
  have e : (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
      if s.2.n = j ∧ w.2.2.n = j + 1 then (w.1, unKeep H s w.2) else w) = id := by
    funext w
    exact ite_eq_right fun h => hn h.1
  rw [e, id_map]

/-- What a step of the second game leaves of the step of G2b: the answer, the record, the
state of the simulator, what is kept of round 1 and what is beside the state. -/
theorem implN_shadow (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) :
    ∃ w0 ∈ support ((implX H (fun _ => openCmt H false) p t).run s),
      w.1 = w0.1 ∧ w.2.1.1 = w0.2.1.1 ∧ w.2.1.2.st = w0.2.1.2.st ∧
        w.2.1.2.kept = w0.2.1.2.kept ∧ w.2.2 = w0.2.2 := by
  obtain ⟨w0, hw0, ⟨rfl, -⟩ | ⟨-, -, rfl⟩⟩ := implN_mem H j p t s w hw
  · exact ⟨w, hw0, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨w0, hw0, rfl, rfl, rfl, rfl, rfl⟩

/-- **Every step of the second game keeps its invariant.** -/
theorem implN_inv (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : InvN j s.1.2 s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) : InvN j w.2.1.2 w.2.2 := by
  obtain ⟨w0, hw0, hcase⟩ := implN_mem H j p t s w hw
  obtain ⟨ha, hsh⟩ := implX_cases H _ (opSpec_openCmt H) p t s w0 hw0
  rcases t with t | q
  · have hn : w0.2.2.n = s.2.n := by rw [ha]; rfl
    rcases hcase with ⟨rfl, -⟩ | ⟨e1, e2, -⟩
    · rw [ha]
      exact hs.hit hsh _ _
    · rw [hn, e1] at e2
      exact absurd e2 (Nat.ne_of_lt (Nat.lt_succ_self j))
  · have hsh' : StepShape q s.1.2 (accepted q w0.1) w0.2.1.2 := hsh
    have ha' : w0.2.2 = auxSign q s.1.2 (accepted q w0.1) w0.2.1.2 s.2 := ha
    have hn : w0.2.2.n = s.2.n + (if (q.startsAttempt && accepted q w0.1) = true then 1 else 0) := by
      rw [ha']
      exact auxSign_n q _ _ _ _
    rcases hcase with ⟨rfl, hnot⟩ | ⟨e1, e2, rfl⟩
    · rw [ha']
      refine hs.sign hsh' fun hst hj => hnot ⟨hj, ?_⟩
      rw [hn, hst, hj]
      rfl
    · -- the step that starts the attempt number `j`
      have hst : (q.startsAttempt && accepted q w0.1) = true := by
        rcases hc : (q.startsAttempt && accepted q w0.1) with _ | _
        · rw [hc, e1] at hn
          rw [hn] at e2
          exact absurd e2 (by change ¬j + 0 = j + 1; omega)
        · rfl
      obtain ⟨hq, hacc⟩ := Bool.and_eq_true_iff.mp hst
      rcases hsh' with ⟨-, hans, -, -⟩ | ⟨k, r1, u, v, -, -, hk, hv, hstq, hy⟩ |
        ⟨sid, ss, k, -, hans, -, -, -⟩ | ⟨k, r1, v, ⟨sid, cmt, rfl⟩, -⟩ | ⟨r, v, hq', -⟩
      · rw [hans] at hacc
        cases hacc
      · change InvN j ({ w0.2.1.2 with pend := s.1.2.pend, bad := s.1.2.bad } : G2St H) w0.2.2
        rw [ha', hacc]
        have hkeep : ∀ a0 : G2Aux H, a0.n = s.2.n → a0.att = s.2.att → a0.inp = s.2.inp →
            a0.mark = s.2.mark → s.2.left ≤ a0.left →
            (isCommitted (s.1.2.st.sess (qsid q)) = true → s.2.left < a0.left) →
            InvN j ({ w0.2.1.2 with pend := s.1.2.pend, bad := s.1.2.bad } : G2St H)
              (a0.opened s.1.2 ({ w0.2.1.2 with pend := s.1.2.pend, bad := s.1.2.bad } : G2St H)
                (qsid q)) := fun a0 f1 f2 f3 f4 f5 f6 => by
          refine hs.opened k hk (qsid q) r1 v hv f1 f2 f3 f4 f5 f6 ?_ ?_ ?_ ?_ (fun _ ht => ht)
            (fun hne => absurd e1 hne) (fun _ ht => Or.inl ht)
          · rw [hy]
            rfl
          · rw [hy]
            rfl
          · rw [hy]
            rfl
          · rw [hy]
            rfl
        cases q with
        | start sid msg ctx =>
          exact hkeep s.2 rfl rfl rfl rfl (le_refl _)
            (fun hc => by
              have hno : s.1.2.st.sess sid = none := hstq rfl
              change isCommitted (s.1.2.st.sess sid) = true at hc
              rw [hno] at hc
              cases hc)
        | next sid =>
          exact hkeep _ (leave_frame s.2 s.1.2 sid).1 (leave_frame s.2 s.1.2 sid).2.2.2
            (leave_frame s.2 s.1.2 sid).2.1 (leave_frame s.2 s.1.2 sid).2.2.1
            (leave_left s.2 s.1.2 sid).1
            (fun hc => (leave_left s.2 s.1.2 sid).2 (by rw [hk]; rfl) hc)
        | round2 sid cmt => cases hq
        | round3 sid w' => cases hq
        | finish sid z => cases hq
      · rw [hans] at hacc
        cases hacc
      · cases hq
      · rw [hq'] at hq
        cases hq

/-! ## The list, the table and the count along the second game -/

/-- A hash query of either game keeps every input of the table on the list. -/
theorem hash2_listed (lz : Bool) (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H lz t).run x)) (hx : Listed H x.st) : Listed H z.2.st := by
  rcases hash2_st H lz t x z hz with h | ⟨a, ha, h⟩
  · rw [h]
    exact hx
  · rw [h]
    exact (simHash_listed H t x.st a ha hx).1

/-- A public operation of the scheme on the oracles of either game keeps every input of the
table on the list. -/
theorem base2_run_listed (lz : Bool) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (x : G2St H) (hx : Listed H x.st) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H (hash2 H lz)) oa).run x)) : Listed H z.2.st :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H (hash2 H lz)) (fun y => Listed H y.st)
    (fun t s hs w hw => by
      rcases t with n | t
      · change w ∈ support ((fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
        rw [support_map] at hw
        obtain ⟨a, -, rfl⟩ := hw
        exact hs
      · exact hash2_listed H lz t s w hw hs) oa hx z hz

/-- The write of the answer kept keeps every input of the table on the list. -/
theorem writeKept_listed (t : S.ιRO) (x : G2St H) (hx : Listed H x.st) :
    Listed H (writeKept H t x).st := by
  rcases writeKept_cases H t x with e | ⟨-, u, -, e⟩
  · rw [e]
    exact hx
  · rw [e]
    exact (writeAt_listed H t u x.st hx).1

/-- **A signing query of G2b keeps every input of the table on the list.** -/
theorem signB_listed (p : S.Piece) (q : SignQuery S) (x : G2St H) (hx : Listed H x.st)
    (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H)
      p q x)) : Listed H a.2.st := by
  have hsh := signW_cases H (openCmt H false) (opSpec_openCmt H (G2Aux.init H)) p q x a ha
  cases q with
  | start sid msg ctx =>
    rcases hsh with ⟨e, -⟩ | ⟨k, r1, u, v, -, -, -, -, -, e⟩ | ⟨sid', ss, k, hq, -⟩ |
      ⟨k, r1, v, ⟨sid', cmt, hq⟩, -⟩ | ⟨r, v, hq, -⟩
    · rw [e]
      exact hx
    · rw [e]
      exact hx
    · cases hq
    · cases hq
    · cases hq
  | next sid =>
    rcases hsh with ⟨e, -⟩ | ⟨k, r1, u, v, -, -, -, -, -, e⟩ | ⟨sid', ss, k, -, -, -, -, e⟩ |
      ⟨k, r1, v, ⟨sid', cmt, hq⟩, -⟩ | ⟨r, v, hq, -⟩
    · rw [e]
      exact hx
    · rw [e]
      exact hx
    · rw [e]
      exact hx
    · cases hq
    · cases hq
  | round2 sid cmt =>
    rcases hsh with ⟨e, -⟩ | ⟨k, r1, u, v, hq, -⟩ | ⟨sid', ss, k, hq, -⟩ |
      ⟨k, r1, v, -, -, -, -, -, e⟩ | ⟨r, v, -, hn2, -⟩
    · rw [e]
      exact hx
    · cases hq
    · cases hq
    · rw [e]
      exact writeKept_listed H _ x hx
    · exact absurd rfl (hn2 sid cmt)
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
      rw [signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 hk hs hkp] at ha
      obtain ⟨r0, hr0, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      have ha := mem_pure_eq ha
      rw [ha]
      exact base2_run_listed H false _ x hx r0 hr0
    · rw [signWith_round3_none _ _ _ p sid w x hc] at ha
      have ha := mem_pure_eq ha
      rw [ha]
      exact hx
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn hk hs] at ha
      obtain ⟨r0, hr0, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      have ha := mem_pure_eq ha
      rw [ha]
      exact base2_run_listed H false _ x hx r0 hr0
    · rw [signWith_finish_none _ _ _ p sid zz x hc] at ha
      have ha := mem_pure_eq ha
      rw [ha]
      exact hx

/-- What a step of G2b with its attempts counted is on the state without what is beside it. -/
theorem implX_proj_mem (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) :
    (w.1, w.2.1) ∈
      support ((simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1) := by
  rw [implX_run, support_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact hb

/-- **Every step of the second game keeps every input of the table on the list.** -/
theorem implN_listed (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : Listed H s.1.2.st)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) : Listed H w.2.1.2.st := by
  obtain ⟨w0, hw0, -, -, e, -, -⟩ := implN_shadow H j p t s w hw
  rw [e]
  have hb := implX_proj_mem H _ p t s w0 hw0
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hb
    obtain ⟨c, hc, e'⟩ := hb
    have e2 : w0.2.1.2 = c.2 := (congrArg (fun z : _ × (SimTrack S × G2St H) => z.2.2) e').symm
    rw [e2]
    rcases t with n | t
    · change c ∈ support ((fun a => (a, s.1.2)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hc
      rw [support_map] at hc
      obtain ⟨a, -, rfl⟩ := hc
      exact hs
    · exact hash2_listed H false t s.1.2 c hc hs
  · rw [sim2_run_inr, support_map] at hb
    obtain ⟨c, hc, e'⟩ := hb
    have e2 : w0.2.1.2 = c.2 := (congrArg (fun z : _ × (SimTrack S × G2St H) => z.2.2) e').symm
    rw [e2]
    obtain ⟨r, hr, -, hst, -, -⟩ := keepBad_support _ s.1.2 c hc
    rw [hst]
    exact signB_listed H p q s.1.2 hs r hr

/-- **A step of the second game never shortens the list.** -/
theorem implN_suffix (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) : s.1.2.st.asked <:+ w.2.1.2.st.asked := by
  obtain ⟨w0, hw0, -, -, e, -, -⟩ := implN_shadow H j p t s w hw
  rw [e]
  exact sim2_suffix H _ _ _ (fun t x z hz => hash2_suffix H false t x z hz)
    (fun k sid x z hz => by rw [openCmt_st H false k sid x z hz])
    (fun k sid c x z hz => revealKept_suffix H k sid c x z hz) p t s.1 (w0.1, w0.2.1)
    (implX_proj_mem H _ p t s w0 hw0)

/-- **A step of the second game leaves the table with every input it held.** -/
theorem implN_tab_mono (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) (t' : S.ιRO)
    (ht : (s.1.2.st.tab t').isSome = true) : (w.2.1.2.st.tab t').isSome = true := by
  obtain ⟨w0, hw0, -, -, e, -, -⟩ := implN_shadow H j p t s w hw
  rw [e]
  obtain ⟨-, hsh⟩ := implX_cases H _ (opSpec_openCmt H) p t s w0 hw0
  rcases t with t | q
  · have hsh' : BaseRel s.1.2 w0.2.1.2 := hsh
    exact hsh'.2.2.2.2.1 t' ht
  · have hsh' : StepShape q s.1.2 (accepted q w0.1) w0.2.1.2 := hsh
    exact hsh'.tab_mono t' ht

/-- **A step of the second game and what is beside the state**: the number of attempts does
not fall, and the input recorded for an attempt that was started stays. -/
theorem implN_aux (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) :
    s.2.n ≤ w.2.2.n ∧ ∀ i, i < s.2.n → w.2.2.inp i = s.2.inp i := by
  obtain ⟨w0, hw0, -, -, -, -, e⟩ := implN_shadow H j p t s w hw
  rw [e]
  refine ⟨implX_n_ge H _ p t s w0 hw0, fun i hi => ?_⟩
  rw [(implX_cases H _ (opSpec_openCmt H) p t s w0 hw0).1]
  exact auxUpd_inp_of_lt t _ _ _ _ i hi

/-- **The count of a step of the second game**: what a query adds to the list, the sum over
the sessions and the attempts left together is what a query of G2b adds. -/
theorem implN_left_count (j : ℕ) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) :
    w.2.1.2.st.asked.length + pot S c w.2.1.2.st.sess + w.2.2.left ≤
      s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left +
        (if isIdealSchemeHash S t = true then 1 else 0) +
        (if isIdealAttemptStart S t = true then attCost S c else 0) := by
  obtain ⟨w0, hw0, -, -, e1, -, e2⟩ := implN_shadow H j p t s w hw
  rw [e1, e2]
  exact implX_left_count H _ (opSpec_openCmt H) hc p t s w0 hw0

/-! ## The second game stopped -/

/-- **What the second game gives where its run stopped**: the last state and what is beside
it; where the run ended, after the verification. -/
def endN (pk : S.PK)
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H)) :
    ProbComp (G2St H × G2Aux H) :=
  match y.1 with
  | Sum.inl out =>
    (simulateQ (baseOf H (hash2 H false)) (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run
        y.2.1.2 >>= fun v => pure (v.2, y.2.2.hit y.2.1.2 v.2)
  | Sum.inr _ => pure (y.2.1.2, y.2.2)

/-- **The game in which the attempt number `j` keeps no answer, stopped at the `round2` of
that attempt, from a given matrix seed** (`Sim/Plan.md`, G2, (d4), (i)). It gives its last
state and what is beside it. No vector is handed to it. -/
def stopN (j : ℕ) (A : IdealAdversary S) (rho : B32) : ProbComp (G2St H × G2Aux H) :=
  (simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H) >>= fun z =>
    S.dealerPiece >>= fun piece =>
      runUntil (implN H j piece) (stopAt j)
          (A.main z.1.2 (S.partialKey rho piece)
            (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
      endN H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) y

end Group101Proof
