import Group101Proof.Sim.G4Relate
import Group101Proof.Sim.G4CountRun

/-!
# The joint count along the game G4a: the values seen and the answers kept together

`Sim/Plan.md`, section 5, game G4, the third event of `g3_le_g4_add_events`. The bound of the
event `ValClash` charges every answer kept that carries a 32-byte value against the list
`seen` and against the other answers kept. The count of the list (`g4a_count`) and the count
of the answers kept (`g4a_kept_count`) are two counts. This file proves them as one: at the
end of the game G4a, the list `seen` and the answers kept that can carry a 32-byte value and
that the table does not hold are together at most `qROs + 2 * qS`.

Which answers are counted. An answer carries a 32-byte value only at an input of the
commitment hash (`cmtVal_isSome`), so only the answers kept at such inputs are counted; a
seed kept at an input of the challenge hash is not (`cmtOf_chalIn`). And only the answers
kept at inputs that the table does not hold are counted: the others are never read.

How it is counted. The budget counts for every attempt, beside the four commitment hashes,
one challenge for every slot. An answer kept at the input of the message hash of a session
is paid by what the budget still holds for that session while the session has revealed
(`RevAt`): the challenges of its `round3` are not asked yet. When the session leaves that
phase, the answer is paid then: a `next` and a `round3` that refuses free what the budget
held for the challenges, and a `round3` that answers has asked the message hash, so the
table holds the input (`signSlots_run_tab`), which needs a slot.

* `RevAt`, `Loose`, `AK`: the answers counted on a list, and the count with a number;
* `Calm`, `hash4a_calm`, `base4a_run_calm`: a hash query and a public operation of the
  scheme on the oracles of G4a;
* `loose_update`, `AK.update`, `AK.update_held`: one session set;
* `sign3_open_ak`, `round2A_ak`, `round3B_ak`, `finishB_ak`, `sim4a_ak`: the queries;
* `run_family2`: a property with a number that two kinds of counted queries raise, over a
  run;
* `g4a_asked_kept`: at the end of G4a the list of the inputs asked and the answers counted
  are together at most `qROs`;
* `game3_seen_le_asked`, `g4a_seen_le_asked`: the list `seen` holds at most `2 * qS` values
  more than the list of the inputs asked;
* `JointLe`, `g4a_joint_count`, `g4m_joint_count`: the joint count, for the game G4a and
  for the game G4a with marks.

The hypotheses are `HashCostBound`, `SimBudget`, a slot, and an adversary bounded as the
lemma asks. The count bounds lists. It bounds no probability.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The answers counted -/

/-- An input of the challenge hash is no input of the commitment hash. -/
theorem cmtOf_chalIn (mu : H.Mu) (hi : H.High) : H.cmtOf (H.chalIn mu hi) = none := by
  rcases hx : H.cmtOf (H.chalIn mu hi) with _ | x
  · rfl
  · exact absurd (H.cmtIn_of_cmtOf _ x hx) (H.cmt_ne_chal _ _ _ mu hi)

/-- **A session that has revealed has its message hash at the input `t`.** -/
def RevAt (y : G3St H) (t : S.ιRO) : Prop :=
  ∃ sid k msg ctx n cmts fd own z, y.g.st.key = some k ∧
    y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ t = H.muIn k.tr msg ctx

/-- The session `sid` has revealed and has its message hash at the input `t`. -/
def RevS (y : G3St H) (sid : B32) (t : S.ιRO) : Prop :=
  ∃ k msg ctx n cmts fd own z, y.g.st.key = some k ∧
    y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ t = H.muIn k.tr msg ctx

/-- **An answer that is counted on the list**: it is kept at an input of the commitment hash
that the table does not hold, and no session that has revealed has its message hash there. -/
def Loose (y : G3St H) (t : S.ιRO) : Prop :=
  (y.g.pend t).isSome = true ∧ y.g.st.tab t = none ∧ (H.cmtOf t).isSome = true ∧ ¬RevAt H y t

/-- **The count with a number**: a list holds the answers counted, and the list of the inputs
asked, that list and what the signer may still add for the sessions are together at most
`n`. -/
def AK (c : HashCost) (n : ℕ) (y : G3St H) : Prop :=
  ∃ l : List S.ιRO, (∀ t, Loose H y t → t ∈ l) ∧
    y.g.st.asked.length + l.length + pot S c y.g.st.sess ≤ n

variable {H}

theorem AK.mono {c : HashCost} {n n' : ℕ} {y : G3St H} (h : AK H c n y) (hn : n ≤ n') :
    AK H c n' y := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, h1, le_trans h2 hn⟩

/-- The count passes to a state whose answers counted are those of the first and those of a
list, when the numbers allow it. -/
theorem AK.of_loose {c : HashCost} {n κ : ℕ} {y z : G3St H} (h : AK H c n y)
    (extra : List S.ιRO) (hl : ∀ t, Loose H z t → Loose H y t ∨ t ∈ extra)
    (hn : z.g.st.asked.length + extra.length + pot S c z.g.st.sess ≤
      y.g.st.asked.length + pot S c y.g.st.sess + κ) : AK H c (n + κ) z := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨extra ++ l, fun t ht => ?_, ?_⟩
  · rcases hl t ht with h' | h'
    · exact List.mem_append_right _ (h1 t h')
    · exact List.mem_append_left _ h'
  · rw [List.length_append]
    omega

/-! ## A hash query and a public operation of the scheme -/

/-- **What a hash query and a public operation leave**: no new answer is kept, the table
loses no input, the key and the sessions stay, and the list of the inputs asked has at most
`q` inputs more. -/
structure Calm (q : ℕ) (y z : G3St H) : Prop where
  pend : ∀ t, (z.g.pend t).isSome = true → (y.g.pend t).isSome = true
  tab : ∀ t, z.g.st.tab t = none → y.g.st.tab t = none
  key : z.g.st.key = y.g.st.key
  sess : z.g.st.sess = y.g.st.sess
  asked : z.g.st.asked.length ≤ y.g.st.asked.length + q

theorem Calm.refl (y : G3St H) : Calm 0 y y :=
  ⟨fun _ h => h, fun _ h => h, rfl, rfl, le_refl _⟩

theorem Calm.trans {q q' : ℕ} {x y z : G3St H} (h1 : Calm q x y) (h2 : Calm q' y z) :
    Calm (q + q') x z :=
  ⟨fun t h => h1.pend t (h2.pend t h), fun t h => h1.tab t (h2.tab t h), h2.key.trans h1.key,
    h2.sess.trans h1.sess, by have a := h1.asked; have b := h2.asked; omega⟩

theorem Calm.mono {q q' : ℕ} {y z : G3St H} (h : Calm q y z) (hq : q ≤ q') : Calm q' y z :=
  ⟨h.pend, h.tab, h.key, h.sess, le_trans h.asked (Nat.add_le_add_left hq _)⟩

/-- An input of the table stays in the table. -/
theorem Calm.tab_some {q : ℕ} {y z : G3St H} (h : Calm q y z) (t : S.ιRO)
    (ht : (y.g.st.tab t).isSome = true) : (z.g.st.tab t).isSome = true := by
  rcases hz : z.g.st.tab t with _ | u
  · rw [h.tab t hz] at ht
    cases ht
  · rfl

theorem revAt_congr {y z : G3St H} (hk : z.g.st.key = y.g.st.key)
    (hs : z.g.st.sess = y.g.st.sess) (t : S.ιRO) : RevAt H z t ↔ RevAt H y t := by
  unfold RevAt
  rw [hk, hs]

theorem Calm.loose {q : ℕ} {y z : G3St H} (h : Calm q y z) (t : S.ιRO) (ht : Loose H z t) :
    Loose H y t :=
  ⟨h.pend t ht.1, h.tab t ht.2.1, ht.2.2.1, fun hr => ht.2.2.2 ((revAt_congr h.key h.sess t).mpr hr)⟩

/-- The count after a hash query or a public operation. -/
theorem AK.calm {c : HashCost} {n q : ℕ} {y z : G3St H} (h : AK H c n y) (hc : Calm q y z) :
    AK H c (n + q) z := by
  refine h.of_loose [] (fun t ht => Or.inl (hc.loose t ht)) ?_
  rw [hc.sess]
  have a := hc.asked
  change z.g.st.asked.length + 0 + _ ≤ _
  omega

variable (H)

/-- **A hash query of G4a.** -/
theorem hash4a_calm (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : Calm 1 y z.2 := by
  have hs := hash4a_shrink H t y z hz
  rcases hash4a_cases H t y z hz with h | ⟨-, -, e⟩
  · have b := hash3_base3 H t y z h
    refine ⟨hs.1, fun t' ht' => ?_, b.key, b.sess, hash3_asked_le H t y z h⟩
    rcases hy : y.g.st.tab t' with _ | u
    · rfl
    · rw [b.tab t' u hy] at ht'
      cases ht'
  · refine ⟨hs.1, fun t' ht' => ?_, ?_, hs.2, ?_⟩
    · rw [e] at ht'
      rcases eq_or_ne t' t with rfl | hne
      · rw [fresh3_tab_self] at ht'
        cases ht'
      · rw [fresh3_tab_ne H _ hne] at ht'
        exact ht'
    · rw [e]
      exact (fresh3_frame H (y.dropP t) t z.1).1
    · rw [e, (fresh3_frame H (y.dropP t) t z.1).2.2.2.2.2.2.2]
      exact le_of_eq rfl

/-- One query on the oracles of G4a. -/
theorem base4a_calm (t : (unifSpec + S.roSpec).Domain) (y : G3St H)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base4a H t).run y)) :
    Calm (if isChooseSchemeHash S t = true then 1 else 0) y z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Calm.refl y
  · exact hash4a_calm H t y z hz

/-- **A public operation of the scheme that asks the hash functions at most `q` times, on the
oracles of G4a.** -/
theorem base4a_run_calm {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isChooseSchemeHash S t = true) q) (y : G3St H)
    (z : α × G3St H) (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) : Calm q y z.2 := by
  induction oa using OracleComp.inductionOn generalizing q y with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, y) : ProbComp _) at hz
    rw [mem_pure_eq hz]
    exact (Calm.refl y).mono (Nat.zero_le _)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hcan, hcont⟩ := hq
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hk := ih w.1 (hcont w.1) w.2 hz
    have hw' := base4a_calm H t y w hw
    rcases t with n | t
    · have hC : isChooseSchemeHash S (Sum.inl n) = false := rfl
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hk hw'
      exact (hw'.trans hk).mono (by omega)
    · have hpos : 0 < q := hcan.resolve_left (fun hn => hn rfl)
      have hC : isChooseSchemeHash S (Sum.inr t) = true := rfl
      simp only [hC, ↓reduceIte] at hk hw'
      exact (hw'.trans hk).mono (by omega)

/-- A public operation on the oracles of G4a keeps an input of the table in the table. -/
theorem base4a_run_tab {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (t0 : S.ιRO) (h0 : (y.g.st.tab t0).isSome = true) (z : α × G3St H)
    (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) : (z.2.g.st.tab t0).isSome = true :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base4a H) (fun y' => (y'.g.st.tab t0).isSome = true)
    (fun t s hs w hw => (base4a_calm H t s w hw).tab_some t0 hs) oa h0 z hz

/-- A query to a hash function of the scheme, run on the oracles of G4a, is `hash4a`. -/
theorem base4a_roQuery (t : S.ιRO) (y : G3St H) :
    (simulateQ (base4a H) (liftM (S.roSpec.query t) : SchemeComp S _)).run y =
      (hash4a H t).run y := by
  have e : (liftM (S.roSpec.query t) : SchemeComp S _) =
      (liftM ((unifSpec + S.roSpec).query (Sum.inr t)) : SchemeComp S _) := rfl
  rw [e]
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rfl

/-- After a hash query of G4a the table holds the input. -/
theorem hash4a_tab_some (t : S.ιRO) (y : G3St H) (z : S.roSpec.Range t × G3St H)
    (hz : z ∈ support ((hash4a H t).run y)) : (z.2.g.st.tab t).isSome = true := by
  rcases hash4a_cases H t y z hz with h | ⟨-, -, e⟩
  · rw [hash3_ans H t y z h]
    rfl
  · rw [e, fresh3_tab_self]
    rfl

/-- An operation run for every index below a number that is not zero, each run of which
leaves an input in the table, leaves it in the table. -/
theorem finMapM_run_tab {α : Type} (t0 : S.ιRO) :
    ∀ (n : ℕ) (f : Fin n → SchemeComp S α), 0 < n →
      (∀ i y z, z ∈ support ((simulateQ (base4a H) (f i)).run y) →
        (z.2.g.st.tab t0).isSome = true) →
      ∀ (y : G3St H) (z : (Fin n → α) × G3St H),
        z ∈ support ((simulateQ (base4a H) (finMapM n f)).run y) →
        (z.2.g.st.tab t0).isSome = true
  | 0, _, h, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, f, _, hf, y, z, hz => by
    change z ∈ support ((simulateQ (base4a H) (f 0 >>= fun a =>
      finMapM n (fun i => f i.succ) >>= fun rest =>
        pure (Fin.cons (α := fun _ => α) a rest))).run y) at hz
    rw [simulateQ_bind, StateT.run_bind] at hz
    obtain ⟨r1, hr1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact base4a_run_tab H _ r1.2 t0 (hf 0 y r1 hr1) z hz

/-- **After the slots of `round3`, in a scheme with a slot, the table holds the input of the
message hash.** -/
theorem signSlots_run_tab (hK : 0 < S.slots) (key : SigningKey S) (msg : S.Msg) (ctx : S.Ctx)
    (mask : Slot S → S.Mask) (w : Party → Slot S → S.Rk) (y : G3St H)
    (z : (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support ((simulateQ (base4a H) (signSlots S key msg ctx mask w)).run y)) :
    (z.2.g.st.tab (H.muIn key.tr msg ctx)).isSome = true := by
  unfold signSlots at hz
  refine finMapM_run_tab H _ S.slots _ hK (fun s y' z' hz' => ?_) y z hz
  rw [H.challenge_eq, bind_assoc, simulateQ_bind, StateT.run_bind] at hz'
  obtain ⟨r1, hr1, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  rw [base4a_roQuery] at hr1
  exact base4a_run_tab H _ r1.2 _ (hash4a_tab_some H _ y' r1 hr1) z' hz'

/-! ## One session set -/

/-- The input of the message hash of the session `sid`, where it has revealed. -/
def revIn (y : G3St H) (sid : B32) : List S.ιRO :=
  match y.g.st.key, y.g.st.sess sid with
  | some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩ => [H.muIn k.tr msg ctx]
  | _, _ => []

variable {H}

theorem revS_mem {y : G3St H} {sid : B32} {t : S.ιRO} (h : RevS H y sid t) :
    t ∈ revIn H y sid := by
  obtain ⟨k, msg, ctx, n, cmts, fd, own, z, e1, e2, e3⟩ := h
  unfold revIn
  rw [e1, e2, e3]
  exact List.mem_singleton_self _

theorem revIn_length_le (y : G3St H) (sid : B32) : (revIn H y sid).length ≤ 1 := by
  unfold revIn
  split
  · exact le_refl _
  · exact Nat.zero_le _

/-- Where the session has not revealed there is no such input. -/
theorem revIn_nil (y : G3St H) (sid : B32) (h : isRevealed (y.g.st.sess sid) = false) :
    revIn H y sid = [] := by
  unfold revIn
  split
  · rename_i hk hs
    rw [hs] at h
    cases h
  · rfl

/-- The input of the message hash of a session that has revealed is paid by what the signer
may still add for it. -/
theorem revIn_le_rem {c : HashCost} (hpos : 0 < c.hashCommit) (y : G3St H) (sid : B32) :
    (revIn H y sid).length ≤ remCost S c (y.g.st.sess sid) := by
  unfold revIn
  split
  · rename_i hk hs
    rw [hs]
    change 1 ≤ 3 * c.hashCommit + S.slots * c.challenge + finCost S c
    omega
  · exact Nat.zero_le _

/-- **The answers counted after one session is set**: those of before, and the answer at the
input of the message hash of that session, where it had revealed. -/
theorem loose_update {y z : G3St H} (sid : B32) (v : Option (SimSess S))
    (hp : ∀ t, (z.g.pend t).isSome = true → (y.g.pend t).isSome = true)
    (ht : ∀ t, z.g.st.tab t = none → y.g.st.tab t = none)
    (hk : z.g.st.key = y.g.st.key) (hs : z.g.st.sess = Function.update y.g.st.sess sid v)
    (t : S.ιRO) (h : Loose H z t) : Loose H y t ∨ RevS H y sid t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hr : RevAt H y t
  · obtain ⟨sid', k, msg, ctx, n, cmts, fd, own, z0, e1, e2, e3⟩ := hr
    rcases eq_or_ne sid' sid with rfl | hne
    · exact Or.inr ⟨k, msg, ctx, n, cmts, fd, own, z0, e1, e2, e3⟩
    · refine absurd ⟨sid', k, msg, ctx, n, cmts, fd, own, z0, hk.trans e1, ?_, e3⟩ h4
      rw [hs, Function.update_of_ne hne]
      exact e2
  · exact Or.inl ⟨hp t h1, ht t h2, h3, hr⟩

/-- **The count after one session is set.** -/
theorem AK.update {c : HashCost} {n : ℕ} {y z : G3St H} (h : AK H c n y) (sid : B32)
    (v : Option (SimSess S)) (δ κ : ℕ)
    (hp : ∀ t, (z.g.pend t).isSome = true → (y.g.pend t).isSome = true)
    (ht : ∀ t, z.g.st.tab t = none → y.g.st.tab t = none)
    (hk : z.g.st.key = y.g.st.key) (hs : z.g.st.sess = Function.update y.g.st.sess sid v)
    (ha : z.g.st.asked.length ≤ y.g.st.asked.length + δ)
    (hr : remCost S c v + δ + (revIn H y sid).length ≤ remCost S c (y.g.st.sess sid) + κ) :
    AK H c (n + κ) z := by
  refine h.of_loose (revIn H y sid) (fun t hl => ?_) ?_
  · rcases loose_update sid v hp ht hk hs t hl with h' | h'
    · exact Or.inl h'
    · exact Or.inr (revS_mem h')
  · rw [hs]
    have hpu := pot_update c y.g.st.sess sid v
    omega

/-- **The count after one session is set, where the table then holds the input of its
message hash.** -/
theorem AK.update_held {c : HashCost} {n : ℕ} {y z : G3St H} (h : AK H c n y) (sid : B32)
    (v : Option (SimSess S)) (δ κ : ℕ)
    (hp : ∀ t, (z.g.pend t).isSome = true → (y.g.pend t).isSome = true)
    (ht : ∀ t, z.g.st.tab t = none → y.g.st.tab t = none)
    (hk : z.g.st.key = y.g.st.key) (hs : z.g.st.sess = Function.update y.g.st.sess sid v)
    (ha : z.g.st.asked.length ≤ y.g.st.asked.length + δ)
    (hx : ∀ t, RevS H y sid t → (z.g.st.tab t).isSome = true)
    (hr : remCost S c v + δ ≤ remCost S c (y.g.st.sess sid) + κ) : AK H c (n + κ) z := by
  refine h.of_loose [] (fun t hl => ?_) ?_
  · rcases loose_update sid v hp ht hk hs t hl with h' | h'
    · exact Or.inl h'
    · have h1 := hx t h'
      rw [hl.2.1] at h1
      cases h1
  · rw [hs]
    have hpu := pot_update c y.g.st.sess sid v
    change z.g.st.asked.length + 0 + _ ≤ _
    omega

/-- The count after one session is set in a later state, with the flag of G2 of another
state kept. -/
theorem AK.keep_setSess {c : HashCost} {n : ℕ} {y X : G3St H} (h : AK H c n y) (y0 : G3St H)
    (sid : B32) (v : Option (SimSess S)) (δ κ : ℕ) (hX : Calm δ y X)
    (hr : remCost S c v + δ + (revIn H y sid).length ≤ remCost S c (y.g.st.sess sid) + κ) :
    AK H c (n + κ) (y0.keep (X.setSess sid v)) := by
  refine h.update sid v δ κ hX.pend hX.tab hX.key ?_ hX.asked hr
  change Function.update X.g.st.sess sid v = _
  rw [hX.sess]

variable (H)

/-! ## The signing queries -/

/-- **A `start` or a `next` raises the count by at most the cost of an attempt.** -/
theorem sign3_open_ak {c : HashCost} (hc : HashCostBound S c) (p : S.Piece) (q : SignQuery S)
    (hq : q.startsAttempt = true) {n : ℕ} (y : G3St H) (h : AK H c n y)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H true p q y)) :
    AK H c (n + attCost S c) z.2 := by
  have hpos := hashCommit_pos H hc
  have hrev := revIn_le_rem (c := c) hpos y
  cases q with
  | start sid msg ctx =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.start sid msg ctx) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hcs : ∃ k, y.g.st.key = some k ∧ y.g.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hcs
      rw [signG_start_some H p sid msg ctx y.g k hk hs] at hr
      obtain ⟨c0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      rw [mem_pure_eq hr]
      refine h.update sid (some ⟨msg, ctx, 1, .committed c0⟩) 0 (attCost S c) (fun _ h' => h')
        (fun _ h' => h') rfl rfl (le_refl _) ?_
      have e1 : remCost S c (some ⟨msg, ctx, 1, .committed c0⟩) = attCost S c := rfl
      have e2 := hrev sid
      omega
    · rw [signG_start_none H p sid msg ctx y.g hcs] at hr
      rw [mem_pure_eq hr]
      exact (h.calm (q := 0) ⟨fun _ h' => h', fun _ h' => h', rfl, rfl, le_refl _⟩).mono
        (Nat.le_add_right _ _)
  | next sid =>
    obtain ⟨r, hr, rfl⟩ := mem_map_note (signG H p (.next sid) y.g)
      (fun r => y.see r.1 r.2) z hz
    by_cases hcs : ∃ k ss, y.g.st.key = some k ∧ y.g.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hcs
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signG_next_some H p sid y.g k ss hk hs hlt] at hr
        obtain ⟨c0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        rw [mem_pure_eq hr]
        refine h.update sid (some { ss with attempt := ss.attempt + 1, phase := .committed c0 })
          0 (attCost S c) (fun _ h' => h') (fun _ h' => h') rfl rfl (le_refl _) ?_
        have e1 : remCost S c
            (some { ss with attempt := ss.attempt + 1, phase := .committed c0 }) =
            attCost S c := rfl
        have e2 := hrev sid
        omega
      · rw [signG_next_last H p sid y.g k ss hk hs hlt] at hr
        rw [mem_pure_eq hr]
        refine h.update sid (some { ss with phase := .closed }) 0 (attCost S c)
          (fun _ h' => h') (fun _ h' => h') rfl rfl (le_refl _) ?_
        have e1 : remCost S c (some { ss with phase := .closed }) = 0 := rfl
        have e2 := hrev sid
        omega
    · rw [signG_next_none H p sid y.g hcs] at hr
      rw [mem_pure_eq hr]
      exact (h.calm (q := 0) ⟨fun _ h' => h', fun _ h' => h', rfl, rfl, le_refl _⟩).mono
        (Nat.le_add_right _ _)
  | round2 sid cmt => cases hq
  | round3 sid w => cases hq
  | finish sid zz => cases hq

/-- The answer kept at the input written taken out leaves the state of the simulator. -/
theorem dropWritten_st (o : Option (Slot S → S.Rk)) (y : G3St H) :
    (dropWritten H o y).g.st = y.g.st := by
  unfold dropWritten
  split <;> rfl

theorem keepAt_st (y : G3St H) (t : S.ιRO) (u : S.roSpec.Range t) :
    (y.keepAt t u).g.st = y.g.st := by
  unfold G3St.keepAt
  split <;> rfl

/-- The seeds kept leave the state of the simulator. -/
theorem keepSeedsV_st (mu : H.Mu) (ws : Party → Slot S → S.Rk) (seed : Slot S → H.Seed)
    (y : G3St H) : (keepSeedsV H mu ws seed y).g.st = y.g.st := by
  unfold keepSeedsV
  generalize List.finRange S.slots = l
  induction l generalizing y with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (keepAt_st H y _ _)

/-- **What G4a adds at a `round2` adds no answer to the count**: the answer of the message
hash is kept for the session of the query, which has revealed, and a seed is kept at an input
of the challenge hash. -/
theorem sideStepV_loose (seed : Slot S → H.Seed) (sid : B32) (o : Option (Slot S → S.Rk))
    (y : G3St H) (r : Unit × G3St H) (hr : r ∈ support (sideStepV H seed sid o y)) :
    r.2.g.st = y.g.st ∧ ∀ t, Loose H r.2 t → Loose H y t := by
  by_cases hcs : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hcs
    rw [sideStepV_found H seed sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf] at hr
    obtain ⟨a, ha, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [mem_pure_eq hr]
    have hst : a.2.g.st = y.g.st := by
      rcases sideAsk_mem H _ y a ha with e | ⟨-, e⟩
      · rw [e]
      · rw [e]
        rfl
    have hst2 : (keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2).g.st = y.g.st :=
      (keepSeedsV_st H _ ws seed a.2).trans hst
    refine ⟨hst2, fun t ht => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have hrev : ∀ t', RevAt H (keepSeedsV H (H.muRead k.tr msg ctx a.1) ws seed a.2) t' ↔
        RevAt H y t' := fun t' => revAt_congr (by rw [hst2]) (by rw [hst2]) t'
    refine ⟨?_, by rw [← hst2]; exact h2, h3, fun hr' => h4 ((hrev t).mpr hr')⟩
    rcases (keepSeedsV_kept H (H.muRead k.tr msg ctx a.1) ws seed a.2).2 t h1 with h' | h'
    · rcases sideAsk_mem H _ y a ha with e | ⟨-, e⟩
      · rw [e] at h'
        exact h'
      · rcases eq_or_ne t (H.muIn k.tr msg ctx) with rfl | hne
        · exact absurd ((hrev _).mpr ⟨sid, k, msg, ctx, n, cmts, fd, own, z0, hk, hs, rfl⟩) h4
        · rw [e] at h'
          change ((y.g.pend.cacheQuery _ a.1) t).isSome = true at h'
          rw [QueryCache.cacheQuery_of_ne _ _ hne] at h'
          exact h'
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h'
      rw [cmtOf_chalIn] at h3
      cases h3
  · rw [sideStepV_else H seed sid o y hcs] at hr
    rw [mem_pure_eq hr]
    exact ⟨rfl, fun t ht => ht⟩

/-- **A `round2` of G4a keeps the count.** -/
theorem round2A_ak {c : HashCost} (hc : HashCostBound S c) (p : S.Piece) (sid : B32)
    (cmt : Party → B32) {n : ℕ} (y : G3St H) (h : AK H c n y)
    (z : Option (Slot S → S.Rk) × G3St H) (hz : z ∈ support (round2A H true p sid cmt y)) :
    AK H c n z.2 := by
  have hpos := hashCommit_pos H hc
  change z ∈ support (finMapM S.slots (fun _ => ($ᵗ H.Seed : ProbComp H.Seed)) >>=
    fun seed => core2 H p sid cmt y >>= fun w =>
      sideStepV H seed sid w.1 w.2 >>= fun r => pure (w.1, r.2)) at hz
  obtain ⟨seed, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  unfold core2 at hw
  obtain ⟨r0, hr0, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [mem_pure_eq hw] at hr
  -- the step of G3
  have hA : AK H c n r0.2 := by
    by_cases hcs : ∃ k msg ctx n0 c0, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n0, .committed c0⟩
    · obtain ⟨k, msg, ctx, n0, c0, hk, hs⟩ := hcs
      rw [sign3_r2_some H p sid cmt y k msg ctx n0 c0 hk hs] at hr0
      obtain ⟨hd, -, hr0⟩ := (mem_support_bind_iff _ _ _).mp hr0
      rw [mem_pure_eq hr0]
      refine h.update sid (some ⟨msg, ctx, n0, .revealed (Function.update cmt k.h c0) none
        (fun s => S.commit k.rho (hd.1 s)) (fun _ => none)⟩) 1 0 (fun _ h' => h')
        (fun t' ht' => ?_) rfl rfl (le_of_eq rfl) ?_
      · change (y.g.st.tab.cacheQuery _ _) t' = none at ht'
        rcases eq_or_ne t' (H.cmtIn k.tr k.h fun s => S.commit k.rho (hd.1 s)) with rfl | hne
        · rw [QueryCache.cacheQuery_self] at ht'
          cases ht'
        · rw [QueryCache.cacheQuery_of_ne _ _ hne] at ht'
          exact ht'
      · have e1 : remCost S c (some ⟨msg, ctx, n0, .revealed (Function.update cmt k.h c0) none
            (fun s => S.commit k.rho (hd.1 s)) (fun _ => none)⟩) =
            r3Cost S c + finCost S c := rfl
        have e2 : revIn H y sid = [] := revIn_nil y sid (by rw [hs]; rfl)
        rw [e1, e2, hs]
        change r3Cost S c + finCost S c + 1 + 0 ≤ c.hashCommit + r3Cost S c + finCost S c + 0
        omega
    · rw [sign3_r2_none H p sid cmt y hcs] at hr0
      rw [mem_pure_eq hr0]
      exact h.calm (q := 0) ⟨fun _ h' => h', fun _ h' => h', rfl, rfl, le_refl _⟩
  -- the answer kept at the input written taken out
  have hB : AK H c n (dropWritten H r0.1 r0.2) := by
    have hd := dropWritten_shrink H r0.1 r0.2
    have hst := dropWritten_st H r0.1 r0.2
    exact hA.calm (q := 0) ⟨hd.1, fun t ht => by rw [← hst]; exact ht, by rw [hst], hd.2,
      by rw [hst]; exact Nat.le_add_right _ _⟩
  -- what G4a adds
  obtain ⟨hst, hl⟩ := sideStepV_loose H seed sid r0.1 (dropWritten H r0.1 r0.2) r hr
  refine hB.of_loose (κ := 0) [] (fun t ht => Or.inl (hl t ht)) ?_
  change r.2.g.st.asked.length + 0 + pot S c r.2.g.st.sess ≤ _
  rw [hst]
  omega

/-- **A `round3` of G4a keeps the count**, in a scheme with a slot. -/
theorem round3B_ak (hK : 0 < S.slots) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (sid : B32) (w : Party → Slot S → S.Rk) {n : ℕ} (y : G3St H) (h : AK H c n y)
    (z : Option (Slot S → Option S.Resp) × G3St H)
    (hz : z ∈ support (round3B (base4a H) true p sid w y)) : AK H c n z.2 := by
  by_cases hcs : ∃ k msg ctx n0 cmts fd own z r1, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n0, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
  · obtain ⟨k, msg, ctx, n0, cmts, fd, own, z0, r1, hk, hs, hkept⟩ := hcs
    rw [round3B_some H p sid w y k msg ctx n0 cmts fd own z0 r1 hk hs hkept] at hz
    unfold r3Form at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_calm H _ (commitmentsOpen_bound S hc (keyOf k p) cmts
      (Function.update w k.h r1.w)) y r hr
    have h2 : 2 ≤ c.challenge := challenge_cost_two H hc msg ctx
    have hkc : 1 ≤ S.slots * c.challenge := Nat.mul_pos hK (by omega)
    have hrem : remCost S c (y.g.st.sess sid) = r3Cost S c + finCost S c := by
      rw [hs]
      rfl
    have hlen := revIn_length_le y sid
    have hclosed : ∀ X : G3St H, Calm (3 * c.hashCommit) y X →
        AK H c n (y.keep (X.setSess sid (some ⟨msg, ctx, n0, .closed⟩))) := fun X hX => by
      refine h.keep_setSess y sid _ (3 * c.hashCommit) 0 hX ?_
      rw [hrem]
      change 0 + 3 * c.hashCommit + _ ≤ 3 * c.hashCommit + S.slots * c.challenge + finCost S c + 0
      omega
    unfold r3Rest at hz
    split at hz
    · split at hz
      · rw [mem_pure_eq hz]
        exact hclosed (r.2.mark false) ⟨s1.pend, s1.tab, s1.key, s1.sess, s1.asked⟩
      · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have s2 := base4a_run_calm H _ (signSlots_bound S hc (keyOf k p) msg ctx r1.mask
          (useVec true (y.found sid) (Function.update w k.h r1.w))) _ z1 hz1
        have htab := signSlots_run_tab H hK (keyOf k p) msg ctx r1.mask
          (useVec true (y.found sid) (Function.update w k.h r1.w)) _ z1 hz1
        have s12 : Calm (3 * c.hashCommit + S.slots * c.challenge) y z1.2 :=
          Calm.trans (⟨s1.pend, s1.tab, s1.key, s1.sess, s1.asked⟩ :
            Calm (3 * c.hashCommit) y (r.2.mark (agrees (y.found sid)
              (Function.update w k.h r1.w)))) s2
        rw [mem_pure_eq hz]
        refine h.update_held sid (some ⟨msg, ctx, n0, .responded (useVec true (y.found sid)
          (Function.update w k.h r1.w)) z1.1⟩) (3 * c.hashCommit + S.slots * c.challenge) 0 s12.pend
          s12.tab s12.key ?_ s12.asked (fun t ht => ?_) ?_
        · change Function.update z1.2.g.st.sess sid _ = _
          rw [s12.sess]
        · obtain ⟨k', msg', ctx', n', cmts', fd', own', z', e1, e2, e3⟩ := ht
          rw [hk] at e1
          rw [hs] at e2
          cases e1
          cases e2
          rw [e3]
          exact htab
        · rw [hrem]
          change finCost S c + (3 * c.hashCommit + S.slots * c.challenge) ≤
            3 * c.hashCommit + S.slots * c.challenge + finCost S c + 0
          omega
    · rw [mem_pure_eq hz]
      exact hclosed r.2 s1
  · rw [round3B_else H p sid w y hcs] at hz
    rw [mem_pure_eq hz]
    exact h.calm (q := 0) ⟨fun _ h' => h', fun _ h' => h', rfl, rfl, le_refl _⟩

/-- **A `finish` of G4a keeps the count.** -/
theorem finishB_ak {c : HashCost} (hc : HashCostBound S c) (sid : B32)
    (zz : Party → Slot S → Option S.Resp) {n : ℕ} (y : G3St H) (h : AK H c n y)
    (z : Option S.Sig × G3St H) (hz : z ∈ support (finishB (base4a H) sid zz y)) :
    AK H c n z.2 := by
  by_cases hcs : ∃ k msg ctx n0 w zOwn, y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n0, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n0, w, zOwn, hk, hs⟩ := hcs
    rw [finishB_some H sid zz y k msg ctx n0 w zOwn hk hs] at hz
    unfold finForm at hz
    obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have s1 := base4a_run_calm H _ (combineGated_bound S hc k.pk msg ctx w
      (Function.update zz k.h zOwn)) y r hr
    rw [mem_pure_eq hz]
    refine h.keep_setSess y sid _ (finCost S c) 0 s1 ?_
    have e2 : revIn H y sid = [] := revIn_nil y sid (by rw [hs]; rfl)
    rw [e2, hs]
    change 0 + finCost S c + 0 ≤ finCost S c + 0
    omega
  · rw [finishB_else H sid zz y hcs] at hz
    rw [mem_pure_eq hz]
    exact h.calm (q := 0) ⟨fun _ h' => h', fun _ h' => h', rfl, rfl, le_refl _⟩

/-- **What a query of the adversary adds to the count, against the signer of G4a**: at most 1
if it is a hash query, at most the cost of an attempt if it starts one, and nothing
otherwise. -/
theorem sim4a_ak (hK : 0 < S.slots) {c : HashCost} (hc : HashCostBound S c) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H) (n : ℕ) (h : AK H c n s.2)
    (w : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim4a H true p) t).run s)) :
    AK H c (n + (if isIdealSchemeHash S t = true then 1 else 0) +
      (if isIdealAttemptStart S t = true then attCost S c else 0)) w.2.2 := by
  rcases t with t | q
  · rw [sim4a_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have hcalm := base4a_calm H t s.2 a ha
    rcases t with m | t
    · exact (h.calm hcalm).mono (le_of_eq rfl)
    · exact (h.calm hcalm).mono (le_of_eq rfl)
  · rw [sim4a_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    cases q with
    | start sid msg ctx =>
      exact (sign3_open_ak H hc p _ rfl s.2 h a ha).mono (le_of_eq rfl)
    | next sid => exact (sign3_open_ak H hc p _ rfl s.2 h a ha).mono (le_of_eq rfl)
    | round2 sid cmt => exact (round2A_ak H hc p sid cmt s.2 h a ha).mono (le_of_eq rfl)
    | round3 sid w' => exact (round3B_ak H hK hc p sid w' s.2 h a ha).mono (le_of_eq rfl)
    | finish sid zz => exact (finishB_ak H hc sid zz s.2 h a ha).mono (le_of_eq rfl)

/-! ## The run -/

/-- **A property with a number that two kinds of counted queries raise, over a run**: if a
query leads from a state with the number `n` to a state with the number `n`, and 1 more when
it is of the first kind, and `C` more when it is of the second kind, a program with at most
`n₁` queries of the first kind and `n₂` of the second leads from the number `n` to the
number `n + n₁ + C * n₂`. -/
theorem run_family2 {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (Q : ℕ → σ → Prop)
    (hQ : ∀ n n' s, n ≤ n' → Q n s → Q n' s) (p₁ p₂ : ι → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (C : ℕ)
    (hstep : ∀ t s n, Q n s → ∀ w ∈ support ((impl t).run s),
      Q (n + (if p₁ t then 1 else 0) + (if p₂ t then C else 0)) w.2)
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h1 : oa.IsQueryBoundP p₁ n₁)
    (h2 : oa.IsQueryBoundP p₂ n₂) (s : σ) (n : ℕ) (hs : Q n s) (z : α × σ)
    (hz : z ∈ support ((simulateQ impl oa).run s)) : Q (n + n₁ + C * n₂) z.2 := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s n with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hQ n _ s (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    obtain ⟨hc1, hk1⟩ := h1
    obtain ⟨hc2, hk2⟩ := h2
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hst := hstep t s n hs w hw
    have hi := ih w.1 (hk1 w.1) (hk2 w.1) w.2 _ hst hz
    by_cases hp1 : p₁ t
    · have hpos1 : 0 < n₁ := hc1.resolve_left (not_not.2 hp1)
      by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
      · simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
    · by_cases hp2 : p₂ t
      · have hpos2 : 0 < n₂ := hc2.resolve_left (not_not.2 hp2)
        have hm : C * (n₂ - 1) + C = C * n₂ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos2)
          rw [Nat.succ_sub_one, Nat.mul_succ]
        simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi
      · simp only [hp1, hp2, ↓reduceIte] at hi
        exact hQ _ _ _ (by omega) hi

/-! ## The count at the end of the game -/

/-- The inputs of the message hash of the sessions that have revealed are paid by the sum
over the sessions. -/
theorem revIn_flatMap_le {c : HashCost} (hpos : 0 < c.hashCommit) (y : G3St H) :
    ∀ L : List B32, (L.flatMap (revIn H y)).length ≤
      (L.map fun sid => remCost S c (y.g.st.sess sid)).sum
  | [] => le_refl _
  | sid :: L => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (revIn_le_rem hpos y sid) (revIn_flatMap_le hpos y L)

/-- **The list of the inputs asked and the answers kept that can carry a 32-byte value, at
the end of the game G4a** (`Sim/Plan.md`, G4). Under `HashCostBound` and `SimBudget`, in a
scheme with a slot, for an adversary bounded as the lemma asks: a list holds every input of
the commitment hash at which an answer is kept and which the table does not hold, and with
the list of the inputs asked it has at most `qROs` entries. -/
theorem g4a_asked_kept (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) :
    ∃ l : List S.ιRO,
      (∀ t, (z.2.g.pend t).isSome = true → z.2.g.st.tab t = none →
        (H.cmtOf t).isSome = true → t ∈ l) ∧
      z.2.g.st.asked.length + l.length ≤ qROs := by
  have hpos := hashCommit_pos H hc
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  unfold g4aRun at hz
  rw [game4a_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail4a at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  change ∃ l : List S.ιRO,
    (∀ t, (v.2.g.pend t).isSome = true → v.2.g.st.tab t = none →
      (H.cmtOf t).isSome = true → t ∈ l) ∧ v.2.g.st.asked.length + l.length ≤ qROs
  -- the first stage
  have c1 := base4a_run_calm H _ (ha rho) (G3St.init H) z1 hz1
  have h0 : AK H c 0 (G3St.init H) :=
    ⟨[], fun t ht => absurd ht.1 Bool.false_ne_true, le_of_eq (by
      change 0 + 0 + pot S c (fun _ : B32 => (none : Option (SimSess S))) = 0
      rw [pot_none])⟩
  have h1 : AK H c (0 + a) z1.2 := h0.calm c1
  -- the key is told: no session has revealed yet
  have hk1 : ∀ k : SimKey S, AK H c (0 + a) (z1.2.setKey k) := fun k => by
    obtain ⟨l, g1, g2⟩ := h1
    refine ⟨l, fun t ht => g1 t ⟨ht.1, ht.2.1, ht.2.2.1, fun hr => ?_⟩, g2⟩
    obtain ⟨sid, k', msg, ctx, n, cmts, fd, own, z0, -, e2, -⟩ := hr
    rw [c1.sess] at e2
    cases e2
  -- the second stage
  have h2 := run_family2 (simRunImpl (sim4a H true piece))
    (fun n (s : SimTrack S × G3St H) => AK H c n s.2) (fun n n' s hn hq => hq.mono hn)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s n hs w hw => sim4a_ak H hK hc piece t s n hs w hw) _ (hbm _ _ _)
    (hS _ _ _) _ (0 + a) (hk1 _) y hy
  -- the verification
  have c3 := base4a_run_calm H _ (hc.verify _ _ _) y.2.2 v hv
  have h3 := (h2 : AK H c (0 + a + b + attCost S c * qS) y.2.2).calm c3
  obtain ⟨l, g1, g2⟩ := h3
  have hsum : (Finset.univ.toList.flatMap (revIn H v.2)).length ≤ pot S c v.2.g.st.sess := by
    refine le_trans (revIn_flatMap_le H hpos v.2 _) (le_of_eq ?_)
    exact Finset.sum_map_toList _ _
  refine ⟨l ++ Finset.univ.toList.flatMap (revIn H v.2), fun t hp ht hv' => ?_, ?_⟩
  · by_cases hr : RevAt H v.2 t
    · obtain ⟨sid, k, msg, ctx, n, cmts, fd, own, z0, e1, e2, e3⟩ := hr
      have hrs : RevS H v.2 sid t := ⟨k, msg, ctx, n, cmts, fd, own, z0, e1, e2, e3⟩
      have hsid : sid ∈ (Finset.univ : Finset B32).toList := by
        simp only [Finset.mem_toList, Finset.mem_univ]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨sid, hsid, revS_mem hrs⟩)
    · exact List.mem_append_left _ (g1 t ⟨hp, ht, hv', hr⟩)
  · rw [List.length_append]
    rw [attCost_eq] at g2
    unfold SimBudget at hb
    have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
        qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
    omega

/-! ## The list `seen` against the list of the inputs asked -/

/-- **The list `seen` against the list of the inputs asked, at the end of a game on the state
`G3St`**: it holds at most `2 * qS` values more, for an adversary that starts at most `qS`
attempts. No other hypothesis. -/
theorem game3_seen_le_asked (strict : Bool) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (game3 H strict A)) :
    z.2.seen.length ≤ z.2.g.st.asked.length + 2 * qS := by
  rw [game3_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail3 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [mem_pure_eq hz]
  have b1 := base3_run_base3 H _ (G3St.init H) z1 hz1
  have c1 : z1.2.seen.length + 0 ≤ 0 + z1.2.g.st.asked.length := b1.count
  have w1 : waiting z1.2.g.st.sess = 0 := by
    rw [b1.sess]
    exact waiting_none
  have e2 := run_count2 (simRunImpl (sim3 H strict piece))
    (fun s : SimTrack S × G3St H => s.2.seen.length + waiting s.2.g.st.sess)
    (fun s : SimTrack S × G3St H => s.2.g.st.asked.length)
    (fun t => isIdealAttemptStart S t = true) 2
    (fun t s w hw => sim3_count_gen H strict piece t s w hw) _ (hA.1 _ _ _) _ y hy
  change (y.2.2.seen.length + waiting y.2.2.g.st.sess) + z1.2.g.st.asked.length ≤
    (z1.2.seen.length + waiting z1.2.g.st.sess) + y.2.2.g.st.asked.length + 2 * qS at e2
  have b3 := base3_run_base3 H _ y.2.2 v hv
  have c3 := b3.count
  change v.2.seen.length ≤ v.2.g.st.asked.length + 2 * qS
  omega

/-- The same at the end of the game G4a: it is a fact about the game G3 that does not read
the answers kept. -/
theorem g4a_seen_le_asked (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) :
    z.2.seen.length ≤ z.2.g.st.asked.length + 2 * qS :=
  g4a_support_of_g3 H A (fun r => r.2.seen.length ≤ r.2.g.st.asked.length + 2 * qS)
    (fun z hz => game3_seen_le_asked H true A hA z hz) z hz

/-! ## The joint count -/

/-- **The joint count of a state**: a list holds every input of the commitment hash at which
an answer is kept and which the table does not hold, and with the list `seen` it has at most
`L` entries. -/
def JointLe (L : ℕ) (y : G3St H) : Prop :=
  ∃ l : List S.ιRO,
    (∀ t, (y.g.pend t).isSome = true → y.g.st.tab t = none → (H.cmtOf t).isSome = true →
      t ∈ l) ∧
    y.seen.length + l.length ≤ L

/-- **The joint count at the end of the game G4a** (`Sim/Plan.md`, G4, the third event).
Under `HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary that starts
at most `qS` attempts and asks the hash functions at most `qRO` times: the values on the list
`seen` and the answers kept beside the table that can carry a 32-byte value, at inputs that
the table does not hold, are together at most `qROs + 2 * qS`. -/
theorem g4a_joint_count (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) :
    JointLe H (qROs + 2 * qS) z.2 := by
  obtain ⟨l, h1, h2⟩ := g4a_asked_kept H hK hc hb A hA z hz
  have h3 := g4a_seen_le_asked H A hA z hz
  exact ⟨l, h1, by omega⟩

/-- **The joint count at the end of the game G4a with marks.** -/
theorem g4m_joint_count (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (z : Bool × G3St H × G4Aux S) (hz : z ∈ support (g4mRun H A)) :
    JointLe H (qROs + 2 * qS) z.2.1 := by
  have hm : (z.1, z.2.1) ∈ support (g4aRun H A) := by
    rw [← g4m_proj H A, support_map]
    exact ⟨z, hz, rfl⟩
  exact g4a_joint_count H hK hc hb A hA (z.1, z.2.1) hm

end Group101Proof
