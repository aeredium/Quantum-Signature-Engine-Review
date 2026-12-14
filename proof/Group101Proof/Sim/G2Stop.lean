import Group101Proof.Sim.G2Left

/-!
# The mark of an attempt is fixed after its `round2`

`Sim/Plan.md`, section 5, game G2, point (b), and section 8, goal 5, (d2). The mark of the
attempt number `j` is set by a hash query at the input of its commitments while the table
does not hold that input. The `round2` of the attempt writes the answer kept at that input,
so from then on the mark does not change. This file proves it and reads the mark on the run
that is stopped there:

* `runUntil_support`: a run that stops ends in a state of every invariant of the steps, and
  where it stopped at a query the rule for stopping holds;
* `InvW`, `implX_invW`: a session that waits keeps what the party holds after round 1, the
  number of its attempt is the number of an attempt that was started, the input recorded for
  that number is the input of the commitments kept, and an answer is kept at it;
* `Frozen`, `implX_frozen`: once the table holds the input of the attempt number `j`, no
  step changes its mark;
* `stopAt`: the rule "the query is the `round2` of a session that waits and whose current
  attempt is number `j`"; `stop_frozen`: the step at such a query leaves the table with that
  input;
* `stopEnd`, `stopX`: the game stopped by that rule, which says whether the mark of `j` is
  set: at the stop, or, when the run ends without a stop, after the verification;
* `gameX_mark_eq_stop`: the mark of `j` is set as often in the whole game as in the game
  stopped (`runUntil_resume`).

No hypothesis on the scheme is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **A run that stops ends in a state of every invariant of the steps**, and where it
stopped at a query the rule for stopping holds in that state. -/
theorem runUntil_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (stop : ι → σ → Bool) (P : σ → Prop)
    (hP : ∀ t s, P s → ∀ w ∈ support ((impl t).run s), P w.2) (oa : OracleComp spec α) (s : σ)
    (hs : P s) (z : Stopped spec α × σ) (hz : z ∈ support (runUntil impl stop oa s)) :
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
      exact ih w.1 w.2 (hP t s hs w hw) hz

variable {S : Scheme} {H : HashShape S}

/-! ## The sessions that wait -/

/-- **The invariant of the sessions that wait**: the number of the current attempt of such a
session is the number of an attempt that was started; the signer was told a key; the session
keeps what the party holds after round 1; the input recorded for the attempt is the input of
the commitments kept; and an answer is kept at that input. -/
def InvW (x : G2St H) (a : G2Aux H) : Prop :=
  ∀ sid, isCommitted (x.st.sess sid) = true → a.att sid < a.n ∧
    ∃ (k : SimKey S) (r1 : Round1State S), x.st.key = some k ∧ x.kept sid = some r1 ∧
      a.inp (a.att sid) = some (H.cmtIn k.tr k.h r1.w) ∧
      (x.pend (H.cmtIn k.tr k.h r1.w)).isSome = true

/-- What keeps the invariant: no new session waits, and the key, what is kept, the answers
kept, the numbers of the attempts and their inputs stay. -/
theorem InvW.frame {x y : G2St H} {a a' : G2Aux H} (h : InvW x a)
    (hs : ∀ sid, isCommitted (y.st.sess sid) = true → isCommitted (x.st.sess sid) = true)
    (hk : y.st.key = x.st.key) (hkept : y.kept = x.kept) (hp : y.pend = x.pend)
    (hatt : a'.att = a.att) (hn : a'.n = a.n) (hi : a'.inp = a.inp) : InvW y a' := by
  intro sid hc
  obtain ⟨h1, k, r1, e1, e2, e3, e4⟩ := h sid (hs sid hc)
  rw [hatt, hn, hi, hk, hkept, hp]
  exact ⟨h1, k, r1, e1, e2, e3, e4⟩

/-- A session set to a phase that does not wait lets no new session wait. -/
theorem setSess_committed (x : G2St H) (sid : B32) (v : Option (SimSess S))
    (hv : isCommitted v = false) (s : B32)
    (hc : isCommitted ((x.setSess sid v).st.sess s) = true) :
    isCommitted (x.st.sess s) = true := by
  change isCommitted (Function.update x.st.sess sid v s) = true at hc
  rcases eq_or_ne s sid with rfl | hne
  · rw [Function.update_self, hv] at hc
    cases hc
  · rwa [Function.update_of_ne hne] at hc

/-- The invariant after an attempt has started. -/
theorem InvW.opened {x : G2St H} {a a' : G2Aux H} (h : InvW x a) (hatt : a'.att = a.att)
    (hn : a'.n = a.n) (hi : a'.inp = a.inp) (k : SimKey S) (hk : x.st.key = some k)
    (sid : B32) (r1 : Round1State S) (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w))
    (v : Option (SimSess S)) :
    InvW (({ x with
        kept := Function.update x.kept sid (some r1)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
        bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess sid v)
      (a'.opened x (({ x with
        kept := Function.update x.kept sid (some r1)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
        bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess sid v)
        sid) := by
  have he := inpOf_eq x (({ x with
      kept := Function.update x.kept sid (some r1)
      pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
      bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess sid v) k sid r1 hk
    (by change Function.update x.kept sid (some r1) sid = some r1
        exact Function.update_self _ _ _)
  intro s hc
  change Function.update a'.att sid a'.n s < a'.n + 1 ∧ ∃ (k' : SimKey S) (r1' : Round1State S),
    x.st.key = some k' ∧ Function.update x.kept sid (some r1) s = some r1' ∧
      Function.update a'.inp a'.n (inpOf x _ sid) (Function.update a'.att sid a'.n s) =
        some (H.cmtIn k'.tr k'.h r1'.w) ∧
      ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) (H.cmtIn k'.tr k'.h r1'.w)).isSome = true
  rcases eq_or_ne s sid with rfl | hne
  · rw [Function.update_self, Function.update_self, Function.update_self, he]
    exact ⟨Nat.lt_succ_self _, k, r1, hk, rfl, rfl, by rw [QueryCache.cacheQuery_self]; rfl⟩
  · change isCommitted (Function.update x.st.sess sid v s) = true at hc
    rw [Function.update_of_ne hne] at hc
    obtain ⟨h1, k', r1', e1, e2, e3, e4⟩ := h s hc
    rw [Function.update_of_ne hne, Function.update_of_ne hne, hatt, hn]
    refine ⟨Nat.lt_succ_of_lt h1, k', r1', e1, e2, ?_, ?_⟩
    · rw [Function.update_of_ne (Nat.ne_of_lt h1), hi]
      exact e3
    · rcases eq_or_ne (H.cmtIn k'.tr k'.h r1'.w) (H.cmtIn k.tr k.h r1.w) with e | e
      · rw [e, QueryCache.cacheQuery_self]
        rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ e]
        exact e4

/-- **A signing query keeps the invariant of the sessions that wait.** -/
theorem InvW.sign {q : SignQuery S} {x y : G2St H} {ans : Bool} {a : G2Aux H} (h : InvW x a)
    (hsh : StepShape q x ans y) : InvW y (auxSign q x ans y a) := by
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, -, -, rfl⟩ |
    ⟨sid, ss, k, rfl, rfl, -, -, rfl⟩ | ⟨k, r1, v, ⟨sid, cmt, rfl⟩, -, -, -, hv, rfl⟩ |
    ⟨r, v, hq, hn2, hr, hv, -, -, rfl⟩
  · cases q with
    | start sid msg ctx => exact h
    | next sid =>
      exact h.frame (fun _ hc => hc) rfl rfl rfl (leave_frame a y sid).2.2.2
        (leave_frame a y sid).1 (leave_frame a y sid).2.1
    | round2 sid cmt => exact h
    | round3 sid w => exact h.frame (fun _ hc => hc) rfl rfl rfl rfl rfl rfl
    | finish sid z => exact h.frame (fun _ hc => hc) rfl rfl rfl rfl rfl rfl
  · cases q with
    | start sid msg ctx => exact h.opened rfl rfl rfl k hk sid r1 u v
    | next sid =>
      exact h.opened (leave_frame a x sid).2.2.2 (leave_frame a x sid).1
        (leave_frame a x sid).2.1 k hk sid r1 u v
    | round2 sid cmt => cases hq
    | round3 sid w => cases hq
    | finish sid z => cases hq
  · exact h.frame (setSess_committed x sid _ rfl) rfl rfl rfl (leave_frame a x sid).2.2.2
      (leave_frame a x sid).1 (leave_frame a x sid).2.1
  · obtain ⟨e1, e2, -, e4, -⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) x
    refine h.frame (fun s hc => ?_) e4 e2 e1 rfl rfl rfl
    have hc' := setSess_committed (writeKept H (H.cmtIn k.tr k.h r1.w) x) sid v hv s hc
    rwa [(writeKept_frame H (H.cmtIn k.tr k.h r1.w) x).2.2.2.2] at hc'
  · have hf : ∀ a' : G2Aux H, a'.att = a.att → a'.n = a.n → a'.inp = a.inp →
        InvW (r.setSess (qsid q) v) a' := fun a' h1 h2 h3 =>
      h.frame (fun s hc => by
        have hc' := setSess_committed r (qsid q) v hv s hc
        rwa [hr.2.2.2.1] at hc') hr.2.2.1 hr.2.1 hr.1 h1 h2 h3
    cases q with
    | start sid msg ctx => cases hq
    | next sid => cases hq
    | round2 sid cmt => exact absurd rfl (hn2 sid cmt)
    | round3 sid w => exact hf _ rfl rfl rfl
    | finish sid z => exact hf _ rfl rfl rfl

variable (H)

/-- **Every query of the adversary keeps the invariant of the sessions that wait.** -/
theorem implX_invW (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : InvW s.1.2 s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : InvW w.2.1.2 w.2.2 := by
  obtain ⟨ha, hsh⟩ := implX_cases H op hop p t s w hw
  rw [ha]
  rcases t with t | q
  · have hsh' : BaseRel s.1.2 w.2.1.2 := hsh
    exact hs.frame (fun sid hc => by rwa [hsh'.2.2.2.1] at hc) hsh'.2.2.1 hsh'.2.1 hsh'.1
      rfl rfl rfl
  · exact hs.sign hsh

variable {H}

/-! ## Once the table holds the input of an attempt, its mark is fixed -/

/-- **The mark of the attempt number `j` is fixed at `b`**: the attempt was started, its mark
is `b`, and the table holds the input of its commitments. -/
def Frozen (j : ℕ) (b : Bool) (x : G2St H) (a : G2Aux H) : Prop :=
  j < a.n ∧ a.mark j = b ∧ ∃ t, a.inp j = some t ∧ (x.st.tab t).isSome = true

/-- What keeps a mark fixed: the table loses no input, and what is beside the state keeps the
attempt, its input and its mark. -/
theorem Frozen.frame {j : ℕ} {b : Bool} {x y : G2St H} {a a' : G2Aux H} (h : Frozen j b x a)
    (ht : ∀ t, (x.st.tab t).isSome = true → (y.st.tab t).isSome = true) (hn : a.n ≤ a'.n)
    (hi : a'.inp j = a.inp j) (hm : a'.mark j = a.mark j) : Frozen j b y a' := by
  obtain ⟨h1, h2, t, h3, h4⟩ := h
  exact ⟨lt_of_lt_of_le h1 hn, hm.trans h2, t, hi.trans h3, ht t h4⟩

/-- A step that asks the hash functions keeps a mark fixed. -/
theorem Frozen.hit {j : ℕ} {b : Bool} {x y y' : G2St H} {a : G2Aux H} (h : Frozen j b x a)
    (ht' : ∀ t, (x.st.tab t).isSome = true → (y'.st.tab t).isSome = true) :
    Frozen j b y' (a.hit x y) := by
  refine h.frame ht' (le_refl _) rfl ?_
  obtain ⟨-, -, t, h3, h4⟩ := h
  change (a.mark j || hitAt x y (a.inp j)) = a.mark j
  rw [h3]
  change (a.mark j || ((x.st.tab t).isNone && (x.pend t).isSome && (y.st.tab t).isSome)) = a.mark j
  rcases htab : x.st.tab t with _ | u
  · rw [htab] at h4
    cases h4
  · cases a.mark j <;> rfl

/-- An attempt that starts keeps the mark of an earlier attempt fixed. -/
theorem Frozen.opened {j : ℕ} {b : Bool} {x y : G2St H} {a a' : G2Aux H} (h : Frozen j b x a)
    (ht : ∀ t, (x.st.tab t).isSome = true → (y.st.tab t).isSome = true) (hn : a'.n = a.n)
    (hi : a'.inp = a.inp) (hm : a'.mark = a.mark) (x' y' : G2St H) (sid : B32) :
    Frozen j b y (a'.opened x' y' sid) := by
  have hj : j < a'.n := by rw [hn]; exact h.1
  refine h.frame ht ?_ ?_ ?_
  · change a.n ≤ a'.n + 1
    rw [hn]
    exact Nat.le_succ _
  · change Function.update a'.inp a'.n _ j = a.inp j
    rw [Function.update_of_ne (Nat.ne_of_lt hj), hi]
  · change Function.update a'.mark a'.n _ j = a.mark j
    rw [Function.update_of_ne (Nat.ne_of_lt hj), hm]

/-- **A signing query keeps a mark fixed.** -/
theorem Frozen.sign {j : ℕ} {b : Bool} {q : SignQuery S} {x y : G2St H} {ans : Bool}
    {a : G2Aux H} (h : Frozen j b x a) (hsh : StepShape q x ans y) :
    Frozen j b y (auxSign q x ans y a) := by
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, -, -, rfl⟩ |
    ⟨sid, ss, k, rfl, rfl, -, -, rfl⟩ | ⟨k, r1, v, ⟨sid, cmt, rfl⟩, -, -, -, hv, rfl⟩ |
    ⟨r, v, hq, hn2, hr, hv, -, -, rfl⟩
  · cases q with
    | start sid msg ctx => exact h
    | next sid =>
      exact h.frame (fun _ ht => ht) (le_of_eq (leave_frame a y sid).1.symm)
        (congrFun (leave_frame a y sid).2.1 j) (congrFun (leave_frame a y sid).2.2.1 j)
    | round2 sid cmt => exact h
    | round3 sid w => exact h.hit (fun _ ht => ht)
    | finish sid z => exact h.hit (fun _ ht => ht)
  · cases q with
    | start sid msg ctx => exact h.opened (fun _ ht => ht) rfl rfl rfl _ _ sid
    | next sid =>
      exact h.opened (fun _ ht => ht) (leave_frame a x sid).1 (leave_frame a x sid).2.1
        (leave_frame a x sid).2.2.1 _ _ sid
    | round2 sid cmt => cases hq
    | round3 sid w => cases hq
    | finish sid z => cases hq
  · exact h.frame (fun _ ht => ht) (le_of_eq (leave_frame a x sid).1.symm)
      (congrFun (leave_frame a x sid).2.1 j) (congrFun (leave_frame a x sid).2.2.1 j)
  · exact h.frame (writeKept_tab H (H.cmtIn k.tr k.h r1.w) x).1 (le_refl _) rfl rfl
  · cases q with
    | start sid msg ctx => cases hq
    | next sid => cases hq
    | round2 sid cmt => exact absurd rfl (hn2 sid cmt)
    | round3 sid w => exact h.hit hr.2.2.2.2.1
    | finish sid z => exact h.hit hr.2.2.2.2.1

variable (H)

/-- **Every query of the adversary keeps a mark fixed.** -/
theorem implX_frozen (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (j : ℕ) (b : Bool) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : Frozen j b s.1.2 s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : Frozen j b w.2.1.2 w.2.2 := by
  obtain ⟨ha, hsh⟩ := implX_cases H op hop p t s w hw
  rw [ha]
  rcases t with t | q
  · have hsh' : BaseRel s.1.2 w.2.1.2 := hsh
    exact hs.hit hsh'.2.2.2.2.1
  · exact hs.sign hsh

variable {H}

/-! ## The stop at the `round2` of the attempt number `j` -/

/-- **The rule for stopping**: the query is the `round2` of a session that waits and whose
current attempt is number `j`. -/
def stopAt (j : ℕ) : (IdealSpec S).Domain → (SimTrack S × G2St H) × G2Aux H → Bool
  | .inr (.round2 sid _), s => isCommitted (s.1.2.st.sess sid) && decide (s.2.att sid = j)
  | _, _ => false

variable (H)

/-- **The step at the stop fixes the mark**: after the `round2` of a session that waits and
whose current attempt is number `j`, the table holds the input of that attempt, and its mark
is what it was. -/
theorem stop_frozen (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (j : ℕ) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : InvW s.1.2 s.2) (hst : stopAt j t s = true)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : Frozen j (s.2.mark j) w.2.1.2 w.2.2 := by
  obtain ⟨ha, hsh⟩ := implX_cases H op hop p t s w hw
  rcases t with t | q
  · cases hst
  · cases q with
    | start sid msg ctx => cases hst
    | next sid => cases hst
    | round3 sid w0 => cases hst
    | finish sid z => cases hst
    | round2 sid cmt =>
      change (isCommitted (s.1.2.st.sess sid) && decide (s.2.att sid = j)) = true at hst
      have hcom : isCommitted (s.1.2.st.sess sid) = true := by
        rcases h : isCommitted (s.1.2.st.sess sid) with _ | _
        · rw [h] at hst
          cases hst
        · rfl
      have hj : s.2.att sid = j := by
        rw [hcom, Bool.true_and] at hst
        exact of_decide_eq_true hst
      obtain ⟨hlt, k, r1, e1, e2, e3, e4⟩ := hs sid hcom
      rw [hj] at hlt e3
      rw [ha]
      have hsh' : StepShape (SignQuery.round2 sid cmt) s.1.2
        (accepted (SignQuery.round2 sid cmt) w.1) w.2.1.2 := hsh
      rcases hsh' with ⟨-, -, -, hno⟩ | ⟨k', r1', u, v, hq, -⟩ | ⟨sid', ss, k', hq, -⟩ |
        ⟨k', r1', v, -, hk', -, hkp', -, hy⟩ | ⟨r, v, -, hn2, -⟩
      · have h := hno sid cmt rfl
        rw [e1, hcom, e2] at h
        cases h
      · cases hq
      · cases hq
      · rw [e1] at hk'
        cases hk'
        change s.1.2.kept sid = some r1' at hkp'
        rw [e2] at hkp'
        cases hkp'
        rw [hy]
        exact ⟨hlt, rfl, _, e3, (writeKept_tab H (H.cmtIn k.tr k.h r1.w) s.1.2).2 e4⟩
      · exact absurd rfl (hn2 sid cmt)

/-- **What the game stopped says**: where the run stopped, whether the mark of `j` is set
there; where the run ended, whether it is set after the verification. -/
def stopEnd (pk : S.PK) (j : ℕ)
    (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H)) :
    ProbComp Bool :=
  match y.1 with
  | Sum.inl out =>
    (simulateQ (baseOf H (hash2 H false)) (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run
        y.2.1.2 >>= fun v => pure ((y.2.2.hit y.2.1.2 v.2).mark j)
  | Sum.inr _ => pure (y.2.2.mark j)

/-- **The game with its attempts counted, stopped at the `round2` of the attempt number `j`**
(`Sim/Plan.md`, G2, (d2)). It says whether the mark of `j` is set. -/
def stopX (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) (j : ℕ)
    (A : IdealAdversary S) : ProbComp Bool :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        runUntil (implX H op piece) (stopAt j)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
        stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y

/-- The second stage keeps a mark fixed. -/
theorem implX_run_frozen (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (j : ℕ) (b : Bool) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (s : (SimTrack S × G2St H) × G2Aux H)
    (hs : Frozen j b s.1.2 s.2) (z : α × ((SimTrack S × G2St H) × G2Aux H))
    (hz : z ∈ support ((simulateQ (implX H op p) oa).run s)) : Frozen j b z.2.1.2 z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (implX H op p) (fun y => Frozen j b y.1.2 y.2)
    (fun t s hs w hw => implX_frozen H op hop p j b t s hs w hw) oa hs z hz

/-- **The mark of the attempt number `j` is set as often in the whole game as in the game
stopped at the `round2` of that attempt** (`Sim/Plan.md`, G2, (d2)). The mark is read on the
run stopped there, or after the verification when no such query comes. -/
theorem gameX_mark_eq_stop (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (j : ℕ) (A : IdealAdversary S) :
    Pr{let z ← gameX H op A}[z.2.2.mark j = true] = Pr{let b ← stopX H op j A}[b = true] := by
  unfold gameX stopX
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind, ← runUntil_resume (implX H op piece) (stopAt j), bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y hy => ?_
  have hW0 : InvW (z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) (G2Aux.init H) := by
    intro sid hc
    change isCommitted (z.2.st.sess sid) = true at hc
    rw [(base2_run_rel H _ _ z hz).2.2.2.1] at hc
    cases hc
  obtain ⟨hWy, hstop⟩ := runUntil_support (implX H op piece) (stopAt j)
    (fun s => InvW s.1.2 s.2) (fun t s hs w hw => implX_invW H op hop piece t s hs w hw) _ _ hW0
    y hy
  rcases y with ⟨out | ⟨t, k⟩, s⟩
  · change prEvent ((pure (out, s) : ProbComp _) >>= _) = _
    rw [pure_bind]
    change _ = prEvent ((fun b => b = true) <$>
      ((simulateQ (baseOf H (hash2 H false)) (S.mldsa.verify _ (out.1, out.2.1) out.2.2)).run
        s.1.2 >>= fun v => pure ((s.2.hit s.1.2 v.2).mark j)))
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun v _ => ?_
    rw [map_pure, map_pure]
  · have hst := hstop t k rfl
    change prEvent ((simulateQ (implX H op piece)
      ((liftM ((IdealSpec S).query t) : OracleComp (IdealSpec S) _) >>= k)).run s >>= _) =
        prEvent ((fun b => b = true) <$> (pure (s.2.mark j) : ProbComp Bool))
    rw [map_pure, simulateQ_run_query_bind, bind_assoc]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (s.2.mark j = true) : ProbComp Prop)) fun w hw => ?_)
      (OracleComp.prEvent_bind_const _ _)
    have hF := stop_frozen H op hop piece j t s hWy hst w hw
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (s.2.mark j = true) : ProbComp Prop)) fun y hy => ?_)
      (OracleComp.prEvent_bind_const _ _)
    have hF2 := implX_run_frozen H op hop piece j _ _ _ hF y hy
    rw [map_bind]
    refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _
      (fun _ => (pure (s.2.mark j = true) : ProbComp Prop)) fun v hv => ?_)
      (OracleComp.prEvent_bind_const _ _)
    rw [map_pure]
    have hF3 := (hF2.hit (y := v.2) (base2_run_rel H _ _ v hv).2.2.2.2.1).2.1
    change prEvent (pure ((y.2.2.hit y.2.1.2 v.2).mark j = true) : ProbComp Prop) = _
    rw [hF3]

end Group101Proof
