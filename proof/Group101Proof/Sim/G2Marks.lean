import Group101Proof.Sim.G2Mono
import Group101Proof.Proof.Cut

/-!
# The game G2b with a count of its attempts and a mark for each

`Sim/Plan.md`, section 5, game G2, step 3 of the route by a bad state, and section 8, goal 5,
(d1). The flag of the game G2b is raised when the input of the commitments of an attempt is
met before the attempt is revealed. To bound it the attempts are numbered, and the flag is
split into one mark for each attempt. This file carries, beside the state of G2b
(`G2Aux`):

* the number of attempts started, and for each session the number of its current attempt;
* for each attempt number the input of its commitments, once it is started;
* the number of attempts that were left while they waited: by a `next`, answered or not;
* a mark for each attempt number. The mark of an attempt is set when it starts, if the table
  or the answers kept hold the input of its commitments; and later, when a hash query, of the
  adversary or of a public operation of the scheme, is made at that input while the table
  does not hold it.

What is beside the state is computed from the query, the state before and the state after
(`auxUpd`): nothing of it is read by the signer. The handler `implX` takes the first message
of an attempt as a parameter that may read what is beside the state, so that one attempt can
be given another first message; `OpSpec` says what such a first message must do to the state.
`g2mRun` is the game with the first message of G2b.

Proven here, with no hypothesis on the scheme:

* `gameX_proj`, `g2m_proj`: the game seen without what is beside the state is the game on the
  state `G2St`; for the first message of G2b it is the game G2b;
* `InvM`, `gameX_inv`: in every state the game reaches, an answer is kept only at the input of
  an attempt that was started, and the flag is raised only if a mark is set;
* `gameX_n_le`: an adversary that starts at most `qS` attempts leaves at most `qS` attempts
  numbered;
* `g2b_flag_le_marks`: the flag of G2b is raised with probability at most the sum, over the
  attempt numbers below `qS`, of the probability that the mark of that number is set.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme}

/-- **What is carried beside the state of G2b** to count its attempts. -/
structure G2Aux (H : HashShape S) where
  /-- The number of attempts started. -/
  n : ℕ
  /-- The number of the current attempt of each session. -/
  att : B32 → ℕ
  /-- The input of the commitments of each attempt that was started. -/
  inp : ℕ → Option S.ιRO
  /-- The mark of each attempt. -/
  mark : ℕ → Bool
  /-- The number of attempts that were left while they waited. -/
  left : ℕ

variable (H : HashShape S)

/-- No attempt started. -/
def G2Aux.init : G2Aux H := ⟨0, fun _ => 0, fun _ => none, fun _ => false, 0⟩

variable {H}

/-- Whether an input was met between two states: the table did not hold it, an answer was
kept for it, and the table holds it now. -/
def hitAt (x y : G2St H) : Option S.ιRO → Bool
  | some t => (x.st.tab t).isNone && (x.pend t).isSome && (y.st.tab t).isSome
  | none => false

/-- The marks after a step that asks the hash functions: the mark of every attempt whose
input was met is set. -/
def G2Aux.hit (a : G2Aux H) (x y : G2St H) : G2Aux H :=
  { a with mark := fun i => a.mark i || hitAt x y (a.inp i) }

/-- The input of the commitments that a session keeps, for the key the signer was told. -/
def inpOf (x y : G2St H) (sid : B32) : Option S.ιRO :=
  match x.st.key, y.kept sid with
  | some k, some r1 => some (H.cmtIn k.tr k.h r1.w)
  | _, _ => none

/-- Whether the table or the answers kept hold an input. -/
def heldAt (x : G2St H) : Option S.ιRO → Bool
  | some t => (tabL x t).isSome
  | none => false

/-- What is beside the state after an attempt of the session `sid` has started, from the
state `x` to the state `y`: the attempt takes the next number, its input is recorded, and its
mark is set if the table or the answers kept held the input. -/
def G2Aux.opened (a : G2Aux H) (x y : G2St H) (sid : B32) : G2Aux H :=
  { a with
    n := a.n + 1
    att := Function.update a.att sid a.n
    inp := Function.update a.inp a.n (inpOf x y sid)
    mark := Function.update a.mark a.n (heldAt x (inpOf x y sid)) }

/-- What is beside the state after a `next` on a session that waits, once the signer is told
the key: the attempt that waited is left. -/
def G2Aux.leave (a : G2Aux H) (x : G2St H) (sid : B32) : G2Aux H :=
  if x.st.key.isSome && isCommitted (x.st.sess sid) then { a with left := a.left + 1 } else a

/-- **What is beside the state after a signing query**, from the state `x` to the state `y`,
with `ans` saying whether a query that draws was answered. -/
def auxSign : SignQuery S → G2St H → Bool → G2St H → G2Aux H → G2Aux H
  | .start sid _ _, x, ans, y, a => if ans then a.opened x y sid else a
  | .next sid, x, ans, y, a => if ans then (a.leave x sid).opened x y sid else a.leave x sid
  | .round2 _ _, _, _, _, a => a
  | .round3 _ _, x, _, y, a => a.hit x y
  | .finish _ _, x, _, y, a => a.hit x y

/-- **What is beside the state after a query of the adversary.** -/
def auxUpd : (t : (IdealSpec S).Domain) → G2St H → (IdealSpec S).Range t → G2St H → G2Aux H →
    G2Aux H
  | .inl _, x, _, y, a => a.hit x y
  | .inr q, x, o, y, a => auxSign q x (accepted q o) y a

variable (H)

/-- **The handler of the second stage of the game G2b with its attempts counted.** It is the
handler of a signer of the kind of G2b whose first message `op` may read what is beside the
state; what is beside the state is brought up to date after each query. -/
def implX (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) (p : S.Piece) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × G2St H) × G2Aux H) ProbComp) :=
  ⟨fun t s => (fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
      (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
    (simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1⟩

/-- **A game on the state of G2b with its attempts counted**, for a first message `op`. The
first stage and the verification are those of G2b; the marks are brought up to date after
the verification. It gives the outcome, the last state and what is beside it. -/
def gameX (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (A : IdealAdversary S) : ProbComp (Bool × G2St H × G2Aux H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        (simulateQ (implX H op piece)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
        (simulateQ (baseOf H (hash2 H false))
            (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
              (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed), v.2, y.2.2.hit y.2.1.2 v.2)

/-- **The game G2b with its attempts counted and a mark for each** (`Sim/Plan.md`, G2, (d1)). -/
def g2mRun (A : IdealAdversary S) : ProbComp (Bool × G2St H × G2Aux H) :=
  gameX H (fun _ => openCmt H false) A

/-- **What a first message of an attempt must do to the state**: it keeps what the party
holds after round 1, with the first message it gives; it keeps an answer at the input of the
commitments; it raises the flag if the table or the answers kept held that input; and it
changes nothing else. -/
def OpSpec (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) : Prop :=
  ∀ a k sid x, ∀ r ∈ support (op a k sid x), ∃ (r1 : Round1State S)
    (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w)), r1.cmt = r.1 ∧
      r.2 = { x with
        kept := Function.update x.kept sid (some r1)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
        bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome }

/-- The first message of G2b does that. -/
theorem opSpec_openCmt : OpSpec H (fun _ => openCmt H false) := by
  intro a k sid x r hr
  change r ∈ support (openCmt H false k sid x) at hr
  rw [openCmt_false_eq] at hr
  obtain ⟨m, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  obtain ⟨rr, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  refine ⟨⟨m, fun s => S.commit k.rho (m s), c⟩,
    H.cmtAns k.tr k.h (fun s => S.commit k.rho (m s)) c rr, ?_, ?_⟩ <;> rw [hr]

/-- The one outcome of a program that gives a value. -/
theorem mem_pure_eq {α : Type} {a b : α} (h : a ∈ support (pure b : ProbComp α)) :
    a = b := by
  rwa [support_pure, Set.mem_singleton_iff] at h

/-! ## What a public operation of the scheme does to the state -/

variable {H}

/-- **A state and a later state with only hash queries between them**: the answers kept, what
is kept of round 1, the key and the sessions are those of the first; the table has lost no
input; a raised flag is still raised; and if the flag was raised between them, an input for
which an answer was kept, and which the table did not hold, was met. -/
def BaseRel (x y : G2St H) : Prop :=
  y.pend = x.pend ∧ y.kept = x.kept ∧ y.st.key = x.st.key ∧ y.st.sess = x.st.sess ∧
    (∀ t, (x.st.tab t).isSome = true → (y.st.tab t).isSome = true) ∧
    (x.bad = true → y.bad = true) ∧
    (y.bad = true → x.bad = true ∨
      ∃ t, x.st.tab t = none ∧ (x.pend t).isSome = true ∧ (y.st.tab t).isSome = true)

theorem BaseRel.refl (x : G2St H) : BaseRel x x :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun h => h, fun h => Or.inl h⟩

theorem BaseRel.trans {x y z : G2St H} (h1 : BaseRel x y) (h2 : BaseRel y z) : BaseRel x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun t h => b5 t (a5 t h),
    fun h => b6 (a6 h), fun h => ?_⟩
  rcases b7 h with hy | ⟨t, t1, t2, t3⟩
  · rcases a7 hy with hx | ⟨t, t1, t2, t3⟩
    · exact Or.inl hx
    · exact Or.inr ⟨t, t1, t2, b5 t t3⟩
  · refine Or.inr ⟨t, ?_, by rw [← a1]; exact t2, t3⟩
    rcases hx : x.st.tab t with _ | u
    · rfl
    · have := a5 t (by rw [hx]; rfl)
      rw [t1] at this
      cases this

variable (H)

/-- A hash query of the simulator leaves the table with its input, and with every input it
held. -/
theorem simHash_tab_grow (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) :
    (z.2.tab t).isSome = true ∧ ∀ t', (st.tab t').isSome = true → (z.2.tab t').isSome = true := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rename_i u hu
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨by rw [hu]; rfl, fun _ h => h⟩
  · obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    refine ⟨?_, fun t' h => ?_⟩
    · change ((st.tab.cacheQuery t u) t).isSome = true
      rw [QueryCache.cacheQuery_self]
      rfl
    · change ((st.tab.cacheQuery t u) t').isSome = true
      rcases eq_or_ne t' t with rfl | hne
      · rw [QueryCache.cacheQuery_self]
        rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact h

/-- **A hash query of G2b, from a state to the next.** -/
theorem hash2_rel (t : S.ιRO) (x : G2St H) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H false t).run x)) : BaseRel x z.2 := by
  unfold hash2 at hz
  change z ∈ support ((fun r : S.roSpec.Range t × G2St H =>
    (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  dsimp only at hr
  split at hr
  · rename_i u h1 h2
    rw [ite_eq_right Bool.false_ne_true, support_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨g1, g2⟩ := simHash_tab_grow H t x.st a ha
    exact ⟨rfl, rfl, simHash_key H t x.st a ha, simHash_sess H t x.st a ha, g2,
      fun _ => Bool.or_true _, fun _ => Or.inr ⟨t, h1, by rw [h2]; rfl, g1⟩⟩
  · rw [support_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨-, g2⟩ := simHash_tab_grow H t x.st a ha
    refine ⟨rfl, rfl, simHash_key H t x.st a ha, simHash_sess H t x.st a ha, g2,
      fun h => ?_, fun h => Or.inl ?_⟩
    · change (x.bad || x.bad) = true
      rw [Bool.or_self]
      exact h
    · change (x.bad || x.bad) = true at h
      rwa [Bool.or_self] at h

/-- One query on the oracles of G2b, from a state to the next. -/
theorem base2_rel (t : (unifSpec + S.roSpec).Domain) (x : G2St H)
    (z : (unifSpec + S.roSpec).Range t × G2St H)
    (hz : z ∈ support ((baseOf H (hash2 H false) t).run x)) : BaseRel x z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact BaseRel.refl x
  · exact hash2_rel H t x z hz

/-- **A public operation of the scheme on the oracles of G2b, from a state to the last.** -/
theorem base2_run_rel {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H)
    (z : α × G2St H) (hz : z ∈ support ((simulateQ (baseOf H (hash2 H false)) oa).run x)) :
    BaseRel x z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H (hash2 H false)) (fun y => BaseRel x y)
    (fun t s hs w hw => hs.trans (base2_rel H t s w hw)) oa (BaseRel.refl x) z hz

variable {H}

/-- What a step of the form `keepBad` gives: what the step gives, with the flag kept. -/
theorem keepBad_mem {α : Type} (m : G2St H → ProbComp (α × G2St H)) (x : G2St H)
    (z : α × G2St H) (hz : z ∈ support ((keepBad m).run x)) :
    ∃ r ∈ support (m x), z = (r.1, { r.2 with bad := x.bad || r.2.bad }) := by
  change z ∈ support ((fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$>
    m x) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, rfl⟩

/-- A state that keeps a raised flag of an earlier state is not changed by keeping the
flag. -/
theorem keepFlag_eq (x y : G2St H) (h : x.bad = true → y.bad = true) :
    ({ y with bad := x.bad || y.bad } : G2St H) = y := by
  rcases y with ⟨st, kept, pend, bad⟩
  dsimp only at h ⊢
  rcases hx : x.bad with _ | _
  · rfl
  · have hb := h hx
    subst hb
    rfl

variable (H)

/-- What the write of the answer kept leaves: the answers kept, what is kept of round 1, the
flag, the key and the sessions. -/
theorem writeKept_frame (t : S.ιRO) (x : G2St H) :
    (writeKept H t x).pend = x.pend ∧ (writeKept H t x).kept = x.kept ∧
      (writeKept H t x).bad = x.bad ∧ (writeKept H t x).st.key = x.st.key ∧
      (writeKept H t x).st.sess = x.st.sess := by
  rcases writeKept_cases H t x with e | ⟨-, u, -, e⟩
  · rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The write of the answer kept loses no input of the table; and where an answer is kept
at the input, the table holds the input afterwards. -/
theorem writeKept_tab (t : S.ιRO) (x : G2St H) :
    (∀ t', (x.st.tab t').isSome = true → ((writeKept H t x).st.tab t').isSome = true) ∧
      ((x.pend t).isSome = true → ((writeKept H t x).st.tab t).isSome = true) := by
  unfold writeKept
  split
  · rename_i u h1 h2
    refine ⟨fun t' h => ?_, fun _ => ?_⟩
    · change ((x.st.tab.cacheQuery t u) t').isSome = true
      rcases eq_or_ne t' t with rfl | hne
      · rw [QueryCache.cacheQuery_self]
        rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact h
    · change ((x.st.tab.cacheQuery t u) t).isSome = true
      rw [QueryCache.cacheQuery_self]
      rfl
  · rename_i hneg
    refine ⟨fun _ h => h, fun hp => ?_⟩
    rcases ht : x.st.tab t with _ | v
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hp
      exact absurd hu (hneg u ht)
    · rfl

/-! ## The shapes of a signing query -/

variable {H}

/-- Whether a session waits for its `round2` or is closed: the two phases in which nothing
reads what the session keeps of round 1. -/
def isIdle : Option (SimSess S) → Bool
  | some ⟨_, _, _, .committed _⟩ => true
  | some ⟨_, _, _, .closed⟩ => true
  | _ => false

/-- **The five shapes of a signing query of a signer of the kind of G2b**, from the state `x`
to the state `y`, with `ans` saying whether a query that draws was answered: refused; an
attempt started; a session closed by a `next` beyond the last attempt; the commitments
revealed; a public operation of the scheme run. -/
def StepShape (q : SignQuery S) (x : G2St H) (ans : Bool) (y : G2St H) : Prop :=
  (y = x ∧ ans = false ∧
    (∀ sid, q = .next sid → (x.st.key.isSome && isCommitted (x.st.sess sid)) = false) ∧
    (∀ sid cmt, q = .round2 sid cmt →
      (x.st.key.isSome && isCommitted (x.st.sess sid) && (x.kept sid).isSome) = false)) ∨
  (∃ (k : SimKey S) (r1 : Round1State S) (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w))
      (v : Option (SimSess S)), q.startsAttempt = true ∧ ans = true ∧ x.st.key = some k ∧
      isCommitted v = true ∧ (isStartQ q = true → x.st.sess (qsid q) = none) ∧
      y = ({ x with
        kept := Function.update x.kept (qsid q) (some r1)
        pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
        bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess (qsid q) v) ∨
  (∃ (sid : B32) (ss : SimSess S) (k : SimKey S), q = .next sid ∧ ans = false ∧
      x.st.key = some k ∧ x.st.sess sid = some ss ∧
      y = x.setSess sid (some { ss with phase := .closed })) ∨
  (∃ (k : SimKey S) (r1 : Round1State S) (v : Option (SimSess S)),
      (∃ sid cmt, q = .round2 sid cmt) ∧ x.st.key = some k ∧
      isCommitted (x.st.sess (qsid q)) = true ∧ x.kept (qsid q) = some r1 ∧
      isCommitted v = false ∧
      y = (writeKept H (H.cmtIn k.tr k.h r1.w) x).setSess (qsid q) v) ∨
  (∃ (r : G2St H) (v : Option (SimSess S)), q.startsAttempt = false ∧
      (∀ sid cmt, q ≠ .round2 sid cmt) ∧ BaseRel x r ∧ isCommitted v = false ∧
      isCommitted (x.st.sess (qsid q)) = false ∧ isIdle (x.st.sess (qsid q)) = false ∧
      y = r.setSess (qsid q) v)

/-- Every shape keeps a raised flag raised. -/
theorem StepShape.mono {q : SignQuery S} {x y : G2St H} {ans : Bool} (h : StepShape q x ans y)
    (hx : x.bad = true) : y.bad = true := by
  rcases h with ⟨rfl, -, -, -⟩ | ⟨k, r1, u, v, -, -, -, -, -, rfl⟩ | ⟨sid, ss, k, -, -, -, -, rfl⟩ |
    ⟨k, r1, v, -, -, -, -, -, rfl⟩ | ⟨r, v, -, -, hr, -, -, -, rfl⟩
  · exact hx
  · change (x.bad || _) = true
    rw [hx]
    rfl
  · exact hx
  · exact (writeKept_frame H _ x).2.2.1.trans hx
  · exact hr.2.2.2.2.2.1 hx

variable (H)

/-- **A signing query of a signer of the kind of G2b has one of the five shapes.** -/
theorem signW_cases (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : ∀ k sid x, ∀ r ∈ support (op k sid x), ∃ (r1 : Round1State S)
      (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w)), r1.cmt = r.1 ∧
        r.2 = { x with
          kept := Function.update x.kept sid (some r1)
          pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
          bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome })
    (p : S.Piece) (q : SignQuery S) (x : G2St H) (r : (signSpec S).Range q × G2St H)
    (hr : r ∈ support (signWith (baseOf H (hash2 H false)) op (revealKept H) p q x)) :
    StepShape q x (accepted q r.1) r.2 := by
  cases q with
  | start sid msg ctx =>
    by_cases hc : ∃ k, x.st.key = some k ∧ x.st.sess sid = none
    · obtain ⟨k, hk, hs⟩ := hc
      rw [signWith_start_some _ _ _ p sid msg ctx x k hk hs] at hr
      obtain ⟨r0, hr0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      have hr := mem_pure_eq hr
      obtain ⟨r1, u, e1, e2⟩ := hop k sid x r0 hr0
      refine Or.inr (Or.inl ⟨k, r1, u, some ⟨msg, ctx, 1, .committed r0.1⟩, rfl, ?_, hk, rfl,
        fun _ => hs, ?_⟩)
      · rw [hr]
        rfl
      · rw [hr]
        exact congrArg (fun y : G2St H => y.setSess sid _) e2
    · rw [signWith_start_none _ _ _ p sid msg ctx x hc] at hr
      have hr := mem_pure_eq hr
      rw [hr]
      exact Or.inl ⟨rfl, rfl, (fun _ h => by cases h), fun _ _ h => by cases h⟩
  | next sid =>
    by_cases hc : ∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss
    · obtain ⟨k, ss, hk, hs⟩ := hc
      by_cases hlt : ss.attempt < S.maxAttempts
      · rw [signWith_next_some _ _ _ p sid x k ss hk hs hlt] at hr
        obtain ⟨r0, hr0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
        have hr := mem_pure_eq hr
        obtain ⟨r1, u, e1, e2⟩ := hop k sid x r0 hr0
        refine Or.inr (Or.inl ⟨k, r1, u,
          some { ss with attempt := ss.attempt + 1, phase := .committed r0.1 }, rfl, ?_, hk, rfl,
          fun h => absurd h Bool.false_ne_true, ?_⟩)
        · rw [hr]
          rfl
        · rw [hr]
          exact congrArg (fun y : G2St H => y.setSess sid _) e2
      · rw [signWith_next_last _ _ _ p sid x k ss hk hs hlt] at hr
        have hr := mem_pure_eq hr
        rw [hr]
        exact Or.inr (Or.inr (Or.inl ⟨sid, ss, k, rfl, rfl, hk, hs, rfl⟩))
    · rw [signWith_next_none _ _ _ p sid x hc] at hr
      have hr := mem_pure_eq hr
      rw [hr]
      refine Or.inl ⟨rfl, rfl, fun sid' h => ?_, fun _ _ h => by cases h⟩
      cases h
      rcases hk : x.st.key with _ | k
      · rfl
      · rcases hs : x.st.sess sid with _ | ss
        · rfl
        · exact absurd ⟨k, ss, hk, hs⟩ hc
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n c, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
    · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
      rw [signWith_round2_some _ _ _ p sid cmt x k msg ctx n c hk hs] at hr
      obtain ⟨r0, hr0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      unfold revealKept at hr0
      split at hr0
      · rename_i r1 hkp
        have hr0 := mem_pure_eq hr0
        rw [hr0] at hr
        have hr := mem_pure_eq hr
        rw [hr]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r1, _, ⟨sid, cmt, rfl⟩, hk,
          by change isCommitted (x.st.sess sid) = true; rw [hs]; rfl, hkp, rfl, rfl⟩)))
      · rename_i hkn
        have hr0 := mem_pure_eq hr0
        rw [hr0] at hr
        have hr := mem_pure_eq hr
        rw [hr]
        refine Or.inl ⟨rfl, rfl, (fun _ h => by cases h), fun sid' cmt' h => ?_⟩
        cases h
        rw [hkn]
        exact Bool.and_false _
    · rw [signWith_round2_none _ _ _ p sid cmt x hc] at hr
      have hr := mem_pure_eq hr
      rw [hr]
      refine Or.inl ⟨rfl, rfl, (fun _ h => by cases h), fun sid' cmt' h => ?_⟩
      cases h
      rcases hk : x.st.key with _ | k
      · rfl
      · rcases hs : x.st.sess sid with _ | ⟨msg, ctx, n, c | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _⟩
        · rfl
        · exact absurd ⟨k, msg, ctx, n, c, hk, hs⟩ hc
        · rfl
        · rfl
        · rfl
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
      rw [signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 hk hs hkp] at hr
      obtain ⟨r0, hr0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      have hr := mem_pure_eq hr
      rw [hr]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r0.2, _, rfl, (fun _ _ h => by cases h),
        base2_run_rel H _ x r0 hr0, ?_, by change isCommitted (x.st.sess sid) = false; rw [hs]; rfl,
        by change isIdle (x.st.sess sid) = false; rw [hs]; rfl, rfl⟩)))
      rcases r0 with ⟨_ | zs, y⟩ <;> rfl
    · rw [signWith_round3_none _ _ _ p sid w x hc] at hr
      have hr := mem_pure_eq hr
      rw [hr]
      exact Or.inl ⟨rfl, rfl, (fun _ h => by cases h), fun _ _ h => by cases h⟩
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn hk hs] at hr
      obtain ⟨r0, hr0, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      have hr := mem_pure_eq hr
      rw [hr]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r0.2, _, rfl, (fun _ _ h => by cases h),
        base2_run_rel H _ x r0 hr0, rfl,
        by change isCommitted (x.st.sess sid) = false; rw [hs]; rfl,
        by change isIdle (x.st.sess sid) = false; rw [hs]; rfl, rfl⟩)))
    · rw [signWith_finish_none _ _ _ p sid zz x hc] at hr
      have hr := mem_pure_eq hr
      rw [hr]
      exact Or.inl ⟨rfl, rfl, (fun _ h => by cases h), fun _ _ h => by cases h⟩

/-- **A query of the adversary against the handler with the attempts counted**, written out:
the record, the state after, and what is beside the state. A sampling or hash query leaves a
later state with only hash queries between; a signing query has one of the five shapes. -/
theorem implX_cases (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) :
    w.2.2 = auxUpd t s.1.2 w.1 w.2.1.2 s.2 ∧
      match t with
      | .inl _ => BaseRel s.1.2 w.2.1.2
      | .inr q => StepShape q s.1.2 (accepted q w.1) w.2.1.2 := by
  change w ∈ support ((fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
    (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
      (simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1) at hw
  rw [support_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  refine ⟨rfl, ?_⟩
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact base2_rel H t s.1.2 c hc
  · rw [sim2_run_inr, support_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨r, hr, rfl⟩ := keepBad_mem _ s.1.2 c hc
    have hsh := signW_cases H (op s.2) (hop s.2) p q s.1.2 r hr
    change StepShape q s.1.2 (accepted q r.1) ({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H)
    rw [keepFlag_eq s.1.2 r.2 hsh.mono]
    exact hsh

/-! ## The invariant: an answer kept has an attempt, a raised flag has a mark -/

variable {H}

/-- **The invariant of the game with its attempts counted**: an answer is kept only at the
input of an attempt that was started, and the flag is raised only if the mark of an attempt
that was started is set. -/
def InvM (x : G2St H) (a : G2Aux H) : Prop :=
  (∀ t, (x.pend t).isSome = true → ∃ i, i < a.n ∧ a.inp i = some t) ∧
    (x.bad = true → ∃ i, i < a.n ∧ a.mark i = true)

/-- The invariant passes to what is beside the state with the same attempts and no mark
taken away. -/
theorem InvM.mono_aux {x : G2St H} {a a' : G2Aux H} (h : InvM x a) (hn : a'.n = a.n)
    (hi : a'.inp = a.inp) (hm : ∀ i, a.mark i = true → a'.mark i = true) : InvM x a' := by
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · obtain ⟨i, h1, h2⟩ := h.1 t ht
    exact ⟨i, by rw [hn]; exact h1, by rw [hi]; exact h2⟩
  · obtain ⟨i, h1, h2⟩ := h.2 hb
    exact ⟨i, by rw [hn]; exact h1, hm i h2⟩

/-- An attempt that is left changes the number of attempts left and nothing else. -/
theorem leave_frame (a : G2Aux H) (x : G2St H) (sid : B32) :
    (a.leave x sid).n = a.n ∧ (a.leave x sid).inp = a.inp ∧ (a.leave x sid).mark = a.mark ∧
      (a.leave x sid).att = a.att := by
  unfold G2Aux.leave
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem InvM.leave {x : G2St H} {a : G2Aux H} (h : InvM x a) (y : G2St H) (sid : B32) :
    InvM x (a.leave y sid) :=
  h.mono_aux (leave_frame a y sid).1 (leave_frame a y sid).2.1
    (fun i hi => by rw [(leave_frame a y sid).2.2.1]; exact hi)

/-- The invariant after a step that asks the hash functions. -/
theorem InvM.hit {x y : G2St H} {a : G2Aux H} (h : InvM x a) (hr : BaseRel x y) :
    InvM y (a.hit x y) := by
  obtain ⟨b1, -, -, -, -, -, b7⟩ := hr
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · rw [b1] at ht
    exact h.1 t ht
  · rcases b7 hb with hx | ⟨t, t1, t2, t3⟩
    · obtain ⟨i, h1, h2⟩ := h.2 hx
      exact ⟨i, h1, by change (a.mark i || _) = true; rw [h2]; rfl⟩
    · obtain ⟨i, h1, h2⟩ := h.1 t t2
      refine ⟨i, h1, ?_⟩
      change (a.mark i || hitAt x y (a.inp i)) = true
      rw [h2]
      change (a.mark i || ((x.st.tab t).isNone && (x.pend t).isSome && (y.st.tab t).isSome)) = true
      rw [t1, t2, t3]
      cases a.mark i <;> rfl

/-- Whether an input was met does not read the sessions of the later state. -/
theorem hit_setSess (a : G2Aux H) (x r : G2St H) (sid : B32) (v : Option (SimSess S)) :
    a.hit x (r.setSess sid v) = a.hit x r := by
  have e : hitAt x (r.setSess sid v) = hitAt x r := by
    funext o
    cases o <;> rfl
  unfold G2Aux.hit
  rw [e]

/-- The input that a session keeps, where the signer was told a key and the session keeps
what the party holds after round 1. -/
theorem inpOf_eq (x y : G2St H) (k : SimKey S) (sid : B32) (r1 : Round1State S)
    (hk : x.st.key = some k) (hy : y.kept sid = some r1) :
    inpOf x y sid = some (H.cmtIn k.tr k.h r1.w) := by
  unfold inpOf
  rw [hk, hy]

/-- The invariant after an attempt has started. -/
theorem InvM.opened {x : G2St H} {a a' : G2Aux H} (h : InvM x a) (hn : a'.n = a.n)
    (hi : a'.inp = a.inp) (hm : a'.mark = a.mark) (k : SimKey S) (hk : x.st.key = some k)
    (sid : B32) (r1 : Round1State S) (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w))
    (v : Option (SimSess S)) :
    InvM (({ x with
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
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · change ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) t).isSome = true at ht
    change ∃ i, i < a'.n + 1 ∧ Function.update a'.inp a'.n (inpOf x _ sid) i = some t
    rcases eq_or_ne t (H.cmtIn k.tr k.h r1.w) with rfl | hne
    · exact ⟨a'.n, Nat.lt_succ_self _, by rw [Function.update_self, he]⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hne] at ht
      obtain ⟨i, h1, h2⟩ := h.1 t ht
      rw [← hn] at h1
      exact ⟨i, Nat.lt_succ_of_lt h1,
        by rw [Function.update_of_ne (Nat.ne_of_lt h1), hi]; exact h2⟩
  · change (x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome) = true at hb
    change ∃ i, i < a'.n + 1 ∧ Function.update a'.mark a'.n (heldAt x (inpOf x _ sid)) i = true
    rcases Bool.eq_false_or_eq_true x.bad with hxb | hxb
    swap
    · rw [hxb, Bool.false_or] at hb
      exact ⟨a'.n, Nat.lt_succ_self _, by rw [Function.update_self, he]; exact hb⟩
    · obtain ⟨i, h1, h2⟩ := h.2 hxb
      rw [← hn] at h1
      exact ⟨i, Nat.lt_succ_of_lt h1,
        by rw [Function.update_of_ne (Nat.ne_of_lt h1), hm]; exact h2⟩

/-- **A signing query keeps the invariant.** -/
theorem InvM.sign {q : SignQuery S} {x y : G2St H} {ans : Bool} {a : G2Aux H} (h : InvM x a)
    (hsh : StepShape q x ans y) : InvM y (auxSign q x ans y a) := by
  rcases hsh with ⟨rfl, rfl, -, -⟩ | ⟨k, r1, u, v, hq, rfl, hk, -, -, rfl⟩ |
    ⟨sid, ss, k, rfl, rfl, -, -, rfl⟩ | ⟨k, r1, v, ⟨sid, cmt, rfl⟩, -, -, -, -, rfl⟩ |
    ⟨r, v, hq, hn2, hr, -, -, -, rfl⟩
  · cases q with
    | start sid msg ctx => exact h
    | next sid => exact h.leave _ _
    | round2 sid cmt => exact h
    | round3 sid w => exact h.hit (BaseRel.refl _)
    | finish sid z => exact h.hit (BaseRel.refl _)
  · cases q with
    | start sid msg ctx => exact h.opened rfl rfl rfl k hk sid r1 u v
    | next sid =>
      exact h.opened (leave_frame a x sid).1 (leave_frame a x sid).2.1 (leave_frame a x sid).2.2.1
        k hk sid r1 u v
    | round2 sid cmt => cases hq
    | round3 sid w => cases hq
    | finish sid z => cases hq
  · exact h.leave _ _
  · obtain ⟨e1, -, e3, -, -⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) x
    refine ⟨fun t ht => h.1 t ?_, fun hb => h.2 ?_⟩
    · change ((writeKept H (H.cmtIn k.tr k.h r1.w) x).pend t).isSome = true at ht
      rwa [e1] at ht
    · change (writeKept H (H.cmtIn k.tr k.h r1.w) x).bad = true at hb
      rwa [e3] at hb
  · cases q with
    | start sid msg ctx => cases hq
    | next sid => cases hq
    | round2 sid cmt => exact absurd rfl (hn2 sid cmt)
    | round3 sid w =>
      change InvM (r.setSess sid v) (a.hit x (r.setSess sid v))
      rw [hit_setSess]
      have h' := h.hit hr
      exact h'
    | finish sid z =>
      change InvM (r.setSess sid v) (a.hit x (r.setSess sid v))
      rw [hit_setSess]
      have h' := h.hit hr
      exact h'

variable (H)

/-- **Every query of the adversary keeps the invariant.** -/
theorem implX_inv (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : InvM s.1.2 s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : InvM w.2.1.2 w.2.2 := by
  obtain ⟨ha, hsh⟩ := implX_cases H op hop p t s w hw
  rw [ha]
  rcases t with t | q
  · exact hs.hit hsh
  · exact hs.sign hsh

/-- What a game with its attempts counted is made of: the first stage, the second stage
against the handler, the verification, and the marks brought up to date. -/
theorem gameX_mem (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (A : IdealAdversary S) (z : Bool × G2St H × G2Aux H) (hz : z ∈ support (gameX H op A)) :
    ∃ (rho : B32) (z1 : ((Party → S.Rk) × A.St) × G2St H) (piece : S.Piece) (k : SimKey S)
      (st : A.St) (th : S.Rk) (pk : S.PK)
      (y : (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H)) (v : Bool × G2St H),
      z1 ∈ support ((simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H)) ∧
      y ∈ support ((simulateQ (implX H op piece) (A.main st th pk)).run
        ((⟨[], []⟩, z1.2.setKey k), G2Aux.init H)) ∧
      v ∈ support ((simulateQ (baseOf H (hash2 H false))
        (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2) ∧
      z.2 = (v.2, y.2.2.hit y.2.1.2 v.2) := by
  unfold gameX at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  exact ⟨rho, z1, piece, _, _, _, _, y, v, hz1, hy, hv, by rw [hz]⟩

/-- The second stage keeps the invariant. -/
theorem implX_run_inv (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : InvM s.1.2 s.2)
    (z : α × ((SimTrack S × G2St H) × G2Aux H))
    (hz : z ∈ support ((simulateQ (implX H op p) oa).run s)) : InvM z.2.1.2 z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (implX H op p) (fun y => InvM y.1.2 y.2) (fun t s hs w hw => implX_inv H op hop p t s hs w hw)
    oa hs z hz

/-- After the first stage no answer is kept and the flag is down, so the invariant holds
with no attempt started. -/
theorem InvM.start (z : G2St H) (hb : BaseRel (G2St.init H) z) (k : SimKey S) :
    InvM (z.setKey k) (G2Aux.init H) := by
  refine ⟨fun t ht => ?_, fun hbad => ?_⟩
  · change (z.pend t).isSome = true at ht
    rw [hb.1] at ht
    exact absurd ht Bool.false_ne_true
  · rcases hb.2.2.2.2.2.2 hbad with h | ⟨t, -, t2, -⟩
    · exact absurd h Bool.false_ne_true
    · exact absurd t2 Bool.false_ne_true

/-- **The last state of a game with its attempts counted has the invariant**: the flag is
raised only if the mark of an attempt that was started is set. -/
theorem gameX_inv (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (hop : OpSpec H op) (A : IdealAdversary S) (z : Bool × G2St H × G2Aux H)
    (hz : z ∈ support (gameX H op A)) : InvM z.2.1 z.2.2 := by
  obtain ⟨rho, z1, piece, k, st, th, pk, y, v, h1, h2, h3, e⟩ := gameX_mem H op A z hz
  rw [e]
  exact (implX_run_inv H op hop piece _ _
    (InvM.start H z1.2 (base2_run_rel H _ _ z1 h1) k) y h2).hit (base2_run_rel H _ _ v h3)

/-! ## The number of attempts -/

variable {H}

/-- A signing query raises the number of attempts by at most one, and only if it starts
one. -/
theorem auxSign_n_le (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) :
    (auxSign q x ans y a).n ≤ a.n + (if q.startsAttempt = true then 1 else 0) := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · exact Nat.le_add_right _ _
    · exact le_refl _
  | next sid =>
    cases ans
    · change (a.leave x sid).n ≤ a.n + 1
      rw [(leave_frame a x sid).1]
      exact Nat.le_succ _
    · change (a.leave x sid).n + 1 ≤ a.n + 1
      rw [(leave_frame a x sid).1]
  | round2 sid cmt => exact Nat.le_add_right _ _
  | round3 sid w => exact Nat.le_add_right _ _
  | finish sid z => exact Nat.le_add_right _ _

variable (H)

/-- A query of the adversary raises the number of attempts by at most one, and only if it
starts one. -/
theorem implX_n_le (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) :
    w.2.2.n ≤ s.2.n + (if isIdealAttemptStart S t = true then 1 else 0) +
      (if isIdealAttemptStart S t = true then 0 else 0) := by
  change w ∈ support ((fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
    (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
      (simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1) at hw
  rw [support_map] at hw
  obtain ⟨b, -, rfl⟩ := hw
  rcases t with t | q
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · have h := auxSign_n_le q s.1.2 b.2.2 (accepted q b.1) s.2
    have e : isIdealAttemptStart S (Sum.inr q) = q.startsAttempt := rfl
    rw [e]
    change (auxSign q s.1.2 (accepted q b.1) b.2.2 s.2).n ≤ _
    split at h <;> rename_i hq <;> simp only [hq, ↓reduceIte] <;> omega

/-- **An adversary that starts at most `qS` attempts leaves at most `qS` attempts
numbered.** -/
theorem gameX_n_le (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) (z : Bool × G2St H × G2Aux H)
    (hz : z ∈ support (gameX H op A)) : z.2.2.n ≤ qS := by
  obtain ⟨rho, z1, piece, k, st, th, pk, y, v, -, h2, -, e⟩ := gameX_mem H op A z hz
  rw [e]
  have h := run_count (implX H op piece) (fun s => s.2.n)
    (fun t => isIdealAttemptStart S t = true) (fun t => isIdealAttemptStart S t = true) 0
    (fun t s w hw => implX_n_le H op piece t s w hw) _ (hA.1 st th pk) (hA.1 st th pk) _ y h2
  change y.2.2.n ≤ qS
  change y.2.2.n ≤ 0 + qS + 0 * qS at h
  omega

/-! ## The game seen without what is beside the state -/

/-- **A game with its attempts counted, seen without what is beside the state, is the game
on the state `G2St`**, when the first message does not read what is beside the state. -/
theorem gameX_proj (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (A : IdealAdversary S) :
    (fun z : Bool × G2St H × G2Aux H => (z.1, z.2.1)) <$> gameX H (fun _ => op) A =
      game2 (hash2 H false) op (revealKept H) A := by
  unfold gameX
  rw [game2_eq]
  unfold tail2
  rw [map_bind]
  refine bind_congr fun rho => ?_
  rw [map_bind]
  refine bind_congr fun z => ?_
  rw [map_bind]
  refine bind_congr fun piece => ?_
  have hrun := simulateQ_run_map_state (implX H (fun _ => op) piece)
    (simRunImpl (sim2 (hash2 H false) op (revealKept H) piece)) Prod.fst
    (fun t s => by
      change (fun w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H) =>
        (w.1, w.2.1)) <$> ((fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
          (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
        (simRunImpl (sim2 (hash2 H false) op (revealKept H) piece) t).run s.1) = _
      rw [Functor.map_map]
      exact id_map _)
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H)
  rw [map_bind]
  dsimp only at hrun
  rw [← hrun, bind_map_left]
  refine bind_congr fun y => ?_
  rw [map_bind]
  refine bind_congr fun v => ?_
  rw [map_pure]

/-- **The game G2b with its attempts counted, seen without what is beside the state, is the
game G2b** (`Sim/Plan.md`, G2, (d1)). -/
theorem g2m_proj (A : IdealAdversary S) :
    (fun z : Bool × G2St H × G2Aux H => (z.1, z.2.1)) <$> g2mRun H A = g2bRun H A :=
  gameX_proj H (openCmt H false) A

/-! ## The union bound over the attempts -/

/-- An event that holds at one of the numbers below `n` is at most as likely as the sum of
the events at those numbers. -/
theorem prEvent_exists_lt_le {α : Type} (m : ProbComp α) (P : ℕ → α → Prop) (n : ℕ) :
    Pr{let z ← m}[∃ i, i < n ∧ P i z] ≤ ∑ i ∈ Finset.range n, Pr{let z ← m}[P i z] := by
  induction n with
  | zero =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz => ?_) zero_le
    obtain ⟨i, hi, -⟩ := hz
    exact Nat.not_lt_zero i hi
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans (prEvent_mono_of_support m _ (fun z => (∃ i, i < n ∧ P i z) ∨ P n z)
      fun z _ hz => ?_) (le_trans (prEvent_or_le m _ _) (add_le_add ih le_rfl))
    obtain ⟨i, hi, hP⟩ := hz
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Or.inl ⟨i, h, hP⟩
    · exact Or.inr hP

/-- **The flag of G2b is raised only where a mark is set, so with probability at most the sum
of the probabilities of the marks** (`Sim/Plan.md`, G2, (d1)). For an adversary that starts at
most `qS` attempts: the probability that the flag of G2b is raised is at most the sum, over
the attempt numbers below `qS`, of the probability that the mark of that number is set in the
game with the attempts counted. No hypothesis on the scheme. -/
theorem g2b_flag_le_marks (A : IdealAdversary S) {qS qRO : ℕ} (hA : A.Bounded qS qRO) :
    Pr{let z ← g2bRun H A}[z.2.bad = true] ≤
      ∑ j ∈ Finset.range qS, Pr{let z ← g2mRun H A}[z.2.2.mark j = true] := by
  have e : Pr{let z ← g2bRun H A}[z.2.bad = true] =
      Pr{let z ← g2mRun H A}[z.2.1.bad = true] := by
    rw [← g2m_proj H A, prEvent_map]
  have h1 : Pr{let z ← g2mRun H A}[z.2.1.bad = true] ≤
      Pr{let z ← g2mRun H A}[∃ i, i < qS ∧ z.2.2.mark i = true] :=
    prEvent_mono_of_support (g2mRun H A) (fun z => z.2.1.bad = true)
      (fun z => ∃ i, i < qS ∧ z.2.2.mark i = true) fun z hz hb => by
        have hz' : z ∈ support (gameX H (fun _ => openCmt H false) A) := hz
        obtain ⟨i, hi, hm⟩ :=
          (gameX_inv H (fun _ => openCmt H false) (opSpec_openCmt H) A z hz').2 hb
        exact ⟨i, lt_of_lt_of_le hi (gameX_n_le H (fun _ => openCmt H false) A hA z hz'), hm⟩
  rw [e]
  exact h1.trans (prEvent_exists_lt_le (g2mRun H A) (fun i z => z.2.2.mark i = true) qS)

end Group101Proof
