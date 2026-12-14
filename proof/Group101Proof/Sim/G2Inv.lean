import Group101Proof.Sim.G2Count

/-!
# The invariant of the game G2b while its flag is down

`Sim/Plan.md`, section 5, game G2, point (a), and section 8, goal 5. In the game G2b an
attempt waits from its `start` or `next` query to its `round2` query. This file proves that,
in every state the game reaches with its flag down:

* the table holds the input of no attempt that waits;
* an answer is kept for each attempt that waits, at the input of its commitments;
* two attempts that wait have two inputs.

`InvB` is that property of a state. `InvB.frame`, `InvB.setSess`, `InvB.opened`,
`InvB.reveal` say what keeps it; `hash2_inv`, `base2_run_inv`, `signB_inv`, `simB_inv`,
`simB_run_inv` that every step of the game keeps it; `g2b_inv` that the last state of the game
has it. `revealKept_of_inv` is the consequence the plan asked for: from a state with the flag
down the write of G2b at `round2` is a write, at an input the table does not hold.

No hypothesis is used, and no law of `HashShape`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- A session that waits for its `round2`, written out. -/
theorem isCommitted_iff (v : Option (SimSess S)) :
    isCommitted v = true ↔ ∃ msg ctx n c, v = some ⟨msg, ctx, n, .committed c⟩ := by
  constructor
  · intro h
    rcases v with _ | ⟨msg, ctx, n, c | ⟨cm, fd, own, z⟩ | ⟨w, z⟩ | _⟩
    · cases h
    · exact ⟨msg, ctx, n, c, rfl⟩
    · cases h
    · cases h
    · cases h
  · rintro ⟨msg, ctx, n, c, rfl⟩
    rfl

/-- **The invariant of G2b while the flag is down.** For the key the signer was told: every
session that waits for its `round2` keeps what the party holds after round 1, with the first
message it sent; the table does not hold the input of its commitments; an answer is kept at
that input; and two sessions that wait have two inputs. -/
def InvB (x : G2St H) : Prop :=
  x.bad = false → ∀ k, x.st.key = some k →
    (∀ sid msg ctx n c, x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ →
      ∃ r1, x.kept sid = some r1 ∧ r1.cmt = c ∧ x.st.tab (H.cmtIn k.tr k.h r1.w) = none ∧
        (x.pend (H.cmtIn k.tr k.h r1.w)).isSome = true) ∧
    (∀ sid sid' r1 r1', isCommitted (x.st.sess sid) = true →
      isCommitted (x.st.sess sid') = true → x.kept sid = some r1 → x.kept sid' = some r1' →
      H.cmtIn k.tr k.h r1.w = H.cmtIn k.tr k.h r1'.w → sid = sid')

/-- A state with the flag raised has the invariant: it says nothing of such a state. -/
theorem InvB.of_bad {x : G2St H} (h : x.bad = true) : InvB x := fun hb => by
  rw [h] at hb
  cases hb

/-- A state with no session has the invariant. -/
theorem InvB.of_no_sess {x : G2St H} (h : x.st.sess = fun _ => none) : InvB x := by
  intro _ k _
  refine ⟨fun sid msg ctx n c hs => ?_, fun sid sid' r1 r1' hc _ _ _ _ => ?_⟩
  · rw [h] at hs
    cases hs
  · rw [h] at hc
    cases hc

/-- **What keeps the invariant when the sessions stay**: the key, what is kept of round 1 and
the answers kept stay, and the table gains no input at which an answer is kept. -/
theorem InvB.frame {x y : G2St H} (hx : InvB x) (hb : y.bad = false → x.bad = false)
    (hs : y.st.sess = x.st.sess) (hk : y.st.key = x.st.key) (hkept : y.kept = x.kept)
    (hp : y.pend = x.pend)
    (ht : ∀ t, x.st.tab t = none → (x.pend t).isSome = true → y.st.tab t = none) : InvB y := by
  intro hyb k hkk
  rw [hk] at hkk
  obtain ⟨h1, h2⟩ := hx (hb hyb) k hkk
  rw [hs, hkept, hp]
  refine ⟨fun sid msg ctx n c hsess => ?_, h2⟩
  obtain ⟨r1, e1, e2, e3, e4⟩ := h1 sid msg ctx n c hsess
  exact ⟨r1, e1, e2, ht _ e3 e4, e4⟩

/-- **A session set to a phase that does not wait keeps the invariant.** -/
theorem InvB.setSess {x : G2St H} (hx : InvB x) (sid : B32) (v : Option (SimSess S))
    (hv : isCommitted v = false) : InvB (x.setSess sid v) := by
  intro hb k hk
  obtain ⟨h1, h2⟩ := hx hb k hk
  have hne : ∀ s, isCommitted ((x.setSess sid v).st.sess s) = true →
      (x.setSess sid v).st.sess s = x.st.sess s := fun s hs => by
    change isCommitted (Function.update x.st.sess sid v s) = true at hs
    change Function.update x.st.sess sid v s = _
    rcases eq_or_ne s sid with rfl | hn
    · rw [Function.update_self, hv] at hs
      cases hs
    · rw [Function.update_of_ne hn]
  refine ⟨fun s msg ctx n c hs => ?_, fun s s' r1 r1' a b c d e => ?_⟩
  · have hc : isCommitted ((x.setSess sid v).st.sess s) = true := by rw [hs]; rfl
    rw [hne s hc] at hs
    exact h1 s msg ctx n c hs
  · rw [hne s a] at a
    rw [hne s' b] at b
    exact h2 s s' r1 r1' a b c d e

/-- Where the table as the honest signer sees it holds no answer, neither the table nor the
answers kept hold one. -/
theorem tabL_none {x : G2St H} {t : S.ιRO} (h : (tabL x t).isSome = false) :
    x.st.tab t = none ∧ x.pend t = none := by
  rw [tabL_eq] at h
  rcases hc : x.st.tab t with _ | u
  · rw [joinT_none _ _ _ hc] at h
    exact ⟨rfl, Option.not_isSome_iff_eq_none.mp (by rw [h]; exact Bool.false_ne_true)⟩
  · rw [joinT_some _ _ _ u hc] at h
    cases h

/-- **The first message of an attempt keeps the invariant**: what is kept of round 1 is set,
an answer is kept at the input of its commitments, the flag is raised when the table or the
answers kept held that input, and the session waits with the first message sent. -/
theorem InvB.opened {x : G2St H} (hx : InvB x) (k : SimKey S) (hk : x.st.key = some k)
    (sid : B32) (r1 : Round1State S) (u : S.roSpec.Range (H.cmtIn k.tr k.h r1.w))
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) :
    InvB (({ x with
      kept := Function.update x.kept sid (some r1)
      pend := x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u
      bad := x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome } : G2St H).setSess sid
        (some ⟨msg, ctx, n, .committed r1.cmt⟩)) := by
  intro hb k' hk'
  change (x.bad || (tabL x (H.cmtIn k.tr k.h r1.w)).isSome) = false at hb
  change x.st.key = some k' at hk'
  rw [hk] at hk'
  cases hk'
  obtain ⟨hxb, hfree⟩ := Bool.or_eq_false_iff.mp hb
  obtain ⟨ht0, hp0⟩ := tabL_none hfree
  obtain ⟨h1, h2⟩ := hx hxb k hk
  -- an older session that waits has another input
  have hold : ∀ s, s ≠ sid → isCommitted (x.st.sess s) = true → ∀ r1', x.kept s = some r1' →
      H.cmtIn k.tr k.h r1'.w ≠ H.cmtIn k.tr k.h r1.w := fun s _ hc r1' hkp he => by
    obtain ⟨msg', ctx', n', c', hs'⟩ := (isCommitted_iff _).mp hc
    obtain ⟨r1'', e1, -, -, e4⟩ := h1 s msg' ctx' n' c' hs'
    rw [hkp] at e1
    cases e1
    rw [he, hp0] at e4
    cases e4
  refine ⟨fun s msg' ctx' n' c' hs => ?_, fun s s' a b ha hb' hka hkb he => ?_⟩
  · change Function.update x.st.sess sid _ s = _ at hs
    change ∃ r, Function.update x.kept sid (some r1) s = some r ∧ r.cmt = c' ∧
      x.st.tab (H.cmtIn k.tr k.h r.w) = none ∧
      ((x.pend.cacheQuery (H.cmtIn k.tr k.h r1.w) u) (H.cmtIn k.tr k.h r.w)).isSome = true
    rcases eq_or_ne s sid with rfl | hn
    · rw [Function.update_self] at hs
      cases hs
      exact ⟨r1, Function.update_self _ _ _, rfl, ht0, by rw [QueryCache.cacheQuery_self]; rfl⟩
    · rw [Function.update_of_ne hn] at hs
      obtain ⟨r1', e1, e2, e3, e4⟩ := h1 s msg' ctx' n' c' hs
      have hc : isCommitted (x.st.sess s) = true := by rw [hs]; rfl
      exact ⟨r1', by rw [Function.update_of_ne hn]; exact e1, e2, e3,
        by rw [QueryCache.cacheQuery_of_ne _ _ (hold s hn hc r1' e1)]; exact e4⟩
  · change isCommitted (Function.update x.st.sess sid _ s) = true at ha
    change isCommitted (Function.update x.st.sess sid _ s') = true at hb'
    change Function.update x.kept sid (some r1) s = some a at hka
    change Function.update x.kept sid (some r1) s' = some b at hkb
    rcases eq_or_ne s sid with rfl | hn
    · rcases eq_or_ne s' s with rfl | hn'
      · rfl
      · rw [Function.update_self] at hka
        cases hka
        rw [Function.update_of_ne hn'] at hb' hkb
        exact absurd he.symm (hold s' hn' hb' b hkb)
    · rcases eq_or_ne s' sid with rfl | hn'
      · rw [Function.update_self] at hkb
        cases hkb
        rw [Function.update_of_ne hn] at ha hka
        exact absurd he (hold s hn ha a hka)
      · rw [Function.update_of_ne hn] at ha hka
        rw [Function.update_of_ne hn'] at hb' hkb
        exact h2 s s' a b ha hb' hka hkb he

variable (H) in
/-- What the write of the answer kept does: nothing, or a write of the answer kept at an
input the table does not hold. -/
theorem writeKept_cases (t : S.ιRO) (x : G2St H) :
    writeKept H t x = x ∨ (x.st.tab t = none ∧ ∃ u, x.pend t = some u ∧
      writeKept H t x = { x with st := writeAt H t u x.st }) := by
  unfold writeKept
  split
  · rename_i u h1 h2
    exact Or.inr ⟨h1, u, h2, rfl⟩
  · exact Or.inl rfl

/-- **The reveal of a session that waits keeps the invariant**: the answer kept is written at
the input of its commitments, and the session is set to a phase that does not wait. -/
theorem InvB.reveal {x : G2St H} (hx : InvB x) (k : SimKey S) (hk : x.st.key = some k)
    (sid : B32) (hs : isCommitted (x.st.sess sid) = true) (r1 : Round1State S)
    (hkp : x.kept sid = some r1) (v : Option (SimSess S)) (hv : isCommitted v = false) :
    InvB ((writeKept H (H.cmtIn k.tr k.h r1.w) x).setSess sid v) := by
  rcases writeKept_cases H (H.cmtIn k.tr k.h r1.w) x with e | ⟨-, u, -, e⟩
  · rw [e]
    exact hx.setSess sid v hv
  · rw [e]
    intro hb k' hk'
    change x.bad = false at hb
    change x.st.key = some k' at hk'
    rw [hk] at hk'
    cases hk'
    obtain ⟨h1, h2⟩ := hx hb k hk
    have hne : ∀ s, isCommitted (Function.update x.st.sess sid v s) = true →
        s ≠ sid ∧ Function.update x.st.sess sid v s = x.st.sess s := fun s hc => by
      rcases eq_or_ne s sid with rfl | hn
      · rw [Function.update_self, hv] at hc
        cases hc
      · exact ⟨hn, Function.update_of_ne hn _ _⟩
    refine ⟨fun s msg ctx n c hss => ?_, fun s s' a b ha hb' hka hkb he => ?_⟩
    · change Function.update x.st.sess sid v s = _ at hss
      have hc : isCommitted (Function.update x.st.sess sid v s) = true := by rw [hss]; rfl
      obtain ⟨hn, e'⟩ := hne s hc
      rw [e'] at hss hc
      obtain ⟨r1', e1, e2, e3, e4⟩ := h1 s msg ctx n c hss
      refine ⟨r1', e1, e2, ?_, e4⟩
      change (x.st.tab.cacheQuery (H.cmtIn k.tr k.h r1.w) u) (H.cmtIn k.tr k.h r1'.w) = none
      rw [QueryCache.cacheQuery_of_ne _ _ fun he => hn (h2 s sid r1' r1 hc hs e1 hkp he)]
      exact e3
    · change isCommitted (Function.update x.st.sess sid v s) = true at ha
      change isCommitted (Function.update x.st.sess sid v s') = true at hb'
      rw [(hne s ha).2] at ha
      rw [(hne s' hb').2] at hb'
      exact h2 s s' a b ha hb' hka hkb he

variable (H)

/-- What a hash query of the simulator does to the table: nothing, or an answer cached at an
input the table did not hold. -/
theorem simHash_tab_cases (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) :
    z.2.tab = st.tab ∨ (st.tab t = none ∧ ∃ u, z.2.tab = st.tab.cacheQuery t u) := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Or.inl rfl
  · rename_i hn
    obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Or.inr ⟨hn, u, rfl⟩

/-- **A hash query of G2b keeps the invariant.** -/
theorem hash2_inv (t : S.ιRO) (x : G2St H) (hx : InvB x) (z : S.roSpec.Range t × G2St H)
    (hz : z ∈ support ((hash2 H false t).run x)) : InvB z.2 := by
  rcases hxb : x.bad with _ | _
  swap
  · exact InvB.of_bad (keepBad_mono _ x hxb z hz)
  unfold hash2 at hz
  rw [keepBad_of_not _ x hxb] at hz
  split at hz
  · rw [ite_eq_right Bool.false_ne_true, support_map] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact InvB.of_bad rfl
  · rename_i hneg
    rw [support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    refine hx.frame (fun h => h) (simHash_sess H t x.st r hr) (simHash_key H t x.st r hr) rfl rfl
      fun t' ht' hp' => ?_
    change r.2.tab t' = none
    rcases simHash_tab_cases H t x.st r hr with e | ⟨hn, u, e⟩
    · rw [e]
      exact ht'
    · rw [e, QueryCache.cacheQuery_of_ne _ _ fun he => ?_]
      · exact ht'
      · subst he
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hp'
        exact hneg u' hn hu'

/-- One query on the oracles of G2b keeps the invariant. -/
theorem base2_inv (t : (unifSpec + S.roSpec).Domain) (x : G2St H) (hx : InvB x)
    (z : (unifSpec + S.roSpec).Range t × G2St H)
    (hz : z ∈ support ((baseOf H (hash2 H false) t).run x)) : InvB z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hx
  · exact hash2_inv H t x hx z hz

/-- **A public operation of the scheme on the oracles of G2b keeps the invariant.** -/
theorem base2_run_inv {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H)
    (hx : InvB x) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H (hash2 H false)) oa).run x)) : InvB z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H (hash2 H false)) (fun y => InvB y) (fun t s hs w hw => base2_inv H t s hs w hw)
    oa hx z hz

/-- **The first message of an attempt of G2b, with the session set to wait, keeps the
invariant.** -/
theorem openCmt_inv (k : SimKey S) (sid : B32) (x : G2St H) (hx : InvB x)
    (hk : x.st.key = some k) (r : B32 × G2St H) (hr : r ∈ support (openCmt H false k sid x))
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) :
    InvB (r.2.setSess sid (some ⟨msg, ctx, n, .committed r.1⟩)) := by
  unfold openCmt at hr
  obtain ⟨m, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  unfold openAt at hr
  rw [ite_eq_right Bool.false_ne_true] at hr
  obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  obtain ⟨u, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  rw [hr]
  exact hx.opened k hk sid ⟨m, fun s => S.commit k.rho (m s), c⟩ u msg ctx n

/-- **A signing query of G2b keeps the invariant.** -/
theorem signB_inv (p : S.Piece) (q : SignQuery S) (x : G2St H) (hx : InvB x)
    (a : (signSpec S).Range q × G2St H)
    (ha : a ∈ support (signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H)
      p q x)) : InvB a.2 := by
  cases q with
  | start sid msg ctx =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact openCmt_inv H k sid x hx hk r hr msg ctx 1
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hx
  | next sid =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k ss hk hs
      split at ha
      · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact openCmt_inv H k sid x hx hk r hr ss.msg ss.ctx (ss.attempt + 1)
      · rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact hx.setSess sid _ rfl
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hx
  | round2 sid cmt =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · rename_i k msg ctx n c0 hk hs
      obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      unfold revealKept at hr
      split at hr
      · rename_i r1 hkp
        rw [support_pure, Set.mem_singleton_iff] at hr
        rw [hr] at ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact hx.reveal k hk sid (by rw [hs]; rfl) r1 hkp _ rfl
      · rw [support_pure, Set.mem_singleton_iff] at hr
        rw [hr] at ha
        rw [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact hx
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hx
  | round3 sid w =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      refine (base2_run_inv H _ x hx r hr).setSess sid _ ?_
      rcases r with ⟨_ | zs, y⟩ <;> rfl
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hx
  | finish sid zz =>
    unfold signWith at ha
    dsimp only at ha
    split at ha
    · obtain ⟨r, hr, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
      rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact (base2_run_inv H _ x hx r hr).setSess sid _ rfl
    · rw [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]
      exact hx

/-- **Every query of the adversary against the signer of G2b keeps the invariant.** -/
theorem simB_inv (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (hs : InvB s.2) (w : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hw : w ∈ support ((simRunImpl (simB H p) t).run s)) : InvB w.2.2 := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact base2_inv H t s.2 hs a ha
  · rw [sim2_run_inr, support_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    rcases hxb : s.2.bad with _ | _
    · rw [keepBad_of_not _ s.2 hxb] at hb
      exact signB_inv H p q s.2 hs b hb
    · exact InvB.of_bad (keepBad_mono _ s.2 hxb b hb)

/-- **The second stage against the signer of G2b keeps the invariant.** -/
theorem simB_run_inv (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G2St H) (hs : InvB s.2) (z : α × (SimTrack S × G2St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (simB H p)) oa).run s)) : InvB z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (simB H p)) (fun y => InvB y.2) (fun t s hs w hw => simB_inv H p t s hs w hw)
    oa hs z hz

/-- **The last state of the game G2b has the invariant** (`Sim/Plan.md`, G2, point (a)). -/
theorem g2b_inv (A : IdealAdversary S) (z : Bool × G2St H) (hz : z ∈ support (g2bRun H A)) :
    InvB z.2 := by
  unfold g2bRun at hz
  rw [game2_eq] at hz
  obtain ⟨rho, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  unfold tail2 at hz
  obtain ⟨piece, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v, hv, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  obtain ⟨i1, -, -⟩ := base2_run_inert H false _ _ z1 hz1
  refine base2_run_inv H _ y.2.2 (simB_run_inv H piece _ _ ?_ y hy) v hv
  exact InvB.of_no_sess (i1.trans rfl)

/-- **From a state with the flag down the write of G2b at `round2` is a write**
(`Sim/Plan.md`, G2, point (a)). In a state of the invariant with the flag down, for a session
that waits with the first message `c`: the reveal gives the commitments kept with `c`, and
writes the answer kept at their input, which the table does not hold. -/
theorem revealKept_of_inv (k : SimKey S) (sid : B32) (x : G2St H) (hx : InvB x)
    (hb : x.bad = false) (hk : x.st.key = some k) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (c : B32)
    (hs : x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩) :
    ∃ r1 u, x.kept sid = some r1 ∧ r1.cmt = c ∧ x.st.tab (H.cmtIn k.tr k.h r1.w) = none ∧
      x.pend (H.cmtIn k.tr k.h r1.w) = some u ∧
      revealKept H k sid c x = pure (some (r1.w, c),
        { x with st := writeAt H (H.cmtIn k.tr k.h r1.w) u x.st }) := by
  obtain ⟨r1, e1, e2, e3, e4⟩ := (hx hb k hk).1 sid msg ctx n c hs
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp e4
  refine ⟨r1, u, e1, e2, e3, hu, ?_⟩
  unfold revealKept
  rw [e1]
  dsimp only
  unfold writeKept
  rw [e3, hu, e2]

end Group101Proof
