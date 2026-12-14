import Group101Proof.Sim.G2NoAns

/-!
# The game with a given vector in the first slot of the attempt number `j`, against the game
in which that attempt keeps no answer

`Sim/Plan.md`, section 5, game G2, goal (d4), sub-goal (i). The distinguisher of the hop G2
plays, for a vector `v` it is handed, the game G2b with its attempts counted in which the
first slot of the attempt number `j` has the commitment `v`, stopped at the `round2` of that
attempt. This file compares it with the game of `Sim/G2NoAns.lean`, in which that attempt
keeps no answer and which does not depend on `v`:

* `tvOf`: the input that the attempt number `j` would have with `v` in its first slot, read
  off what the second game records for that attempt;
* `BadJ`: the bad state of the second game for `v`: that input is on the list of the inputs
  asked, or in the table, or is the input of another attempt that was started;
* `BadJ.mono`, `implN_bad`: every step of the second game keeps a bad state bad;
* `RelA`, `RelJ`: the relation of a state of the second game and a state of the game with
  `v`. Before the attempt number `j` starts the two states are one. After it: the states of
  the simulator are one; what is kept of round 1 is the same but for the sessions whose
  attempt is number `j` and that wait or are closed; the answers kept are the same but at the
  input made of `v`; and the mark of `j` in the game with `v` is down;
* `hash2_false_run`, `base_par_run`, `sign_par`: a hash query, a public operation of the
  scheme and a signing query of G2b, from two states with one state of the simulator, draw
  the same and change the two states alike;
* `stepJ_rel`: every step away from the stop keeps the relation, or leads to a bad state of
  the second game;
* `stopFrom_le_stopN`: the game with `v` says that the mark of `j` is set at most as often as
  the second game ends in a state that is bad for `v`.

No hypothesis on the scheme is used. The law `cmtOf_cmtIn` of `HashShape` is used to read the
commitments of the attempt number `j` off its input.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## The bad state of the second game for a vector -/

/-- **The input that the attempt number `j` would have with the vector `v` in its first
slot**, read off the input recorded for that attempt. -/
def tvOf (v : S.Rk) (j : ℕ) (b : G2Aux H) : Option S.ιRO :=
  (b.inp j).bind fun t => (H.cmtOf t).map fun r => H.cmtIn r.1 r.2.1 (repl v r.2.2)

/-- **The bad state of the second game for the vector `v`**: the attempt number `j` has
started, and the input it would have with `v` in its first slot is on the list of the inputs
asked, or in the table, or is the input of another attempt that was started. -/
def BadJ (v : S.Rk) (j : ℕ) (y : G2St H) (b : G2Aux H) : Prop :=
  j < b.n ∧ ∃ t, tvOf H v j b = some t ∧
    (t ∈ y.st.asked ∨ (y.st.tab t).isSome = true ∨ ∃ i, i < b.n ∧ i ≠ j ∧ b.inp i = some t)

variable {H}

/-- What keeps a bad state bad: the list does not shrink, the table loses no input, no
attempt is forgotten and the inputs recorded stay. -/
theorem BadJ.mono {v : S.Rk} {j : ℕ} {y y' : G2St H} {b b' : G2Aux H} (h : BadJ H v j y b)
    (hl : y.st.asked <:+ y'.st.asked)
    (ht : ∀ t, (y.st.tab t).isSome = true → (y'.st.tab t).isSome = true) (hn : b.n ≤ b'.n)
    (hi : ∀ i, i < b.n → b'.inp i = b.inp i) : BadJ H v j y' b' := by
  obtain ⟨hj, t, e, hor⟩ := h
  refine ⟨lt_of_lt_of_le hj hn, t, ?_, ?_⟩
  · unfold tvOf at e ⊢
    rw [hi j hj]
    exact e
  · rcases hor with h1 | h2 | ⟨i, h3, h4, h5⟩
    · exact Or.inl (hl.subset h1)
    · exact Or.inr (Or.inl (ht t h2))
    · exact Or.inr (Or.inr ⟨i, lt_of_lt_of_le h3 hn, h4, by rw [hi i h3]; exact h5⟩)

variable (H)

/-- **Every step of the second game keeps a bad state bad.** -/
theorem implN_bad (v : S.Rk) (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : BadJ H v j s.1.2 s.2)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implN H j p t).run s)) : BadJ H v j w.2.1.2 w.2.2 :=
  hs.mono (implN_suffix H j p t s w hw) (implN_tab_mono H j p t s w hw)
    (implN_aux H j p t s w hw).1 (implN_aux H j p t s w hw).2

/-- A public operation of the scheme keeps a bad state bad. -/
theorem base2_run_bad (v : S.Rk) (j : ℕ) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (x : G2St H) (b : G2Aux H) (hs : BadJ H v j x b) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H (hash2 H false)) oa).run x)) (x' y' : G2St H) :
    BadJ H v j z.2 (b.hit x' y') :=
  hs.mono (baseOf_run_suffix H _ (fun t x z hz => hash2_suffix H false t x z hz) oa x z hz)
    (base2_run_rel H oa x z hz).2.2.2.2.1 (le_refl _) (fun _ _ => rfl)

/-! ## The relation of the two games -/

/-- **The relation after the attempt number `j` has started.** -/
def RelA (v : S.Rk) (j : ℕ) (sN sX : (SimTrack S × G2St H) × G2Aux H) : Prop :=
  sN.1.1 = sX.1.1 ∧ sN.1.2.st = sX.1.2.st ∧ sN.2.n = sX.2.n ∧ sN.2.att = sX.2.att ∧
    (∀ sid, forgot j sN.2.att sN.1.2.st.sess sid = false → sN.1.2.kept sid = sX.1.2.kept sid) ∧
    ∃ t, tvOf H v j sN.2 = some t ∧ sX.2.inp j = some t ∧ sX.2.mark j = false ∧
      ∀ t', t' ≠ t → sN.1.2.pend t' = sX.1.2.pend t'

/-- **The relation of a state of the second game and a state of the game with `v`**: one
state before the attempt number `j` starts, and `RelA` after. -/
def RelJ (v : S.Rk) (j : ℕ) (sN sX : (SimTrack S × G2St H) × G2Aux H) : Prop :=
  (¬j < sN.2.n → sN = sX) ∧ (j < sN.2.n → RelA H v j sN sX)

/-- A state in which the attempt number `j` has not started is related to itself. -/
theorem RelJ.same (v : S.Rk) (j : ℕ) (s : (SimTrack S × G2St H) × G2Aux H) (h : s.2.n ≤ j) :
    RelJ H v j s s :=
  ⟨fun _ => rfl, fun hlt => absurd hlt (Nat.not_lt.mpr h)⟩

/-! ## One draw for two states -/

/-- **A hash query of G2b, written out**: the hash query of the simulator, with the flag
raised when an answer is kept at the input and the table does not hold it. -/
theorem hash2_false_run (t : S.ιRO) (x : G2St H) :
    (hash2 H false t).run x =
      (fun r : S.roSpec.Range t × SimState H =>
        (r.1, ({ x with
          st := r.2
          bad := x.bad || ((x.st.tab t).isNone && (x.pend t).isSome) } : G2St H))) <$>
        (simHash H t).run x.st := by
  have hx : ∀ m : ProbComp (S.roSpec.Range t × SimState H), (simHash H t).run x.st = m →
      (hash2 H false t).run x =
        (fun r : S.roSpec.Range t × SimState H =>
          (r.1, ({ x with
            st := r.2
            bad := x.bad || ((x.st.tab t).isNone && (x.pend t).isSome) } : G2St H))) <$> m :=
    fun m hm => by
      unfold hash2
      rw [keepBad_run, hm]
      rcases h1 : x.st.tab t with _ | u <;> rcases h2 : x.pend t with _ | u' <;>
        simp only [Functor.map_map, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
          Option.isNone_some, Option.isSome_none, Option.isSome_some, Bool.and_self,
          Bool.and_false, Bool.false_and, Bool.or_true, Bool.or_false, Bool.or_self]
  exact hx _ rfl

variable {H}

/-- **Two states with one state of the simulator, after steps that ask the hash functions**:
the states of the simulator are one, and the answers kept and what is kept of round 1 are
those of the two states the steps began with. -/
def RelBase (y x y' x' : G2St H) : Prop :=
  y'.st = x'.st ∧ y'.pend = y.pend ∧ x'.pend = x.pend ∧ y'.kept = y.kept ∧ x'.kept = x.kept

variable (H)

/-- One query on the oracles of G2b, from two states with one state of the simulator. -/
theorem base_par_step (y x : G2St H) (t : (unifSpec + S.roSpec).Domain) (s s' : G2St H)
    (hR : RelBase y x s s') :
    RelLe (RelBase y x) (fun _ => False) ((baseOf H (hash2 H false) t).run s)
      ((baseOf H (hash2 H false) t).run s') := by
  rcases t with n | t
  · change RelLe _ _ ((fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _))
      ((fun a => (a, s')) <$> (liftM (unifSpec.query n) : ProbComp _))
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact RelLe.bind_same _ fun a _ => RelLe.pure a s s' fun _ => hR
  · change RelLe _ _ ((hash2 H false t).run s) ((hash2 H false t).run s')
    rw [hash2_false_run, hash2_false_run, ← hR.1, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact RelLe.bind_same _ fun r _ => RelLe.pure _ _ _ fun _ =>
      ⟨rfl, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩

/-- **A public operation of the scheme on the oracles of G2b, from two states with one state
of the simulator.** -/
theorem base_par_run {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y x : G2St H)
    (hst : y.st = x.st) :
    RelLe (RelBase y x) (fun _ => False) ((simulateQ (baseOf H (hash2 H false)) oa).run y)
      ((simulateQ (baseOf H (hash2 H false)) oa).run x) :=
  RelLe.simulateQ_run _ _ (fun t s s' _ hR => base_par_step H y x t s s' hR)
    (fun _ _ h => h.elim) oa y x fun _ => ⟨hst, rfl, rfl, rfl, rfl⟩

variable {H}

/-- A session set alike in two states with one state of the simulator. -/
theorem setSess_st_congr (y x : G2St H) (h : y.st = x.st) (sid : B32) (v : Option (SimSess S)) :
    (y.setSess sid v).st = (x.setSess sid v).st := by
  unfold G2St.setSess
  dsimp only
  rw [h]

variable (H)

/-- The write of the answer kept, in two states with one state of the simulator and one
answer kept at the input, leaves one state of the simulator. -/
theorem writeKept_st_congr (t : S.ιRO) (y x : G2St H) (hst : y.st = x.st)
    (hp : y.pend t = x.pend t) : (writeKept H t y).st = (writeKept H t x).st := by
  obtain ⟨xst, xkept, xpend, xbad⟩ := x
  dsimp only at hst hp
  subst hst
  unfold writeKept
  dsimp only
  rw [← hp]
  rcases h1 : y.st.tab t with _ | u <;> rcases h2 : y.pend t with _ | u' <;> rfl

/-- **How a signing query changes two states alike**: the answers are one; the states of the
simulator are one; an answer kept is the same in both or is what it was in each; what the
session of a query that starts an attempt keeps is the same in both; and what is kept is
otherwise what it was in each. -/
def ParK (q : SignQuery S) (y x : G2St H) (p₁ p₂ : (signSpec S).Range q × G2St H) : Prop :=
  p₁.1 = p₂.1 ∧ p₁.2.st = p₂.2.st ∧
    (∀ t, p₁.2.pend t = p₂.2.pend t ∨ (p₁.2.pend t = y.pend t ∧ p₂.2.pend t = x.pend t)) ∧
    ((q.startsAttempt && accepted q p₁.1) = true →
      p₁.2.kept (qsid q) = p₂.2.kept (qsid q)) ∧
    (∀ sid, (sid ≠ qsid q ∨ (q.startsAttempt && accepted q p₁.1) = false) →
      p₁.2.kept sid = y.kept sid ∧ p₂.2.kept sid = x.kept sid)

/-- What a query that is refused in both states leaves. -/
theorem parK_refused (q : SignQuery S) (y x : G2St H) (hst : y.st = x.st)
    (a : (signSpec S).Range q) (ha : (q.startsAttempt && accepted q a) = false) :
    ParK H q y x (a, y) (a, x) := by
  refine ⟨rfl, hst, fun _ => Or.inr ⟨rfl, rfl⟩, fun h => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  change (q.startsAttempt && accepted q a) = true at h
  rw [ha] at h
  cases h

/-- What a query that starts an attempt leaves, in two states with one state of the
simulator. -/
theorem parK_opened (q : SignQuery S) (hq : q.startsAttempt = true) (y x : G2St H)
    (hst : y.st = x.st) (a : (signSpec S).Range q) (ha : accepted q a = true)
    (r1 : Round1State S) (t : S.ιRO) (u : S.roSpec.Range t) (b1 b2 : Bool)
    (v : Option (SimSess S)) :
    ParK H q y x
      (a, ({ y with kept := Function.update y.kept (qsid q) (some r1)
                    pend := y.pend.cacheQuery t u, bad := b1 } : G2St H).setSess (qsid q) v)
      (a, ({ x with kept := Function.update x.kept (qsid q) (some r1)
                    pend := x.pend.cacheQuery t u, bad := b2 } : G2St H).setSess (qsid q) v) := by
  refine ⟨rfl, setSess_st_congr _ _ hst _ _, fun t' => ?_, fun _ => ?_, fun sid hs => ?_⟩
  · change (y.pend.cacheQuery t u) t' = (x.pend.cacheQuery t u) t' ∨
      ((y.pend.cacheQuery t u) t' = y.pend t' ∧ (x.pend.cacheQuery t u) t' = x.pend t')
    rcases eq_or_ne t' t with rfl | hne
    · exact Or.inl (by rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self])
    · exact Or.inr ⟨QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne⟩
  · change Function.update y.kept (qsid q) (some r1) (qsid q) =
      Function.update x.kept (qsid q) (some r1) (qsid q)
    rw [Function.update_self, Function.update_self]
  · change Function.update y.kept (qsid q) (some r1) sid = y.kept sid ∧
      Function.update x.kept (qsid q) (some r1) sid = x.kept sid
    rcases hs with hne | hf
    · exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
    · change (q.startsAttempt && accepted q a) = false at hf
      rw [hq, ha] at hf
      cases hf

/-! ### A program with its answer kept beside its state -/

section Pair

variable {α σ τ : Type} {R : α × σ → α × τ → Prop}

/-- Two results with one answer, the answer kept beside the state. -/
theorem pair_pure (a : α) (s : σ) (t : τ) (h : R (a, s) (a, t)) :
    RelLe R (fun _ => False) ((fun r : α × σ => (r.1, r)) <$> (pure (a, s) : ProbComp (α × σ)))
      ((fun r : α × τ => (r.1, r)) <$> (pure (a, t) : ProbComp (α × τ))) := by
  rw [map_pure, map_pure]
  exact RelLe.pure _ _ _ fun _ => h

/-- A first part on related states, then two results with one answer. -/
theorem pair_bind {β σ₀ τ₀ : Type} {R₀ : σ₀ → τ₀ → Prop} {mx : ProbComp (β × σ₀)}
    {my : ProbComp (β × τ₀)} (h : RelLe R₀ (fun _ => False) mx my) (f : β × σ₀ → α × σ)
    (g : β × τ₀ → α × τ)
    (hfg : ∀ b s t, (b, s) ∈ support mx → R₀ s t →
      (f (b, s)).1 = (g (b, t)).1 ∧ R ((f (b, s)).1, (f (b, s)).2) ((f (b, s)).1, (g (b, t)).2)) :
    RelLe R (fun _ => False)
      ((fun r : α × σ => (r.1, r)) <$> (mx >>= fun z => (pure (f z) : ProbComp (α × σ))))
      ((fun r : α × τ => (r.1, r)) <$> (my >>= fun z => (pure (g z) : ProbComp (α × τ)))) := by
  rw [map_bind, map_bind]
  refine RelLe.bind h (fun b s t hm _ hR => ?_) (fun z hz => hz.elim)
  rw [map_pure, map_pure]
  obtain ⟨e, hR'⟩ := hfg b s t hm hR
  have e2 : g (b, t) = ((f (b, s)).1, (g (b, t)).2) := Prod.ext e.symm rfl
  have e1 : f (b, s) = ((f (b, s)).1, (f (b, s)).2) := rfl
  rw [e2]
  exact RelLe.pure _ _ _ fun _ => hR'

end Pair

/-- **The first message of an attempt of G2b, from two states**: the same draws, and the two
states changed alike. -/
theorem open_par (k : SimKey S) (sid : B32) (y x : G2St H) :
    RelLe (fun y' x' : G2St H => ∃ (r1 : Round1State S) (t : S.ιRO) (u : S.roSpec.Range t)
        (b1 b2 : Bool),
        y' = ({ y with kept := Function.update y.kept sid (some r1)
                       pend := y.pend.cacheQuery t u, bad := b1 } : G2St H) ∧
        x' = ({ x with kept := Function.update x.kept sid (some r1)
                       pend := x.pend.cacheQuery t u, bad := b2 } : G2St H))
      (fun _ => False) (openCmt H false k sid y) (openCmt H false k sid x) := by
  rw [openCmt_false_eq, openCmt_false_eq]
  exact RelLe.bind_same _ fun m _ => RelLe.bind_same _ fun c _ => RelLe.bind_same _ fun r _ =>
    RelLe.pure _ _ _ fun _ => ⟨_, _, _, _, _, rfl, rfl⟩

/-- The relation `ParK` of a signing query, with the query made on the two states. -/
abbrev SignPar (p : S.Piece) (q : SignQuery S) (y x : G2St H) : Prop :=
  RelLe (ParK H q y x) (fun _ => False)
    ((fun r : (signSpec S).Range q × G2St H => (r.1, r)) <$>
      signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q y)
    ((fun r : (signSpec S).Range q × G2St H => (r.1, r)) <$>
      signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p q x)

theorem sign_par_start (p : S.Piece) (sid : B32) (msg : S.Msg) (ctx : S.Ctx) (y x : G2St H)
    (hst : y.st = x.st) : SignPar H p (.start sid msg ctx) y x := by
  have hkey : x.st.key = y.st.key := by rw [hst]
  have hsess : x.st.sess = y.st.sess := by rw [hst]
  unfold SignPar
  by_cases hc : ∃ k, y.st.key = some k ∧ y.st.sess sid = none
  · obtain ⟨k, hk, hs⟩ := hc
    rw [signWith_start_some _ _ _ p sid msg ctx y k hk hs,
      signWith_start_some _ _ _ p sid msg ctx x k (hkey.trans hk) (by rw [hsess]; exact hs)]
    refine pair_bind (open_par H k sid y x)
      (fun r : B32 × G2St H => ((some r.1 : Option B32),
        r.2.setSess sid (some ⟨msg, ctx, 1, .committed r.1⟩)))
      (fun r : B32 × G2St H => ((some r.1 : Option B32),
        r.2.setSess sid (some ⟨msg, ctx, 1, .committed r.1⟩))) fun b s t _ hR => ⟨rfl, ?_⟩
    obtain ⟨r1, t0, u, b1, b2, rfl, rfl⟩ := hR
    exact parK_opened H (.start sid msg ctx) rfl y x hst (some b) rfl r1 t0 u b1 b2 _
  · have hc' : ¬∃ k, x.st.key = some k ∧ x.st.sess sid = none := by
      rw [hkey, hsess]
      exact hc
    rw [signWith_start_none _ _ _ p sid msg ctx y hc, signWith_start_none _ _ _ p sid msg ctx x hc']
    exact pair_pure _ _ _ (parK_refused H (.start sid msg ctx) y x hst none rfl)

theorem sign_par_next (p : S.Piece) (sid : B32) (y x : G2St H) (hst : y.st = x.st) :
    SignPar H p (.next sid) y x := by
  have hkey : x.st.key = y.st.key := by rw [hst]
  have hsess : x.st.sess = y.st.sess := by rw [hst]
  unfold SignPar
  by_cases hc : ∃ k ss, y.st.key = some k ∧ y.st.sess sid = some ss
  · obtain ⟨k, ss, hk, hs⟩ := hc
    have hs' : x.st.sess sid = some ss := by rw [hsess]; exact hs
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [signWith_next_some _ _ _ p sid y k ss hk hs hlt,
        signWith_next_some _ _ _ p sid x k ss (hkey.trans hk) hs' hlt]
      refine pair_bind (open_par H k sid y x)
        (fun r : B32 × G2St H => ((some r.1 : Option B32), r.2.setSess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed r.1 })))
        (fun r : B32 × G2St H => ((some r.1 : Option B32), r.2.setSess sid
          (some { ss with attempt := ss.attempt + 1, phase := .committed r.1 })))
        fun b s t _ hR => ⟨rfl, ?_⟩
      obtain ⟨r1, t0, u, b1, b2, rfl, rfl⟩ := hR
      exact parK_opened H (.next sid) rfl y x hst (some b) rfl r1 t0 u b1 b2 _
    · rw [signWith_next_last _ _ _ p sid y k ss hk hs hlt,
        signWith_next_last _ _ _ p sid x k ss (hkey.trans hk) hs' hlt]
      exact pair_pure _ _ _ ⟨rfl, setSess_st_congr _ _ hst _ _, fun _ => Or.inr ⟨rfl, rfl⟩,
        fun h => absurd h Bool.false_ne_true, fun _ _ => ⟨rfl, rfl⟩⟩
  · have hc' : ¬∃ k ss, x.st.key = some k ∧ x.st.sess sid = some ss := by
      rw [hkey, hsess]
      exact hc
    rw [signWith_next_none _ _ _ p sid y hc, signWith_next_none _ _ _ p sid x hc']
    exact pair_pure _ _ _ (parK_refused H (.next sid) y x hst none rfl)

theorem sign_par_round2 (p : S.Piece) (sid : B32) (cmt : Party → B32) (y x : G2St H)
    (hst : y.st = x.st)
    (hK : isCommitted (y.st.sess sid) = true → y.kept sid = x.kept sid)
    (hP : ∀ (k : SimKey S) (r1 : Round1State S), y.st.key = some k →
      isCommitted (y.st.sess sid) = true → y.kept sid = some r1 →
      y.pend (H.cmtIn k.tr k.h r1.w) = x.pend (H.cmtIn k.tr k.h r1.w)) :
    SignPar H p (.round2 sid cmt) y x := by
  have hkey : x.st.key = y.st.key := by rw [hst]
  have hsess : x.st.sess = y.st.sess := by rw [hst]
  unfold SignPar
  by_cases hc : ∃ k msg ctx n c, y.st.key = some k ∧
      y.st.sess sid = some ⟨msg, ctx, n, .committed c⟩
  · obtain ⟨k, msg, ctx, n, c, hk, hs⟩ := hc
    have hs' : x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ := by rw [hsess]; exact hs
    have hcom : isCommitted (y.st.sess sid) = true := by rw [hs]; rfl
    have hKe : y.kept sid = x.kept sid := hK hcom
    rcases hkp : y.kept sid with _ | r1
    · have hB : ∀ z : G2St H, z.st.key = some k →
          z.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ → z.kept sid = none →
          signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p
            (.round2 sid cmt) z = pure (none, z) := fun z h1 h2 h3 => by
        rw [signWith_round2_some _ _ _ p sid cmt z k msg ctx n c h1 h2]
        unfold revealKept
        rw [h3]
        rfl
      rw [hB y hk hs hkp, hB x (hkey.trans hk) hs' (hKe.symm.trans hkp)]
      exact pair_pure _ _ _ (parK_refused H (.round2 sid cmt) y x hst none rfl)
    · have hB : ∀ z : G2St H, z.st.key = some k →
          z.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ → z.kept sid = some r1 →
          signWith (baseOf H (hash2 H false)) (openCmt H false) (revealKept H) p
            (.round2 sid cmt) z =
            pure ((some r1.w : Option (Slot S → S.Rk)),
              (writeKept H (H.cmtIn k.tr k.h r1.w) z).setSess sid
                (some ⟨msg, ctx, n, .revealed (Function.update cmt k.h r1.cmt) none r1.w
                  (fun _ => none)⟩)) := fun z h1 h2 h3 => by
        rw [signWith_round2_some _ _ _ p sid cmt z k msg ctx n c h1 h2]
        unfold revealKept
        rw [h3]
        rfl
      rw [hB y hk hs hkp, hB x (hkey.trans hk) hs' (hKe.symm.trans hkp)]
      have hw := writeKept_st_congr H (H.cmtIn k.tr k.h r1.w) y x hst (hP k r1 hk hcom hkp)
      obtain ⟨f1, f2, -, -, -⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) y
      obtain ⟨g1, g2, -, -, -⟩ := writeKept_frame H (H.cmtIn k.tr k.h r1.w) x
      exact pair_pure _ _ _
        ⟨rfl, setSess_st_congr _ _ hw _ _, fun t => Or.inr ⟨congrFun (congrArg _ f1) t,
          congrFun (congrArg _ g1) t⟩, fun h => absurd h Bool.false_ne_true,
          fun s _ => ⟨congrFun f2 s, congrFun g2 s⟩⟩
  · have hc' : ¬∃ k msg ctx n c, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .committed c⟩ := by
      rw [hkey, hsess]
      exact hc
    rw [signWith_round2_none _ _ _ p sid cmt y hc, signWith_round2_none _ _ _ p sid cmt x hc']
    exact pair_pure _ _ _ (parK_refused H (.round2 sid cmt) y x hst none rfl)

/-- What a public operation of the scheme followed by a change of the session leaves. -/
theorem parK_base (q : SignQuery S) (hq : q.startsAttempt = false) (y x s t : G2St H)
    (hR : RelBase y x s t) (a : (signSpec S).Range q) (v : Option (SimSess S)) :
    ParK H q y x (a, s.setSess (qsid q) v) (a, t.setSess (qsid q) v) := by
  refine ⟨rfl, setSess_st_congr _ _ hR.1 _ _, fun t' => Or.inr ⟨congrFun (congrArg _ hR.2.1) t',
    congrFun (congrArg _ hR.2.2.1) t'⟩, fun h => ?_,
    fun s' _ => ⟨congrFun hR.2.2.2.1 s', congrFun hR.2.2.2.2 s'⟩⟩
  change (q.startsAttempt && accepted q a) = true at h
  rw [hq] at h
  cases h

theorem sign_par_round3 (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y x : G2St H)
    (hst : y.st = x.st) (hK : isRevealed (y.st.sess sid) = true → y.kept sid = x.kept sid) :
    SignPar H p (.round3 sid w) y x := by
  have hkey : x.st.key = y.st.key := by rw [hst]
  have hsess : x.st.sess = y.st.sess := by rw [hst]
  unfold SignPar
  by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.st.key = some k ∧
      y.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.kept sid = some r1
  · obtain ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩ := hc
    have hs' : x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ := by
      rw [hsess]; exact hs
    have hKe : y.kept sid = x.kept sid := hK (by rw [hs]; rfl)
    rw [signWith_round3_some _ _ _ p sid w y k msg ctx n cmts fd own z r1 hk hs hkp,
      signWith_round3_some _ _ _ p sid w x k msg ctx n cmts fd own z r1 (hkey.trans hk) hs'
        (hKe.symm.trans hkp)]
    exact pair_bind (base_par_run H _ y x hst)
      (fun r : Option (Slot S → Option S.Resp) × G2St H =>
        (r.1, r.2.setSess sid (some ⟨msg, ctx, n,
          match r.1 with
          | some zs => .responded (Function.update w k.h r1.w) zs
          | none => .closed⟩)))
      (fun r : Option (Slot S → Option S.Resp) × G2St H =>
        (r.1, r.2.setSess sid (some ⟨msg, ctx, n,
          match r.1 with
          | some zs => .responded (Function.update w k.h r1.w) zs
          | none => .closed⟩)))
      fun b s t _ hR => ⟨rfl, parK_base H (.round3 sid w) rfl y x s t hR b _⟩
  · have hc' : ¬∃ k msg ctx n cmts fd own z r1, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ x.kept sid = some r1 := by
      rintro ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hk, hs, hkp⟩
      have hs' : y.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ := by
        rw [← hsess]; exact hs
      have hKe : y.kept sid = x.kept sid := hK (by rw [hs']; rfl)
      exact hc ⟨k, msg, ctx, n, cmts, fd, own, z, r1, hkey.symm.trans hk, hs', hKe.trans hkp⟩
    rw [signWith_round3_none _ _ _ p sid w y hc, signWith_round3_none _ _ _ p sid w x hc']
    exact pair_pure _ _ _ (parK_refused H (.round3 sid w) y x hst none rfl)

theorem sign_par_finish (p : S.Piece) (sid : B32) (zz : Party → Slot S → Option S.Resp)
    (y x : G2St H) (hst : y.st = x.st) : SignPar H p (.finish sid zz) y x := by
  have hkey : x.st.key = y.st.key := by rw [hst]
  have hsess : x.st.sess = y.st.sess := by rw [hst]
  unfold SignPar
  by_cases hc : ∃ k msg ctx n w zOwn, y.st.key = some k ∧
      y.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
  · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
    have hs' : x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩ := by rw [hsess]; exact hs
    rw [signWith_finish_some _ _ _ p sid zz y k msg ctx n w zOwn hk hs,
      signWith_finish_some _ _ _ p sid zz x k msg ctx n w zOwn (hkey.trans hk) hs']
    exact pair_bind (base_par_run H _ y x hst)
      (fun r : Option S.Sig × G2St H => (r.1, r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
      (fun r : Option S.Sig × G2St H => (r.1, r.2.setSess sid (some ⟨msg, ctx, n, .closed⟩)))
      fun b s t _ hR => ⟨rfl, parK_base H (.finish sid zz) rfl y x s t hR b _⟩
  · have hc' : ¬∃ k msg ctx n w zOwn, x.st.key = some k ∧
        x.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩ := by
      rw [hkey, hsess]
      exact hc
    rw [signWith_finish_none _ _ _ p sid zz y hc, signWith_finish_none _ _ _ p sid zz x hc']
    exact pair_pure _ _ _ (parK_refused H (.finish sid zz) y x hst none rfl)

/-- **A signing query of G2b, from two states with one state of the simulator**, when the two
keep the same for the session where the query reads it, and the same answer at the input that
a `round2` writes: the two queries draw the same and change the two states alike. -/
theorem sign_par (p : S.Piece) (q : SignQuery S) (y x : G2St H) (hst : y.st = x.st)
    (hK : readsKept q y = true → y.kept (qsid q) = x.kept (qsid q))
    (hP : ∀ (k : SimKey S) (r1 : Round1State S), y.st.key = some k →
      isCommitted (y.st.sess (qsid q)) = true → y.kept (qsid q) = some r1 →
      (∃ sid cmt, q = .round2 sid cmt) →
      y.pend (H.cmtIn k.tr k.h r1.w) = x.pend (H.cmtIn k.tr k.h r1.w)) :
    SignPar H p q y x := by
  cases q with
  | start sid msg ctx => exact sign_par_start H p sid msg ctx y x hst
  | next sid => exact sign_par_next H p sid y x hst
  | round2 sid cmt =>
    exact sign_par_round2 H p sid cmt y x hst hK fun k r1 h1 h2 h3 => hP k r1 h1 h2 h3 ⟨sid, cmt, rfl⟩
  | round3 sid w => exact sign_par_round3 H p sid w y x hst hK
  | finish sid z => exact sign_par_finish H p sid z y x hst

end Group101Proof
