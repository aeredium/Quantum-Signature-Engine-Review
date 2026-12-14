import Group101Proof.Sim.RunEq

/-!
# The hop of the factor, as a bound on the ratio of two runs

`Sim/Plan.md`, section 5, hop G9 (the paper's Appendix G, Game 10), and section 8, goal 3.
The game before the hop draws the response of a slot by the rejection sampling of the honest
signer, with the piece; the game after it draws by the sampler that does not use the piece,
and is the simulator of `Sim/Simulator.lean`. Both are the one program `simSignD` at two
values of its slot draw:

* `realDraw`: a seed, then the tested full response of a fresh mask for the challenge of the
  seed and the piece, then a uniform vector. For a pair of a challenge and a piece that is not
  `short` the response is drawn as the simulator draws it: the law of the response says
  nothing of such a pair, and the game sequence gives such a run up before this hop (G7);
* `slotDraw`: the draw of the simulator.

Proven:

* `realDraw_ratio`: one slot compares with the factor `1 + ε / (M - 1)`;
* `simSignD_ratio`: one signing query compares with that factor to the power of the number of
  slots where the query is a `round2` on a session that waits for it, and with the factor 1
  elsewhere;
* `simRunImpl_ratio`: the same for one query of the adversary against the two handlers;
* `g9_ratio_of_potential`: the runs compare with the factor to the power `K * (pot s₀ + qS)`
  for a program that starts at most `qS` attempts, for every potential `pot` that pays for
  the sessions that wait for their `round2`;
* `waiting`, `simSignD_wait`, `simRunImpl_wait`: the number of sessions that wait is such a
  potential. A `round2` that draws slots takes its session out of the waiting ones, and only
  a query that starts an attempt puts one in;
* `g9_ratio`, `g9_ratio_renyi`: so the runs compare with the factor to the power
  `K * (w + qS)` from a state with `w` waiting sessions, and with `Terms.renyi T (K * qS)`
  from a state with none;
* `g8Run`, `g9_hop`, `g9_win_le`: the game with the piece, and the hop for the games: every
  event of it, a win among them, is at most `Terms.renyi T (K * qS)` times as likely as in
  the simulated game of the statement for the simulator of this folder.

The game with the piece has no flag for a challenge that is not short: such a slot is drawn as
the simulator draws it. No game of the sequence has that flag: the hop G7 compares the game
in which every slot is drawn with the piece with a game that already draws such a slot as the
simulator does (`Sim/Games.lean`, `g6_le_g7`), and the hop G8 leads from that game to `g8Run`
(`Sim/RefusedGame.lean`, `g7_le_g8`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)

open Classical in
/-- **The draw of one slot with the piece** (`Sim/Plan.md`, G8): a challenge seed, the tested
full response of a fresh mask, and a uniform vector, which is used only when the slot is
refused. Where the challenge of the seed is not `short` with the piece, the response is drawn
by the sampler that does not use the piece. -/
noncomputable def realDraw (short : S.Chal → S.Piece → Prop) (p : S.Piece) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) := do
  let seed ← ($ᵗ H.Seed : ProbComp H.Seed)
  let z ← (if short (H.ball seed) p then
      realRej (F.zOf (H.ball seed) p <$> S.sampleMask) F.acc
    else idealRej S.sampleTarget coin)
  let u ← ($ᵗ S.Rk : ProbComp S.Rk)
  pure (seed, z, u)

/-- **One slot, with the piece and without** (the paper's Game 10 for one slot). Under the law
of the response and for terms in range, the draw of a slot with the piece compares with the
draw of the simulator with the factor `1 + ε / (M - 1)`. -/
theorem realDraw_ratio {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (p : S.Piece) :
    RatioLe (realDraw H F coin short p) (slotDraw H coin) (1 + T.eps / (T.M - 1)) := by
  unfold realDraw slotDraw
  refine RatioLe.bind_right _ fun seed _ => RatioLe.bind_left ?_ _
  split
  · exact slot_ratio F L hT _ p ‹_›
  · exact (RatioLe.refl _).mono le_self_add

/-- **The signer of the game before the factor** (`Sim/Plan.md`, G8): the simulator, with the
slots drawn with the piece. It holds the piece; it is a game of the proof and no simulator of
the statement's kind. -/
noncomputable def realSim (short : S.Chal → S.Piece → Prop) (p : S.Piece) : SignSimulator S where
  St := SimState H
  init := SimState.init H
  ro := ⟨fun t => simHash H t⟩
  setup := (paperSim H F coin).setup
  sign := simSignD H F (fun _ => realDraw H F coin short p)
  failed := fun st => st.failed

/-- Whether a session waits for its `round2` query: its phase is `committed`. -/
def isCommitted : Option (SimSess S) → Bool
  | some ⟨_, _, _, .committed _⟩ => true
  | _ => false

/-- The cost of a signing query in slots drawn, in units of one attempt: 1 for a `round2`
query on a session that waits for it, once the signer is set up, and 0 otherwise. -/
def signCost (q : SignQuery S) (st : SimState H) : ℕ :=
  match q with
  | .round2 sid _ => if isCommitted (st.sess sid) = true ∧ st.key.isSome = true then 1 else 0
  | _ => 0

/-- **One signing query at two slot draws.** If the draws of one slot compare with the factor
`r`, the answers to a signing query compare with `r ^ K` where the query is a `round2` on a
session that waits for it, and are the same program elsewhere. -/
theorem simSignD_ratio (D₁ D₂ : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hD : ∀ s, RatioLe (D₁ s) (D₂ s) r) (q : SignQuery S) (st : SimState H) :
    RatioLe ((simSignD H F D₁ q).run st) ((simSignD H F D₂ q).run st)
      ((r ^ S.slots) ^ signCost H q st) := by
  have h1 : (1 : ℝ≥0∞) ≤ (r ^ S.slots) ^ signCost H q st := one_le_pow₀ (one_le_pow₀ hr)
  cases q with
  | round2 sid cmt =>
    change RatioLe ((simSignD H F D₁ (.round2 sid cmt)) st)
      ((simSignD H F D₂ (.round2 sid cmt)) st) _
    unfold simSignD
    dsimp only
    split
    · rename_i k msg ctx n own hk hs
      have hc : signCost H (SignQuery.round2 sid cmt) st = 1 := by
        simp only [signCost, hs, hk, isCommitted, Option.isSome_some, and_self, ite_true]
      rw [hc, pow_one]
      split
      · exact RatioLe.bind_left (RatioLe.slots _ _ _ _ hD) _
      · exact (RatioLe.refl _).mono (one_le_pow₀ hr)
    · exact (RatioLe.refl _).mono h1
  | _ => exact (RatioLe.of_eq rfl).mono h1

/-- The cost of a query of the adversary: that of a signing query, and 0 for a coin or a
hash. -/
def runCost (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H) : ℕ :=
  match t with
  | .inr q => signCost H q s.2
  | .inl _ => 0

/-- **One query of the adversary against the two handlers.** The handler of the game with the
piece and the handler of the simulator answer a query with the factor of the slots where it
is a `round2` on a session that waits for it, and alike elsewhere. -/
theorem simRunImpl_ratio {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H) :
    RatioLe ((simRunImpl (realSim H F coin short p) t).run s)
      ((simRunImpl (paperSim H F coin) t).run s)
      (((1 + T.eps / (T.M - 1)) ^ S.slots) ^ runCost H t s) := by
  rcases t with t | q
  · exact (RatioLe.of_eq rfl).mono (one_le_pow₀ (one_le_pow₀ le_self_add))
  · change RatioLe
      (flatSt <$> ((simSignD H F (fun _ => realDraw H F coin short p) q).run s.2 >>= fun a =>
        pure ((a.1, s.1.after q), a.2)))
      (flatSt <$> ((simSignD H F (fun _ => slotDraw H coin) q).run s.2 >>= fun a =>
        pure ((a.1, s.1.after q), a.2))) _
    exact (RatioLe.bind_left
      (simSignD_ratio H F _ _ le_self_add (fun _ => realDraw_ratio H F coin L hT p) q s.2) _).map flatSt

/-- **The hop of the factor over a run, for a potential** (`Sim/Plan.md`, G9). `pot` is a
number read off the state that pays for the sessions that wait for their `round2`: after
every step of the game with the piece, the cost of the step and the new potential are at most
the old potential, plus one if the query starts an attempt. Then for a program that starts at
most `qS` attempts, every event of the run against the game with the piece is at most
`(1 + ε / (M - 1)) ^ (K * (pot s₀ + qS))` times as likely as in the run against the
simulator. -/
theorem g9_ratio_of_potential {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (p : S.Piece)
    (pot : SimTrack S × SimState H → ℕ)
    (hpot : ∀ t s, ∀ z ∈ support ((simRunImpl (realSim H F coin short p) t).run s),
      runCost H t s + pot z.2 ≤ pot s + if isIdealAttemptStart S t = true then 1 else 0)
    {α : Type} (oa : OracleComp (IdealSpec S) α) {qS : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isIdealAttemptStart S t = true) qS)
    (s₀ : SimTrack S × SimState H) :
    RatioLe ((simulateQ (simRunImpl (realSim H F coin short p)) oa).run s₀)
      ((simulateQ (simRunImpl (paperSim H F coin)) oa).run s₀)
      ((1 + T.eps / (T.M - 1)) ^ (S.slots * (pot s₀ + qS))) := by
  rw [pow_mul]
  exact RatioLe.simulateQ_run (simRunImpl (realSim H F coin short p))
    (simRunImpl (paperSim H F coin)) _ (one_le_pow₀ le_self_add)
    (fun t => isIdealAttemptStart S t = true) (fun _ => True) (runCost H) pot
    (fun t s _ => simRunImpl_ratio H F coin L hT p t s) (fun _ _ _ _ _ => trivial)
    (fun t s _ z hz => hpot t s z hz) oa hq s₀ trivial

/-- The number of sessions that wait for their `round2` query. It is defined for sessions
named by the values of any finite type, and used for the session identifiers. -/
def waiting {ι : Type} [Fintype ι] (f : ι → Option (SimSess S)) : ℕ :=
  (Finset.univ.filter fun a : ι => isCommitted (f a) = true).card

/-- A change of one session raises the number of waiting sessions by at most one. -/
theorem waiting_update_le {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Option (SimSess S))
    (sid : ι) (x : Option (SimSess S)) :
    waiting (Function.update f sid x) ≤ waiting f + 1 := by
  have hsub : (Finset.univ.filter fun a : ι => isCommitted (Function.update f sid x a) = true) ⊆
      insert sid (Finset.univ.filter fun a : ι => isCommitted (f a) = true) := fun a ha => by
    rw [Finset.mem_filter] at ha
    rcases eq_or_ne a sid with h | h
    · exact h ▸ Finset.mem_insert_self _ _
    · rw [Function.update_of_ne h] at ha
      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ha)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le sid (Finset.univ.filter fun a : ι => isCommitted (f a) = true)
  exact h1.trans h2

/-- A change of one session to a session that does not wait does not raise the number of
waiting sessions. -/
theorem waiting_update_of_not {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Option (SimSess S))
    (sid : ι)
    (x : Option (SimSess S)) (hx : isCommitted x = false) :
    waiting (Function.update f sid x) ≤ waiting f := by
  have hsub : (Finset.univ.filter fun a : ι => isCommitted (Function.update f sid x a) = true) ⊆
      (Finset.univ.filter fun a : ι => isCommitted (f a) = true) := fun a ha => by
    rw [Finset.mem_filter] at ha ⊢
    rcases eq_or_ne a sid with h | h
    · subst h
      rw [Function.update_self, hx] at ha
      exact absurd ha.2 Bool.false_ne_true
    · rwa [Function.update_of_ne h] at ha
  exact Finset.card_le_card hsub

/-- A change of a waiting session to one that does not wait lowers the number of waiting
sessions by one. -/
theorem waiting_update_lt {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Option (SimSess S))
    (sid : ι)
    (x : Option (SimSess S)) (hf : isCommitted (f sid) = true) (hx : isCommitted x = false) :
    waiting (Function.update f sid x) + 1 ≤ waiting f := by
  have hmem : sid ∈ Finset.univ.filter fun a : ι => isCommitted (f a) = true :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩
  have hsub : (Finset.univ.filter fun a : ι => isCommitted (Function.update f sid x a) = true) ⊆
      (Finset.univ.filter fun a : ι => isCommitted (f a) = true).erase sid := fun a ha => by
    rw [Finset.mem_filter] at ha
    rcases eq_or_ne a sid with h | h
    · subst h
      rw [Function.update_self, hx] at ha
      exact absurd ha.2 Bool.false_ne_true
    · rw [Function.update_of_ne h] at ha
      exact Finset.mem_erase.2 ⟨h, Finset.mem_filter.2 ha⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one hmem
  exact (Nat.add_le_add_right h1 1).trans h2.le

/-- The first message of an attempt leaves the sessions as they are. -/
theorem freshCmt_sess (st : SimState H) (z : B32 × SimState H)
    (hz : z ∈ support ((freshCmt H).run st)) : z.2.sess = st.sess := by
  obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

/-- A hash query leaves the sessions as they are. -/
theorem simHash_sess (t : S.ιRO) (st : SimState H) (z : S.roSpec.Range t × SimState H)
    (hz : z ∈ support ((simHash H t).run st)) : z.2.sess = st.sess := by
  change z ∈ support (match st.tab t with
    | some u => pure (u, st)
    | none => _) at hz
  split at hz
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

/-- A public operation of the scheme, run on the simulator's oracles, leaves the sessions as
they are. -/
theorem simBase_sess {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (z : α × SimState H) (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) :
    z.2.sess = st.sess := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, st) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [ih w.1 w.2 hz]
    rcases t with n | t
    · change w ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hw
      rw [support_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      rfl
    · exact simHash_sess H t st w hw

/-- Answers written into the table leave the sessions as they are. -/
theorem foldl_writeAt_sess {β : Type} (l : List β) (g : β → S.ιRO)
    (u : (b : β) → S.roSpec.Range (g b)) (st : SimState H) :
    (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st).sess = st.sess := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih]; rfl

/-- **The sessions that wait pay for the slots drawn.** After a signing query, for every slot
draw: the cost of the query and the number of waiting sessions after it are at most the number
before it, plus one if the query starts an attempt. A `round2` that draws slots takes its
session out of the waiting ones; only a query that starts an attempt puts one in. -/
theorem simSignD_wait (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (q : SignQuery S)
    (st : SimState H) (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSignD H F D q).run st)) :
    signCost H q st + waiting z.2.sess ≤
      waiting st.sess + if q.startsAttempt = true then 1 else 0 := by
  cases q with
  | start sid msg ctx =>
    change z ∈ support ((simSignD H F D (.start sid msg ctx)) st) at hz
    change 0 + waiting z.2.sess ≤ waiting st.sess + 1
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      dsimp only
      omega
    · obtain ⟨⟨c, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 := freshCmt_sess H st _ hw
      rw [support_pure, Set.mem_singleton_iff] at hz
      have hs' : ∃ x, z.2.sess = Function.update st.sess sid x :=
        ⟨_, by rw [hz]; exact congrArg (fun g => Function.update g sid _) h1⟩
      obtain ⟨x, hs'⟩ := hs'
      have h3 := waiting_update_le st.sess sid x
      rw [← hs'] at h3
      omega
  | next sid =>
    change z ∈ support ((simSignD H F D (.next sid)) st) at hz
    change 0 + waiting z.2.sess ≤ waiting st.sess + 1
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      dsimp only
      omega
    · split at hz
      · obtain ⟨⟨c, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have h1 := freshCmt_sess H st _ hw
        rw [support_pure, Set.mem_singleton_iff] at hz
        have hs' : ∃ x, z.2.sess = Function.update st.sess sid x :=
          ⟨_, by rw [hz]; exact congrArg (fun g => Function.update g sid _) h1⟩
        obtain ⟨x, hs'⟩ := hs'
        have h3 := waiting_update_le st.sess sid x
        rw [← hs'] at h3
        omega
      · rw [support_pure, Set.mem_singleton_iff] at hz
        have hs' : ∃ x, z.2.sess = Function.update st.sess sid x := ⟨_, by rw [hz]⟩
        obtain ⟨x, hs'⟩ := hs'
        have h3 := waiting_update_le st.sess sid x
        rw [← hs'] at h3
        omega
  | round2 sid cmt =>
    change z ∈ support ((simSignD H F D (.round2 sid cmt)) st) at hz
    change signCost H (.round2 sid cmt) st + waiting z.2.sess ≤ waiting st.sess + 0
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · rename_i k msg ctx n own hk hs
      have hc : signCost H (SignQuery.round2 sid cmt) st = 1 := by
        simp only [signCost, hs, hk, isCommitted, Option.isSome_some, and_self, ite_true]
      have hf : isCommitted (st.sess sid) = true := by rw [hs]; rfl
      rw [hc]
      split at hz
      · obtain ⟨d, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨⟨a, st2⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        have h2 := simHash_sess H _ _ _ hw
        rw [support_pure, Set.mem_singleton_iff] at hz
        have hs' : ∃ x, isCommitted x = false ∧ z.2.sess = Function.update st.sess sid x := by
          refine ⟨_, ?_, by
            rw [hz]
            exact congrArg (fun g => Function.update g sid _)
              ((foldl_writeAt_sess H _ _ _ _).trans h2)⟩
          rfl
        obtain ⟨x, hx, hs'⟩ := hs'
        have h3 := waiting_update_lt st.sess sid x hf hx
        rw [← hs'] at h3
        omega
      · obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        have hs' : ∃ x, isCommitted x = false ∧ z.2.sess = Function.update st.sess sid x := by
          refine ⟨_, ?_, by rw [hz]; rfl⟩
          rfl
        obtain ⟨x, hx, hs'⟩ := hs'
        have h3 := waiting_update_lt st.sess sid x hf hx
        rw [← hs'] at h3
        omega
    · rename_i hneg
      have hc : signCost H (SignQuery.round2 sid cmt) st = 0 := by
        unfold signCost
        dsimp only
        refine ite_eq_right_iff.2 fun hP => absurd hP ?_
        rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
        rcases hs : st.sess sid with _ | ⟨msg, ctx, n, ph⟩
        · rw [hs] at h1
          exact Bool.false_ne_true h1
        · cases ph with
          | committed own => exact hneg k msg ctx n own hk hs
          | revealed a b c d => rw [hs] at h1; exact Bool.false_ne_true h1
          | responded a b => rw [hs] at h1; exact Bool.false_ne_true h1
          | closed => rw [hs] at h1; exact Bool.false_ne_true h1
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hc, hz]
      dsimp only
      omega
  | round3 sid w =>
    change z ∈ support ((simSignD H F D (.round3 sid w)) st) at hz
    change 0 + waiting z.2.sess ≤ waiting st.sess + 0
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · obtain ⟨⟨ok, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 := simBase_sess H _ st _ hw
      have hs' : ∃ x, isCommitted x = false ∧ z.2.sess = Function.update st.sess sid x := by
        dsimp only at hz
        repeat' split at hz
        all_goals
          rw [support_pure, Set.mem_singleton_iff] at hz
          refine ⟨_, ?_, by rw [hz]; exact congrArg (fun g => Function.update g sid _) h1⟩
          rfl
      obtain ⟨x, hx, hs'⟩ := hs'
      have h3 := waiting_update_of_not st.sess sid x hx
      rw [← hs'] at h3
      omega
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      dsimp only
      omega
  | finish sid zz =>
    change z ∈ support ((simSignD H F D (.finish sid zz)) st) at hz
    change 0 + waiting z.2.sess ≤ waiting st.sess + 0
    unfold simSignD at hz
    dsimp only at hz
    split at hz
    · obtain ⟨⟨sig, st1⟩, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have h1 := simBase_sess H _ st _ hw
      rw [support_pure, Set.mem_singleton_iff] at hz
      have hs' : ∃ x, isCommitted x = false ∧ z.2.sess = Function.update st.sess sid x := by
        refine ⟨_, ?_, by rw [hz]; exact congrArg (fun g => Function.update g sid _) h1⟩
        rfl
      obtain ⟨x, hx, hs'⟩ := hs'
      have h3 := waiting_update_of_not st.sess sid x hx
      rw [← hs'] at h3
      omega
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      dsimp only
      omega

/-- No session waits where there is none. -/
theorem waiting_none {ι : Type} [Fintype ι] :
    waiting (fun _ : ι => (none : Option (SimSess S))) = 0 := by
  unfold waiting
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ h
  exact Bool.false_ne_true h

/-- **The same for a query of the adversary against the game with the piece.** -/
theorem simRunImpl_wait (short : S.Chal → S.Piece → Prop) (p : S.Piece)
    (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (realSim H F coin short p) t).run s)) :
    runCost H t s + waiting z.2.2.sess ≤
      waiting s.2.sess + if isIdealAttemptStart S t = true then 1 else 0 := by
  rcases t with (n | t) | q
  · change z ∈ support (flatSt <$> ((fun a => (a, s.2)) <$>
      (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [support_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    rw [hy]
    change 0 + waiting s.2.sess ≤ waiting s.2.sess + 0
    omega
  · change z ∈ support (flatSt <$> ((simHash H t).run s.2 >>= fun a =>
      pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    have h1 := simHash_sess H t s.2 w hw
    rw [hy]
    change 0 + waiting w.2.sess ≤ waiting s.2.sess + 0
    rw [h1]
    omega
  · change z ∈ support (flatSt <$> ((simSignD H F (fun _ => realDraw H F coin short p) q).run s.2 >>=
      fun a => pure ((a.1, s.1.after q), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact simSignD_wait H F _ q s.2 w hw

/-- **The hop of the factor over a run** (`Sim/Plan.md`, G9; the paper's Game 10). Under the
law of the response and for terms in range: for a program that starts at most `qS` attempts,
from a state in which `w` sessions wait for their `round2`, every event of the run against the
game with the piece is at most `(1 + ε / (M - 1)) ^ (K * (w + qS))` times as likely as in the
run against the simulator. -/
theorem g9_ratio {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (p : S.Piece)
    {α : Type} (oa : OracleComp (IdealSpec S) α) {qS : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isIdealAttemptStart S t = true) qS)
    (s₀ : SimTrack S × SimState H) :
    RatioLe ((simulateQ (simRunImpl (realSim H F coin short p)) oa).run s₀)
      ((simulateQ (simRunImpl (paperSim H F coin)) oa).run s₀)
      ((1 + T.eps / (T.M - 1)) ^ (S.slots * (waiting s₀.2.sess + qS))) :=
  g9_ratio_of_potential H F coin L hT p (fun s => waiting s.2.sess)
    (fun t s z hz => simRunImpl_wait H F coin short p t s z hz) oa hq s₀

/-- **The hop of the factor over a run, with the factor of the statement.** From a state in
which no session waits, the runs compare with `Terms.renyi T (K * qS)`. -/
theorem g9_ratio_renyi {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (p : S.Piece)
    {α : Type} (oa : OracleComp (IdealSpec S) α) {qS : ℕ}
    (hq : oa.IsQueryBoundP (fun t => isIdealAttemptStart S t = true) qS)
    (s₀ : SimTrack S × SimState H) (h0 : waiting s₀.2.sess = 0) :
    RatioLe ((simulateQ (simRunImpl (realSim H F coin short p)) oa).run s₀)
      ((simulateQ (simRunImpl (paperSim H F coin)) oa).run s₀)
      (T.renyi (slotSessions S qS)) := by
  refine (g9_ratio H F coin L hT p oa hq s₀).mono ?_
  rw [h0, zero_add]
  exact factor_pow_le_renyi hT.M_ge _

/-- **The game before the factor** (`Sim/Plan.md`, G8, without the flag of G7): the simulated
game for the simulator of this folder, with the slots of the second stage drawn with the
piece of the game. -/
noncomputable def g8Run (short : S.Chal → S.Piece → Prop) (A : IdealAdversary S) :
    ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (realSim H F coin short piece)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ })
  let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !v.2.failed)

/-- **The hop of the factor, for the games** (`Sim/Plan.md`, G9 and G10). Under the law of the
response and for terms in range, for an adversary within its budget of attempts: every event of
the game with the piece is at most `Terms.renyi T (K * qS)` times as likely as in the simulated
game of the statement for the simulator of this folder. -/
theorem g9_hop {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    RatioLe (g8Run H F coin short A) (simGame S (paperSim H F coin) A)
      (T.renyi (slotSessions S qS)) := by
  rw [simGame_paperSim_eq_simRun]
  unfold g8Run
  refine RatioLe.bind_right _ fun rho _ => RatioLe.bind_right _ fun z hz =>
    RatioLe.bind_right _ fun piece _ => ?_
  have h0 : waiting z.2.sess = 0 := by
    rw [simBase_sess H _ _ z hz]
    exact waiting_none
  exact RatioLe.bind_left (g9_ratio_renyi H F coin L hT piece _ (hA.1 _ _ _)
    (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }) h0) _

/-- **The hop of the factor, for a win.** The game with the piece is won at most
`Terms.renyi T (K * qS)` times as often as the simulated game of the statement. -/
theorem g9_win_le {T : Terms} {short : S.Chal → S.Piece → Prop}
    (L : RejLaw F T short coin) (hT : TermsSane T) (A : IdealAdversary S) {qS qRO : ℕ}
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g8Run H F coin short A}[b = true] ≤
      T.renyi (slotSessions S qS) * simAdvantage S (paperSim H F coin) A :=
  (g9_hop H F coin L hT A hA).prEvent_le _

end Group101Proof
