import Group101Proof.StepA.AskCount

/-!
# The bad event of step A, bounded

`StepA/PlanRound2.md`, file 4 (the open goal G-c of `StepA/PlanRound1.md`). A stated value `m`
of the message hash is put on the list `muSeen` only by a drawn answer, and a drawn answer is
read as `m` with probability at most `1 / 2^512` (`EntropyLaw.mu_guess`). Every drawn answer
puts its input on the list of the inputs asked. So the potential of a state is the number of
inputs that may still be asked, times `1 / 2^512`, as in `Sim/G5Mu.lean`.

* `potE`, `MuHit`, `AskDead`: the potential, the event that `m` is on the list, and the state
  whose list of inputs is longer than `L`;
* `simHash_badE`, `simBase_run_badE`, `simSign_badE`, `paper_run_badE`, `simLast_badE`: the
  cost of every step of the simulated game against the potential;
* `simLast_mu_cut`: in the runs that end with at most `L` inputs asked, `m` is on the list
  with probability at most `L / 2^512`, under `EntropyLaw` and `HashCostBound`;
* `simLast_mu_le`: under `EntropyLaw`, `HashCostBound`, `SimBudget`, in a scheme with a slot,
  for an adversary bounded as the lemma asks: `m` is on the list at the end of the simulated
  game with probability at most `qROs / 2^512`;
* `stepBadEnd_le`: with the two separations `CmtMuApart` for the honest party and
  `ChalMuTied`, the bad event of step A has probability at most `qROs / 2^512`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **The potential**: what the answers still to be drawn may cost, when the list of the
inputs asked is to hold at most `L` inputs in all. -/
noncomputable def potE (L : ℕ) (st : SimState H) : ℝ≥0∞ :=
  ((L - st.asked.length : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹

variable {H}

/-- The value `m` is on the list of the values of the message hash drawn. -/
def MuHit (m : H.Mu) (st : SimState H) : Prop := m ∈ st.muSeen

/-- A state that is out of the count: the list of the inputs asked is longer than `L`. -/
def AskDead (L : ℕ) (st : SimState H) : Prop := L < st.asked.length

/-- A longer list of the inputs asked has a smaller potential. -/
theorem potE_mono (L : ℕ) {st st' : SimState H} (h : st.asked.length ≤ st'.asked.length) :
    potE H L st' ≤ potE H L st :=
  mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left h L)) le_rfl

/-- **A program that puts nothing on the list `muSeen` and does not shorten the list of the
inputs asked costs nothing.** -/
theorem badE_of_same (m : H.Mu) (L : ℕ) {α : Type} (st : SimState H) (hs : ¬MuHit m st)
    (mx : ProbComp (α × SimState H))
    (h : ∀ z ∈ support mx, z.2.muSeen = st.muSeen ∧ st.asked.length ≤ z.2.asked.length) :
    BadLe (potE H L) (MuHit m) (AskDead (H := H) L) mx (potE H L st) :=
  BadLe.of_safe _ _ fun z hz => Or.inr ⟨fun hc => hs (by
    unfold MuHit at hc ⊢
    rwa [(h z hz).1] at hc), potE_mono L (h z hz).2⟩

/-- **A hash query of the simulator costs at most the potential**, under `EntropyLaw`. -/
theorem simHash_badE (hE : EntropyLaw H) (m : H.Mu) (L : ℕ) (t : S.ιRO) (st : SimState H)
    (hs : ¬MuHit m st) :
    BadLe (potE H L) (MuHit m) (AskDead (H := H) L) ((simHash H t).run st) (potE H L st) := by
  rcases h : st.tab t with _ | u
  · rw [simHash_of_none H t st h]
    by_cases hlt : st.asked.length < L
    · refine BadLe.draw _ (fun u => (u, drawAt H t u st)) (fun u => H.muVal t u = some m)
        ((2 : ℝ≥0∞) ^ 512)⁻¹
        (((L - (st.asked.length + 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) _
        (hE.mu_guess t m) (fun u _ hnp => Or.inr ⟨fun hc => ?_, ?_⟩) ?_
      · change m ∈ (match H.muVal t u with
          | some x => x :: st.muSeen
          | none => st.muSeen) at hc
        rcases hm : H.muVal t u with _ | x
        · rw [hm] at hc
          exact hs hc
        · rw [hm] at hc
          rcases List.mem_cons.1 hc with e | hc'
          · exact hnp (by rw [hm, e])
          · exact hs hc'
      · exact le_of_eq rfl
      · unfold potE
        have e : L - st.asked.length = (L - (st.asked.length + 1)) + 1 := by omega
        rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact le_of_eq (add_comm _ _)
    · refine BadLe.of_safe _ _ fun z hz => Or.inl ?_
      obtain ⟨u, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      change L < (t :: st.asked).length
      rw [List.length_cons]
      omega
  · rw [simHash_of_some H t st u h]
    exact badE_of_same m L st hs _ fun z hz => by
      rw [mem_pure_eq hz]
      exact ⟨rfl, le_refl _⟩

/-- One query on the simulator's oracles costs at most the potential. -/
theorem simBase_step_badE (hE : EntropyLaw H) (m : H.Mu) (L : ℕ)
    (t : (unifSpec + S.roSpec).Domain) (st : SimState H) (hs : ¬MuHit m st) :
    BadLe (potE H L) (MuHit m) (AskDead (H := H) L) ((simBase H t).run st) (potE H L st) := by
  rcases t with n | t
  · refine badE_of_same m L st hs _ fun z hz => ?_
    change z ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact ⟨rfl, le_refl _⟩
  · exact simHash_badE hE m L t st hs

/-- **A public operation of the scheme on the simulator's oracles costs at most the
potential.** -/
theorem simBase_run_badE (hE : EntropyLaw H) (m : H.Mu) (L : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H) (hs : ¬MuHit m st) :
    BadLe (potE H L) (MuHit m) (AskDead (H := H) L) ((simulateQ (simBase H) oa).run st)
      (potE H L st) :=
  BadLe.simulateQ_run (simBase H) (fun t s hs _ => simBase_step_badE hE m L t s hs)
    (fun t s hd z hz => lt_of_lt_of_le hd (simBase_step_asked_mono t s z hz)) oa st hs

/-- What a `round2` does after the message hash puts nothing on the list `muSeen`. -/
theorem r2Post_muSeen (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) :
    (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2.muSeen = r.2.muSeen := by
  obtain ⟨g, u, ph, -, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2 seed ownW zf r
  rw [e]
  exact foldl_writeAt_muSeen (List.finRange S.slots) g u r.2

/-- What a `round2` does after the message hash does not shorten the list of the inputs
asked. -/
theorem r2Post_asked_mono (k : SimKey S) (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (own : B32)
    (cmt : Party → B32) (sid : B32) (w1 w2 : Slot S → S.Rk) (seed : Slot S → H.Seed)
    (ownW : Slot S → S.Rk) (zf : Slot S → Option S.Mask)
    (r : S.roSpec.Range (H.muIn k.tr msg ctx) × SimState H) :
    r.2.asked.length ≤ (r2Post H k msg ctx n own cmt sid w1 w2 seed ownW zf r).2.asked.length := by
  obtain ⟨g, u, ph, -, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2 seed ownW zf r
  rw [e]
  exact Nat.le_trans (Nat.le_add_right _ _)
    (le_of_eq (foldl_writeAt_asked (List.finRange S.slots) g u r.2).symm)

variable (F : RejShape S) (coin : ProbComp Bool)

/-- **A signing query of the simulator costs at most the potential**, under `EntropyLaw`. -/
theorem simSign_badE (hE : EntropyLaw H) (m : H.Mu) (L : ℕ) (q : SignQuery S)
    (st : SimState H) (hs : ¬MuHit m st) :
    BadLe (potE H L) (MuHit m) (AskDead (H := H) L) ((simSign H F coin q).run st)
      (potE H L st) := by
  change BadLe _ _ _ ((simSignD H F (fun _ => slotDraw H coin) q).run st) _
  cases q with
  | start sid msg ctx =>
    rcases hss : st.sess sid with _ | v
    · rw [simSignD_start_none F _ sid msg ctx st hss]
      exact badE_of_same m L st hs _ fun z hz => by
        obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩
    · rw [simSignD_start_some F _ sid msg ctx st v hss]
      exact badE_of_same m L st hs _ fun z hz => by
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩
  | next sid =>
    rcases hss : st.sess sid with _ | v
    · rw [simSignD_next_none F _ sid st hss]
      exact badE_of_same m L st hs _ fun z hz => by
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩
    · by_cases hlt : v.attempt < S.maxAttempts
      · rw [simSignD_next_some F _ sid st _ hss hlt]
        exact badE_of_same m L st hs _ fun z hz => by
          obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          rw [mem_pure_eq hz]
          exact ⟨rfl, le_refl _⟩
      · rw [simSignD_next_last F _ sid st _ hss hlt]
        exact badE_of_same m L st hs _ fun z hz => by
          rw [mem_pure_eq hz]
          exact ⟨rfl, le_refl _⟩
  | round2 sid cmt =>
    by_cases hcs : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hss⟩ := hcs
      by_cases hnf : ∃ w1 w2,
          findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
      · obtain ⟨w1, w2, h1, h2⟩ := hnf
        rw [simSignD_round2_found H F _ sid cmt st k msg ctx n own w1 w2 hk hss h1 h2]
        refine BadLe.bind_pre _ fun d _ => ?_
        rw [round2Found_eq]
        refine BadLe.bind_pre _ fun rest _ => ?_
        have hpre : ¬MuHit m (r2Pre H k own cmt st (ownOf H F k d) rest) := hs
        have hmono : st.asked.length ≤ (r2Pre H k own cmt st (ownOf H F k d) rest).asked.length :=
          Nat.le_succ _
        refine BadLe.bind ((simHash_badE hE m L _ _ hpre).mono (potE_mono L hmono))
          (fun r _ hb => ?_) (fun r hd w hw => ?_)
        · exact badE_of_same m L r.2 hb _ fun z hz => by
            rw [mem_pure_eq hz]
            exact ⟨r2Post_muSeen k msg ctx n own cmt sid w1 w2 _ _ _ r,
              r2Post_asked_mono k msg ctx n own cmt sid w1 w2 _ _ _ r⟩
        · rw [mem_pure_eq hw]
          exact lt_of_lt_of_le hd (r2Post_asked_mono k msg ctx n own cmt sid w1 w2 _ _ _ r)
      · rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hss hnf]
        unfold round2Lost
        refine BadLe.bind_pre _ fun mk _ => ?_
        refine BadLe.bind_pre _ fun rest _ => ?_
        exact badE_of_same m L st hs _ fun z hz => by
          rw [mem_pure_eq hz]
          exact ⟨rfl, Nat.le_succ _⟩
    · rw [simSignD_round2_none H F _ sid cmt st hcs]
      exact badE_of_same m L st hs _ fun z hz => by
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩
  | round3 sid w =>
    by_cases hcs : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hss⟩ := hcs
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hss]
      refine BadLe.bind (simBase_run_badE hE m L _ st hs) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · exact badE_of_same m L r.2 hb _ fun z hz => by
          obtain ⟨-, -, ea, em, -, -⟩ := r3After_shape F sid msg ctx n found _ z0 r z hz
          exact ⟨em, le_of_eq (by rw [ea])⟩
      · obtain ⟨-, -, ea, -, -, -⟩ := r3After_shape F sid msg ctx n found _ z0 r w' hw'
        change L < w'.2.asked.length
        rw [ea]
        exact hd
    · rw [simSignD_round3_none F _ sid w st hcs]
      exact badE_of_same m L st hs _ fun z hz => by
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩
  | finish sid zz =>
    by_cases hcs : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hss⟩ := hcs
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hss]
      refine BadLe.bind (simBase_run_badE hE m L _ st hs) (fun r _ hb => ?_)
        (fun r hd w' hw' => ?_)
      · exact badE_of_same m L r.2 hb _ fun z hz => by
          rw [mem_pure_eq hz]
          exact ⟨rfl, le_refl _⟩
      · rw [mem_pure_eq hw']
        exact hd
    · rw [simSignD_finish_none F _ sid zz st hcs]
      exact badE_of_same m L st hs _ fun z hz => by
        rw [mem_pure_eq hz]
        exact ⟨rfl, le_refl _⟩

/-- **One query of the second stage costs at most the potential.** -/
theorem paper_run_badE (hE : EntropyLaw H) (m : H.Mu) (L : ℕ) (t : (IdealSpec S).Domain)
    (s : SimTrack S × SimState H) (hs : ¬MuHit m s.2) :
    BadLe (fun s : SimTrack S × SimState H => potE H L s.2)
      (fun s : SimTrack S × SimState H => MuHit m s.2)
      (fun s : SimTrack S × SimState H => AskDead L s.2)
      ((simRunImpl (paperSim H F coin) t).run s) (potE H L s.2) := by
  rcases t with t | q
  · rw [paper_run_inl]
    exact (simBase_step_badE hE m L t s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)
  · rw [paper_run_inr]
    exact (simSign_badE F coin hE m L q s.2 hs).map _ (fun _ h => h) (fun _ => le_refl _)
      (fun _ h => h)

variable (H)

/-- **The simulated game with its last state costs at most the potential of its first
state.** -/
theorem simLast_badE (hE : EntropyLaw H) {c : HashCost} (hc : HashCostBound S c) (m : H.Mu)
    (L : ℕ) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    BadLe (fun s : ((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H => potE H L s.2)
      (fun s : ((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H => MuHit m s.2)
      (fun s : ((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H => AskDead L s.2)
      (simLast H F coin A rho t) (potE H L (SimState.init H)) := by
  have hstep : ∀ (q : (IdealSpec S).Domain) (s : SimTrack S × SimState H), AskDead L s.2 →
      ∀ z ∈ support ((simRunImpl (paperSim H F coin) q).run s), AskDead L z.2.2 :=
    fun q s hd z hz => lt_of_lt_of_le hd (paper_run_askCount F coin hc q s z hz).2
  unfold simLast
  refine BadLe.bind (simBase_run_badE hE m L _ (SimState.init H)
    (fun hx => List.not_mem_nil hx)) (fun z _ hb => ?_) (fun z hd w hw => ?_)
  · have hrun := BadLe.simulateQ_run (U := fun s : SimTrack S × SimState H => potE H L s.2)
      (bad := fun s : SimTrack S × SimState H => MuHit m s.2)
      (dead := fun s : SimTrack S × SimState H => AskDead L s.2)
      (simRunImpl (paperSim H F coin)) (fun q s hs _ => paper_run_badE F coin hE m L q s hs)
      hstep (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))
      ((⟨[], []⟩ : SimTrack S), ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H))
      hb
    refine BadLe.bind (hrun.mono (le_of_eq rfl)) (fun y _ hby => ?_) (fun y hd w hw => ?_)
    · exact (simBase_run_badE hE m L _ y.2.2 hby).map _ (fun _ h => h) (fun _ => le_refl _)
        (fun _ h => h)
    · rw [support_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact lt_of_lt_of_le hd (simBase_asked_mono _ _ v hv)
  · obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h1 := OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
      (simRunImpl (paperSim H F coin)) (fun s : SimTrack S × SimState H => AskDead L s.2)
      hstep (A.main z.1.2 (t - otherSum A z.1.1) (S.publicKey rho t))
      (s₀ := ((⟨[], []⟩ : SimTrack S),
        ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H))) hd y hy
    exact lt_of_lt_of_le h1 (simBase_asked_mono _ _ v hv)

/-- **The value `m` on the list, in a run whose list of inputs has at most `L` entries**: at
the end of the simulated game, with probability at most `L / 2^512`. Under `EntropyLaw`; the
bound `HashCostBound` is used only to read the steps. -/
theorem simLast_mu_cut (hE : EntropyLaw H) {c : HashCost} (hc : HashCostBound S c) (m : H.Mu)
    (L : ℕ) (A : IdealAdversary S) (rho : B32) (t : S.Rk) :
    Pr{let w ← simLast H F coin A rho t}[m ∈ w.2.2.muSeen ∧ w.2.2.asked.length ≤ L] ≤
      (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  have h := simLast_badE H F coin hE hc m L A rho t
    (fun w => (pure (m ∈ w.2.2.muSeen ∧ w.2.2.asked.length ≤ L) : ProbComp Prop))
    (fun w hd => prEvent_pure_false fun hp => absurd hp.2 (not_le.2 hd))
    (fun w _ hb => le_of_eq_of_le (prEvent_pure_false fun hp => hb hp.1) zero_le)
  rw [map_eq_bind_pure_comp]
  refine le_trans h (le_of_eq ?_)
  change ((L - 0 : ℕ) : ℝ≥0∞) * _ = _
  rw [Nat.sub_zero]

/-- **A stated value of the message hash is on the list of the values drawn at the end of the
simulated game with probability at most `qROs / 2^512`** (the open goal G-c of
`StepA/PlanRound1.md`). Under `EntropyLaw`, `HashCostBound` and `SimBudget`, in a scheme with
a slot, for an adversary that starts at most `qS` attempts and asks the hash functions at most
`qRO` times. -/
theorem simLast_mu_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) (rho : B32) (t : S.Rk) (m : H.Mu) :
    Pr{let w ← simLast H F coin A rho t}[m ∈ w.2.2.muSeen] ≤
      (qROs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ :=
  le_trans (prEvent_mono_of_support _ _ _ fun w hw hm =>
    ⟨hm, simLast_asked_le H F coin hK hc hb A hA rho t w hw⟩)
    (simLast_mu_cut H F coin hE hc m qROs A rho t)

variable {H}

/-- **The bad event of step A on a seed and a vector**: with probability at most
`qROs / 2^512`, under the two separations and the premises of the count. -/
theorem stepBadEnd_one_le {f : B64 → H.Mu} (hT : ChalMuTied H f) (hE : EntropyLaw H)
    (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (hAp : CmtMuApart H A.honest) (rho : B32) (t : S.Rk) :
    Pr{let w ← simLast H F coin A rho t}[StepBadEnd H w] ≤
      (qROs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ :=
  le_trans (prEvent_mono_of_support _ _ _ fun w hw hbad =>
    stepBadEnd_mu F coin A hAp hT rho t w hw hbad)
    (simLast_mu_le H F coin hE hK hc hb A hA rho t (f (S.trOf (S.publicKey rho t))))

/-- **The bad event of step A is bounded.** Under `ChalMuTied H f`, `EntropyLaw`,
`HashCostBound` and `SimBudget`, in a scheme with a slot, for an adversary that starts at most
`qS` attempts and asks the hash functions at most `qRO` times, and whose honest party has its
commitment inputs apart from the message-hash inputs (`CmtMuApart`): the bad event at the end
of the simulated game on a uniform key has probability at most `qROs / 2^512`. -/
theorem stepBadEnd_le {f : B64 → H.Mu} (hT : ChalMuTied H f) (hE : EntropyLaw H)
    (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (hAp : CmtMuApart H A.honest) :
    Pr{let w ← simLastSum H F coin A}[StepBadEnd H w] ≤ (qROs : ℝ≥0∞) / 2 ^ 512 := by
  rw [div_eq_mul_inv]
  unfold simLastSum
  rw [map_bind]
  refine prEvent_bind_le_const _ _ _ fun rho _ => ?_
  rw [map_bind]
  refine prEvent_bind_le_const _ _ _ fun t _ => ?_
  exact stepBadEnd_one_le F coin hT hE hK hc hb A hA hAp rho t

end Group101Proof
