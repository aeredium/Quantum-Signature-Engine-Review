import Group101Proof.StepA.Sessions

/-!
# The bad event of step A puts one value on the list of the values drawn

`StepA/PlanRound2.md`, file 2 (the open goal G-b of `StepA/PlanRound1.md`). Under the two
separations `CmtMuApart H h` and `ChalMuTied H f`, for a value `tr`:

* `MuClean H tr st`: the table is clean under `tr`: the value read at every message-hash
  input under `tr` that the table holds is on the list `muSeen`, and two such inputs with one
  value are one input;
* `MuOk H f tr st`: the flag is up, or `f tr` is on `muSeen`, or the table is clean;
* `MuInv H f tr h st`: the key told, if any, has the value `tr` and the party `h`, and
  `MuOk` holds;
* `MuOk.draw`, `MuOk.write_other`, `MuOk.write_chal`, `MuOk.foldl_chal`, `MuOk.frame`: a drawn
  answer, a written answer at an input that is no message-hash input under `tr`, a written
  seed at a challenge input of a value that is on `muSeen`, and a change of the rest of the
  state keep `MuOk`;
* `simSign_muInv`, `paper_run_muInv`, `simLast_muInv`: every signing query, every query of
  the second stage, and the whole simulated game keep the invariant;
* `stepBad_mu`, `stepBadEnd_mu`: with the invariant, the flag down and no session on the pair
  of the forgery, `StepBad` puts `f tr` on `muSeen`; so in every outcome of the simulated
  game the bad event of step A implies that `f tr` is on `muSeen`.

The event proven is the one that G-b names. The commitment inputs are separated for the honest
party only, and the tie of the challenge inputs is used at the value `tr` of the key only.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (f : B64 → H.Mu) (tr : B64) (h : Party)

/-- **The table is clean under `tr`.** -/
structure MuClean (st : SimState H) : Prop where
  /-- The value read at a message-hash input under `tr` that the table holds was drawn. -/
  seen : ∀ m c a, st.tab (H.muIn tr m c) = some a → H.muRead tr m c a ∈ st.muSeen
  /-- Two message-hash inputs under `tr` with one value are one input. -/
  apart : ∀ m c a m' c' a', st.tab (H.muIn tr m c) = some a →
    st.tab (H.muIn tr m' c') = some a' → H.muRead tr m c a = H.muRead tr m' c' a' →
    m = m' ∧ c = c'

/-- The flag is up, or `f tr` is on the list of the values drawn, or the table is clean. -/
def MuOk (st : SimState H) : Prop :=
  st.failed = true ∨ f tr ∈ st.muSeen ∨ MuClean H tr st

/-- **The invariant of the bad event.** -/
structure MuInv (st : SimState H) : Prop where
  /-- The key told has the value `tr` and the party `h`. -/
  key : ∀ k, st.key = some k → k.tr = tr ∧ k.h = h
  /-- The flag, the value `f tr`, or a clean table. -/
  ok : MuOk H f tr st

variable {H f tr h}

/-! ## The elementary steps -/

/-- A state with the same table and the same list, whose flag is up when it was. -/
theorem MuOk.frame {st st' : SimState H} (hI : MuOk H f tr st) (ht : st'.tab = st.tab)
    (hm : st'.muSeen = st.muSeen) (hf : st.failed = true → st'.failed = true) :
    MuOk H f tr st' := by
  rcases hI with a | a | a
  · exact Or.inl (hf a)
  · exact Or.inr (Or.inl (by rw [hm]; exact a))
  · refine Or.inr (Or.inr ⟨fun m c x hx => ?_, fun m c x m' c' x' hx hx' e => ?_⟩)
    · rw [hm]
      exact a.seen m c x (by rw [← ht]; exact hx)
    · exact a.apart m c x m' c' x' (by rw [← ht]; exact hx) (by rw [← ht]; exact hx') e

/-- **A drawn answer keeps `MuOk`.** At a message-hash input under `tr` its value goes on the
list, and the flag is raised when the value was there. -/
theorem MuOk.draw (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H) (ht : st.tab t = none)
    (hI : MuOk H f tr st) : MuOk H f tr (drawAt H t u st) := by
  by_cases hf' : (drawAt H t u st).failed = true
  · exact Or.inl hf'
  by_cases hE' : f tr ∈ (drawAt H t u st).muSeen
  · exact Or.inr (Or.inl hE')
  have hsub : ∀ x ∈ st.muSeen, x ∈ (drawAt H t u st).muSeen := fun x hx => by
    change x ∈ (match H.muVal t u with
      | some m => m :: st.muSeen
      | none => st.muSeen)
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  rcases hI with a | a | a
  · exact absurd ((drawAt_ext t u st ht).flag a) hf'
  · exact absurd (hsub _ a) hE'
  have fact : ∀ m c x, (drawAt H t u st).tab (H.muIn tr m c) = some x →
      st.tab (H.muIn tr m c) = some x ∨
        (H.muIn tr m c = t ∧ H.muRead tr m c x ∈ (drawAt H t u st).muSeen ∧
          H.muRead tr m c x ∉ st.muSeen) := fun m c x hx => by
    rcases eq_or_ne (H.muIn tr m c) t with e | hne
    · subst e
      change (st.tab.cacheQuery (H.muIn tr m c) u) (H.muIn tr m c) = some x at hx
      rw [QueryCache.cacheQuery_self] at hx
      cases hx
      refine Or.inr ⟨rfl, ?_, fun hmem => hf' ?_⟩
      · change H.muRead tr m c x ∈ (match H.muVal (H.muIn tr m c) x with
          | some m => m :: st.muSeen
          | none => st.muSeen)
        rw [H.muVal_muIn]
        exact List.mem_cons_self
      · change ((st.failed || _) || (match H.muVal (H.muIn tr m c) x with
          | some m => decide (m ∈ st.muSeen)
          | none => false)) = true
        rw [H.muVal_muIn]
        simp only [hmem, decide_true, Bool.or_true]
    · change (st.tab.cacheQuery t u) (H.muIn tr m c) = some x at hx
      rw [QueryCache.cacheQuery_of_ne _ _ hne] at hx
      exact Or.inl hx
  refine Or.inr (Or.inr ⟨fun m c x hx => ?_, fun m c x m' c' x' hx hx' e => ?_⟩)
  · rcases fact m c x hx with h0 | ⟨-, h1, -⟩
    · exact hsub _ (a.seen m c x h0)
    · exact h1
  · rcases fact m c x hx with h0 | ⟨e0, -, hn0⟩ <;>
      rcases fact m' c' x' hx' with h1 | ⟨e1, -, hn1⟩
    · exact a.apart m c x m' c' x' h0 h1 e
    · exact absurd (by rw [← e]; exact a.seen m c x h0) hn1
    · exact absurd (by rw [e]; exact a.seen m' c' x' h1) hn0
    · exact (H.muIn_inj _ _ _ _ _ _ (e0.trans e1.symm)).2

/-- **A written answer at an input that is no message-hash input under `tr` keeps `MuOk`.** -/
theorem MuOk.write_other (t : S.ιRO) (u : S.roSpec.Range t) (st : SimState H)
    (hne : ∀ m c, H.muIn tr m c ≠ t) (hI : MuOk H f tr st) :
    MuOk H f tr (writeAt H t u st) := by
  rcases hI with a | a | a
  · refine Or.inl ?_
    change (st.failed || _) = true
    rw [a]
    rfl
  · exact Or.inr (Or.inl a)
  · refine Or.inr (Or.inr ⟨fun m c x hx => ?_, fun m c x m' c' x' hx hx' e => ?_⟩)
    · change (st.tab.cacheQuery t u) (H.muIn tr m c) = some x at hx
      rw [QueryCache.cacheQuery_of_ne _ _ (hne m c)] at hx
      exact a.seen m c x hx
    · change (st.tab.cacheQuery t u) (H.muIn tr m c) = some x at hx
      change (st.tab.cacheQuery t u) (H.muIn tr m' c') = some x' at hx'
      rw [QueryCache.cacheQuery_of_ne _ _ (hne m c)] at hx
      rw [QueryCache.cacheQuery_of_ne _ _ (hne m' c')] at hx'
      exact a.apart m c x m' c' x' hx hx' e

/-- **A written seed at a challenge input of a value that is on the list keeps `MuOk`**,
under `ChalMuTied`: if the input is a message-hash input under `tr`, the value is `f tr`. -/
theorem MuOk.write_chal (hT : ChalMuTied H f) (mu : H.Mu) (t : S.ιRO)
    (u : S.roSpec.Range t) (st : SimState H) (ht : ∃ hi, t = H.chalIn mu hi)
    (hmu : st.failed = true ∨ f tr ∈ st.muSeen ∨ mu ∈ st.muSeen) (hI : MuOk H f tr st) :
    MuOk H f tr (writeAt H t u st) := by
  by_cases hne : ∀ m c, H.muIn tr m c ≠ t
  · exact hI.write_other t u st hne
  · obtain ⟨m, c, e⟩ : ∃ m c, H.muIn tr m c = t := by
      by_contra hcon
      exact hne fun m c e => hcon ⟨m, c, e⟩
    obtain ⟨hi, ht⟩ := ht
    have emu : mu = f tr := hT mu hi tr m c (ht.symm.trans e.symm)
    rcases hmu with a | a | a
    · refine Or.inl ?_
      change (st.failed || _) = true
      rw [a]
      rfl
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inl ?_)
      rw [← emu]
      exact a

/-- Several seeds written at challenge inputs of a value that is on the list keep `MuOk`. -/
theorem MuOk.foldl_chal (hT : ChalMuTied H f) (mu : H.Mu) {β : Type} (l : List β)
    (g : β → S.ιRO) (u : (b : β) → S.roSpec.Range (g b))
    (hg : ∀ b, ∃ hi, g b = H.chalIn mu hi) (st : SimState H)
    (hmu : st.failed = true ∨ f tr ∈ st.muSeen ∨ mu ∈ st.muSeen) (hI : MuOk H f tr st) :
    MuOk H f tr (l.foldl (fun acc b => writeAt H (g b) (u b) acc) st) := by
  induction l generalizing st with
  | nil => exact hI
  | cons b l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (hI.write_chal hT mu (g b) (u b) st (hg b) hmu)
    rcases hmu with a | a | a
    · refine Or.inl ?_
      change (st.failed || _) = true
      rw [a]
      rfl
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr a)

/-! ## The hash queries -/

/-- A hash query of the simulator keeps `MuOk`. -/
theorem simHash_muOk (t : S.ιRO) (st : SimState H) (hI : MuOk H f tr st)
    (z : S.roSpec.Range t × SimState H) (hz : z ∈ support ((simHash H t).run st)) :
    MuOk H f tr z.2 := by
  cases ht : st.tab t with
  | some v =>
    rw [simHash_of_some H t st v ht] at hz
    rw [mem_pure_eq hz]
    exact hI
  | none =>
    rw [simHash_of_none H t st ht] at hz
    obtain ⟨v, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_pure_eq hz]
    exact hI.draw t v st ht

/-- One query on the simulator's oracles keeps `MuOk`. -/
theorem simBase_step_muOk (t : (unifSpec + S.roSpec).Domain) (st : SimState H)
    (hI : MuOk H f tr st) (z : (unifSpec + S.roSpec).Range t × SimState H)
    (hz : z ∈ support ((simBase H t).run st)) : MuOk H f tr z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hI
  · exact simHash_muOk t st hI z hz

/-- A public operation of the scheme on the simulator's oracles keeps `MuOk`. -/
theorem simBase_muOk {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (hI : MuOk H f tr st) (z : α × SimState H)
    (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) : MuOk H f tr z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simBase H) (MuOk H f tr) (fun t s hs w hw => simBase_step_muOk t s hs w hw) oa hI z hz

/-- A public operation of the scheme on the simulator's oracles keeps the invariant. -/
theorem simBase_muInv {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (st : SimState H)
    (hI : MuInv H f tr h st) (z : α × SimState H)
    (hz : z ∈ support ((simulateQ (simBase H) oa).run st)) : MuInv H f tr h z.2 :=
  ⟨fun k hk => hI.key k (by rw [← simBase_key H oa st z hz]; exact hk),
    simBase_muOk oa st hI.ok z hz⟩

/-! ## The signing queries -/

variable (F : RejShape S) (coin : ProbComp Bool)

/-- **Every signing query of the simulator keeps the invariant**, under the two
separations. -/
theorem simSign_muInv (hA : CmtMuApart H h) (hT : ChalMuTied H f) (q : SignQuery S)
    (st : SimState H) (hI : MuInv H f tr h st) (z : (signSpec S).Range q × SimState H)
    (hz : z ∈ support ((simSign H F coin q).run st)) : MuInv H f tr h z.2 := by
  change z ∈ support ((simSignD H F (fun _ => slotDraw H coin) q).run st) at hz
  refine ⟨fun k hk => hI.key k (by rw [← simSignD_key H F _ q st z hz]; exact hk), ?_⟩
  have hup : ∀ b : Bool, st.failed = true → (st.failed || b) = true := fun b hx => by
    rw [hx]
    rfl
  cases q with
  | start sid msg ctx =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_start_none F _ sid msg ctx st hs] at hz
      obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact hI.ok.frame rfl rfl (hup _)
    · rw [simSignD_start_some F _ sid msg ctx st v hs] at hz
      rw [mem_pure_eq hz]
      exact hI.ok
  | next sid =>
    rcases hs : st.sess sid with _ | v
    · rw [simSignD_next_none F _ sid st hs] at hz
      rw [mem_pure_eq hz]
      exact hI.ok
    · by_cases hlt : v.attempt < S.maxAttempts
      · rw [simSignD_next_some F _ sid st _ hs hlt] at hz
        obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact hI.ok.frame rfl rfl (hup _)
      · rw [simSignD_next_last F _ sid st _ hs hlt] at hz
        rw [mem_pure_eq hz]
        exact hI.ok.frame rfl rfl id
  | round2 sid cmt =>
    by_cases hc : ∃ k msg ctx n own, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .committed own⟩
    · obtain ⟨k, msg, ctx, n, own, hk, hs⟩ := hc
      obtain ⟨ek, eh⟩ := hI.key k hk
      subst ek
      subst eh
      have hpre : ∀ (ownW : Slot S → S.Rk) (rest : H.Rest),
          MuOk H f k.tr (r2Pre H k own cmt st ownW rest) := fun ownW rest => by
        unfold r2Pre
        exact (hI.ok.frame (st' := r2St0 k own cmt st) rfl rfl id).write_other _ _ _
          (fun m c e => hA _ _ _ _ _ e.symm)
      by_cases hnf : ∃ w1 w2,
          findVec H st k.tr (k.h + 1) (Function.update cmt k.h own (k.h + 1)) = some w1 ∧
          findVec H st k.tr (k.h + 2) (Function.update cmt k.h own (k.h + 2)) = some w2
      · obtain ⟨w1, w2, h1, h2⟩ := hnf
        rw [simSignD_round2_found H F _ sid cmt st k msg ctx n own w1 w2 hk hs h1 h2] at hz
        obtain ⟨d, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [round2Found_eq] at hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        have h1' := simHash_muOk _ _ (hpre (ownOf H F k d) rest) r hr
        have ha := (simHash_ext _ _ r hr).2
        have hmu : r.2.failed = true ∨ f k.tr ∈ r.2.muSeen ∨
            H.muRead k.tr msg ctx r.1 ∈ r.2.muSeen := by
          rcases h1' with a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr (a.seen msg ctx r.1 ha))
        obtain ⟨g, u, ph0, hg, e⟩ := r2Post_snd k msg ctx n own cmt sid w1 w2
          (fun s => (d s).1) (ownOf H F k d) (fun s => (d s).2.1) r
        rw [e]
        exact (h1'.foldl_chal hT _ (List.finRange S.slots) g u hg r.2 hmu).frame rfl rfl id
      · rw [simSignD_round2_lost H F _ sid cmt st k msg ctx n own hk hs hnf] at hz
        unfold round2Lost at hz
        obtain ⟨m, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        obtain ⟨rest, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_pure_eq hz]
        exact (hpre (fun s => S.commit k.rho (m s)) rest).frame rfl rfl id
    · rw [simSignD_round2_none H F _ sid cmt st hc] at hz
      rw [mem_pure_eq hz]
      exact hI.ok
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts found ownW z, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .revealed cmts found ownW z⟩
    · obtain ⟨k, msg, ctx, n, cmts, found, ownW, z0, hk, hs⟩ := hc
      rw [simSignD_round3_some F _ sid w st k msg ctx n cmts found ownW z0 hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨-, e1, -, e2, -, e3⟩ := r3After_shape F sid msg ctx n found _ z0 r z hz
      exact (simBase_muOk _ st hI.ok r hr).frame e1 e2 e3
    · rw [simSignD_round3_none F _ sid w st hc] at hz
      rw [mem_pure_eq hz]
      exact hI.ok
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, st.key = some k ∧
        st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [simSignD_finish_some F _ sid zz st k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact (simBase_muOk _ st hI.ok r hr).frame rfl rfl id
    · rw [simSignD_finish_none F _ sid zz st hc] at hz
      rw [mem_pure_eq hz]
      exact hI.ok

/-- **Every query of the second stage keeps the invariant**, under the two separations. -/
theorem paper_run_muInv (hA : CmtMuApart H h) (hT : ChalMuTied H f) (t : (IdealSpec S).Domain)
    (s : SimTrack S × SimState H) (hI : MuInv H f tr h s.2)
    (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (paperSim H F coin) t).run s)) : MuInv H f tr h z.2.2 := by
  rcases t with t | q
  · have hz' : z ∈ support ((fun a : (unifSpec + S.roSpec).Range t × SimState H =>
        ((a.1, (s.1, a.2)) : (unifSpec + S.roSpec).Range t × (SimTrack S × SimState H))) <$>
        (simBase H t).run s.2) := by
      rw [← paper_run_inl H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    exact ⟨fun k hk => hI.key k (by
      rw [← (simBase_step_ext t s.2 a ha).key]
      exact hk), simBase_step_muOk t s.2 hI.ok a ha⟩
  · have hz' : z ∈ support ((fun a : (signSpec S).Range q × SimState H =>
        ((a.1, (s.1.after q, a.2)) : (signSpec S).Range q × (SimTrack S × SimState H))) <$>
        (simSign H F coin q).run s.2) := by
      rw [← paper_run_inr H F coin]
      exact hz
    rw [support_map] at hz'
    obtain ⟨a, ha, rfl⟩ := hz'
    exact simSign_muInv F coin hA hT q s.2 hI a ha

/-! ## The end of the simulated game -/

/-- **The invariant holds at the end of the simulated game**, under the two separations, for
the value `tr` of the key of the game and the honest party of the adversary. -/
theorem simLast_muInv (A : IdealAdversary S) (hA : CmtMuApart H A.honest)
    (hT : ChalMuTied H f) (rho : B32) (t : S.Rk)
    (w : Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H))
    (hw : w ∈ support (simLast H F coin A rho t)) :
    MuInv H f (S.trOf (S.publicKey rho t)) A.honest w.2.2 := by
  unfold simLast at hw
  obtain ⟨z, hz, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have hi : MuOk H f (S.trOf (S.publicKey rho t)) (SimState.init H) :=
    Or.inr (Or.inr ⟨fun _ _ _ hx => (by cases hx), fun _ _ _ _ _ _ hx => (by cases hx)⟩)
  have hz' := simBase_muOk _ _ hi z hz
  have h0 : MuInv H f (S.trOf (S.publicKey rho t)) A.honest
      ({ z.2 with key := some (stepKey A rho t z.1.1) } : SimState H) :=
    ⟨fun k hk => by
      cases hk
      exact ⟨rfl, rfl⟩, hz'.frame rfl rfl id⟩
  have hy' := OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (paperSim H F coin))
    (fun s : SimTrack S × SimState H => MuInv H f (S.trOf (S.publicKey rho t)) A.honest s.2)
    (fun q s hs z hz => paper_run_muInv F coin hA hT q s hs z hz) _ h0 y hy
  exact simBase_muInv _ _ hy' v hv

/-- **With the invariant, the bad event puts `f tr` on the list.** Under the two
separations, in a state that has the invariant, whose flag is down, and none of whose
sessions has the pair of the forgery: `StepBad` implies that `f tr` is on `muSeen`. -/
theorem stepBad_mu (hA : CmtMuApart H h) (hT : ChalMuTied H f) (st : SimState H)
    (hI : MuInv H f tr h st) (msg : S.Msg) (ctx : S.Ctx) (hb : StepBad H msg ctx st)
    (hf : st.failed = false)
    (hs : ∀ sid m c n ph, st.sess sid = some ⟨m, c, n, ph⟩ → (m, c) ≠ (msg, ctx)) :
    f tr ∈ st.muSeen := by
  obtain ⟨k, hk, hb⟩ := hb
  obtain ⟨ek, eh⟩ := hI.key k hk
  subst ek
  subst eh
  rcases hI.ok with a | a | a
  · rw [hf] at a
    cases a
  · exact a
  rcases hb with hw | ⟨sid, msg', ctx', n, ph, a1, a2, hs1, ha1, ha2, e⟩
  · obtain ⟨k', hk', hw⟩ := hw
    have ek : k' = k := Option.some.inj (hk'.symm.trans hk)
    subst ek
    rcases hw with ⟨w, e⟩ | ⟨sid, msg', ctx', n, ph, a', hi, -, ha', e⟩
    · exact absurd e.symm (hA _ _ _ _ _)
    · have emu := hT _ hi k'.tr msg ctx e.symm
      rw [← emu]
      exact a.seen msg' ctx' a' ha'
  · obtain ⟨e1, e2⟩ := a.apart msg ctx a1 msg' ctx' a2 ha1 ha2 e
    exact absurd (by rw [e1, e2]) (hs sid msg' ctx' n ph hs1)

/-- **In every outcome of the simulated game, the bad event of step A implies that `f tr` is
on the list of the values drawn** (the open goal G-b of `StepA/PlanRound1.md`), under
`CmtMuApart` for the honest party of the adversary and `ChalMuTied`. -/
theorem stepBadEnd_mu (A : IdealAdversary S) (hA : CmtMuApart H A.honest)
    (hT : ChalMuTied H f) (rho : B32) (t : S.Rk)
    (w : Bool × (((S.Msg × S.Ctx × S.Sig) × SimTrack S) × SimState H))
    (hw : w ∈ support (simLast H F coin A rho t)) (hb : StepBadEnd H w) :
    f (S.trOf (S.publicKey rho t)) ∈ w.2.2.muSeen :=
  stepBad_mu hA hT w.2.2 (simLast_muInv F coin A hA hT rho t w hw) _ _ hb.2.2 hb.1
    fun sid m c n ph hs e => hb.2.1 (by
      rw [← e]
      exact simLast_sess_signed H F coin A rho t w hw sid m c n ph hs)

end Group101Proof
