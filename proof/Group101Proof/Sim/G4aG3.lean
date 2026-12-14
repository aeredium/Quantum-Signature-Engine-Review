import Group101Proof.Sim.G4aEager

/-!
# The game G4a is the game G3

`Sim/Plan.md`, section 5, game G4, the route for the comparison, step (i). The game G4a
gives every event that does not read the answers kept the probability that the game G3
gives it (`g4a_eq_g3`), and so the event "won with the flag down" (`g4a_good_eq_g3`).

Two steps.

* The `round2` of G4a draws the seeds of all slots first; it has the law of the `round2` that
  draws each seed when its slot is handled (`round2A_law`), and the argument is made on that
  one.
* The answers that G4a keeps at a `round2` may be left out (`game4a_side`). What follows a
  `round2` does not change, in probability, by a uniform answer kept at an input that is
  not held (`Robust`): that is `Eager.drop` over the rest of the run
  (`sim4a_run_eager`), and the event at the end does not read the answers kept. An answer
  of the message hash asked beside the table and a seed kept are such answers
  (`sideAsk_drop`, `keepSeed_drop` by `prEvent_seedAns`, `keepSeeds_drop`,
  `sideStep_drop`), so the run with them and the run without them give the same
  probability to what follows (`sim4a_side_run`, by induction on the program of the
  adversary).
* The game that keeps nothing is the game G3 (`game4a_false_eq`): no answer is ever kept
  (`sign3_pend`, `Base3.pend`), and with no answer kept every step of the one is the step
  of the other (`base4a_empty`, `sign4a_empty`).

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## A uniform answer kept at an input that is not held changes nothing -/

/-- **What follows does not change by a uniform answer kept at an input that is not
held.** -/
def Robust (K : G3St H → ProbComp Prop) : Prop :=
  ∀ (t : S.ιRO) (y : G3St H), y.heldAt t = false →
    prEvent (($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u => K (y.putP t u)) =
      prEvent (K y)

variable {H}

/-- A seed kept may be left out. -/
theorem keepSeed_drop {K : G3St H → ProbComp Prop} (hK : Robust H K) (mu : H.Mu) (hi : H.High)
    (y : G3St H) : prEvent (keepSeed H mu hi y >>= fun r => K r.2) = prEvent (K y) := by
  unfold keepSeed G3St.keepAt
  rw [bind_assoc]
  simp only [pure_bind]
  rcases h : y.heldAt (H.chalIn mu hi) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (prEvent_seedAns H mu hi fun u => K (y.putP (H.chalIn mu hi) u)).trans
      (hK (H.chalIn mu hi) y h)
  · simp only [↓reduceIte]
    exact OracleComp.prEvent_bind_const _ _

/-- The seeds of the slots kept may be left out. -/
theorem keepSeeds_drop {K : G3St H → ProbComp Prop} (hK : Robust H K) (mu : H.Mu)
    (ws : Party → Slot S → S.Rk) (l : List (Slot S)) :
    ∀ y : G3St H, prEvent (keepSeeds H mu ws l y >>= fun r => K r.2) = prEvent (K y) := by
  induction l with
  | nil =>
    intro y
    change prEvent ((pure ((), y) : ProbComp (Unit × G3St H)) >>= fun r => K r.2) = _
    rw [pure_bind]
  | cons s l ih =>
    intro y
    change prEvent ((keepSeed H mu (H.high (ws 0 s + ws 1 s + ws 2 s)) y >>= fun r =>
      keepSeeds H mu ws l r.2) >>= fun r => K r.2) = _
    rw [bind_assoc]
    exact (OracleComp.prEvent_bind_congr_of_support _ _ (fun r => K r.2)
      fun r _ => ih r.2).trans (keepSeed_drop hK mu _ y)

/-- An answer asked beside the table may be left out, when the answer is not used. -/
theorem sideAsk_drop {K : G3St H → ProbComp Prop} (hK : Robust H K) (t : S.ιRO) (y : G3St H) :
    prEvent (sideAsk H t y >>= fun a => K a.2) = prEvent (K y) := by
  rcases h1 : y.g.st.tab t with _ | u
  · rcases h2 : y.g.pend t with _ | u
    · rw [sideAsk_fresh H t y h1 h2, bind_assoc]
      simp only [pure_bind]
      refine hK t y ?_
      unfold G3St.heldAt
      rw [h1, h2]
      rfl
    · rw [sideAsk_pend H t y u h1 h2, pure_bind]
  · rw [sideAsk_tab H t y u h1, pure_bind]

/-- **What G4a adds at a `round2` may be left out.** -/
theorem sideStep_drop {K : G3St H → ProbComp Prop} (hK : Robust H K) (sid : B32)
    (o : Option (Slot S → S.Rk)) (y : G3St H) :
    prEvent (sideStep H sid o y >>= fun r => K r.2) = prEvent (K y) := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStep_found H sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf, bind_assoc]
    exact (OracleComp.prEvent_bind_congr_of_support _ _ (fun a => K a.2)
      fun a _ => keepSeeds_drop hK _ ws _ a.2).trans (sideAsk_drop hK _ y)
  · rw [sideStep_else H sid o y hc, pure_bind]

variable (H)

theorem sideTail_true (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    sideTail H true sid o y = sideStep H sid o y >>= fun r => pure (o, r.2) := by
  unfold sideTail
  rw [ite_eq_left rfl]

theorem sideTail_false (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) :
    sideTail H false sid o y = pure (o, y) := by
  unfold sideTail
  rw [ite_eq_right Bool.false_ne_true]

/-- **The `round2` query with and without what G4a adds**, for what follows. -/
theorem round2_side (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (Φt Φf : Option (Slot S → S.Rk) × G3St H → ProbComp Prop)
    (h1 : ∀ a, prEvent (Φt a) = prEvent (Φf a)) (h2 : ∀ o, Robust H (fun y' => Φf (o, y'))) :
    prEvent (sign4a H true p (.round2 sid cmt) y >>= Φt) =
      prEvent (sign4a H false p (.round2 sid cmt) y >>= Φf) := by
  refine (round2A_law H p sid cmt y Φt).trans ?_
  change prEvent ((core2 H p sid cmt y >>= fun w => sideTail H true sid w.1 w.2) >>= Φt) =
    prEvent ((core2 H p sid cmt y >>= fun w => sideTail H false sid w.1 w.2) >>= Φf)
  rw [bind_assoc, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  rw [sideTail_true, sideTail_false, bind_assoc, pure_bind]
  simp only [pure_bind]
  exact (OracleComp.prEvent_bind_congr_of_support _ _ (fun r => Φf (w.1, r.2))
    fun r _ => h1 (w.1, r.2)).trans (sideStep_drop (h2 w.1) sid w.1 w.2)

/-- **The second stage with and without what G4a adds at `round2`**, for what follows, when
what follows does not change by a uniform answer kept at an input that is not held. -/
theorem sim4a_side_run (p : S.Piece) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec + signSpec S) α) :
    ∀ (s : SimTrack S × G3St H) (K : α × (SimTrack S × G3St H) → ProbComp Prop),
      (∀ a tr, Robust H (fun y => K (a, (tr, y)))) →
      prEvent ((simulateQ (simRunImpl (sim4a H true p)) oa).run s >>= K) =
        prEvent ((simulateQ (simRunImpl (sim4a H false p)) oa).run s >>= K) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s K _; rfl
  | query_bind q k ih =>
    intro s K hK
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, bind_assoc, bind_assoc]
    have same : (simRunImpl (sim4a H true p) q).run s = (simRunImpl (sim4a H false p) q).run s →
        prEvent ((simRunImpl (sim4a H true p) q).run s >>= fun w =>
          (simulateQ (simRunImpl (sim4a H true p)) (k w.1)).run w.2 >>= K) =
        prEvent ((simRunImpl (sim4a H false p) q).run s >>= fun w =>
          (simulateQ (simRunImpl (sim4a H false p)) (k w.1)).run w.2 >>= K) := fun e => by
      rw [e]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ih w.1 w.2 K hK
    rcases q with q | q
    · exact same (by rw [sim4a_run_inl, sim4a_run_inl])
    · cases q with
      | start sid msg ctx => exact same (by rw [sim4a_run_inr, sim4a_run_inr]; rfl)
      | next sid => exact same (by rw [sim4a_run_inr, sim4a_run_inr]; rfl)
      | round3 sid w => exact same (by rw [sim4a_run_inr, sim4a_run_inr]; rfl)
      | finish sid z => exact same (by rw [sim4a_run_inr, sim4a_run_inr]; rfl)
      | round2 sid cmt =>
        rw [sim4a_run_inr, sim4a_run_inr, bind_map_left, bind_map_left]
        refine round2_side H p sid cmt s.2 _ _ (fun a => ih a.1 _ K hK) (fun o t y hy => ?_)
        exact Eager.drop (sim4a_run_eager H t false p (k o))
          (s.1.after (SignQuery.round2 sid cmt), y) hy K (fun a s' hs' => hK a s'.1 t s'.2 hs')

/-- What is made of the outcome of the second stage in a game `game4a`, for an event `P`
of the outcome of the game with the answers kept taken out. -/
def endK (P : Bool × G3St H → Prop) (pk : S.PK)
    (y : (S.Msg × S.Ctx × S.Sig) × (SimTrack S × G3St H)) : ProbComp Prop :=
  (simulateQ (base4a H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
    pure (P (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2.eraseP))

theorem endK_robust (P : Bool × G3St H → Prop) (pk : S.PK)
    (a : S.Msg × S.Ctx × S.Sig) (tr : SimTrack S) :
    Robust H (fun y => endK H P pk (a, (tr, y))) := fun t y hy =>
  Eager.drop (base4a_run_eager H t (S.mldsa.verify pk (a.1, a.2.1) a.2.2)) y hy
    (fun v => pure (P (v.1 && !decide ((a.1, a.2.1) ∈ tr.signed), v.2.eraseP)))
    (fun v y' _ => by
      change prEvent (($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun _ =>
        (pure (P (v && !decide ((a.1, a.2.1) ∈ tr.signed), y'.eraseP)) : ProbComp Prop)) = _
      exact OracleComp.prEvent_bind_const _ _)

theorem tail4a_map (side : Bool) (A : IdealAdversary S) (P : Bool × G3St H → Prop) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × G3St H) :
    (fun r : Bool × G3St H => P (r.1, r.2.eraseP)) <$> tail4a H side A rho z =
      S.dealerPiece >>= fun piece =>
        (simulateQ (simRunImpl (sim4a H side piece))
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) >>=
        endK H P (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) := by
  unfold tail4a endK
  simp only [map_bind, map_pure]

/-- **The answers that G4a keeps at a `round2` may be left out**: the game with them and the
game without them give the same probability to every event that does not read the answers
kept. -/
theorem game4a_side (A : IdealAdversary S) (P : Bool × G3St H → Prop) :
    prEvent ((fun r : Bool × G3St H => P (r.1, r.2.eraseP)) <$> game4a H true A) =
      prEvent ((fun r : Bool × G3St H => P (r.1, r.2.eraseP)) <$> game4a H false A) := by
  rw [game4a_eq, game4a_eq, map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [tail4a_map, tail4a_map]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  exact sim4a_side_run H piece _ _ _ fun a tr => endK_robust H P _ a tr

/-! ## The game that keeps nothing is the game G3 -/

/-- Two handlers that make the same step from every state of a set that the steps of the
second do not leave make the same run from a state of the set. -/
theorem run_eq_of_inv {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (impl' impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop)
    (hstep : ∀ t s, I s → (impl' t).run s = (impl t).run s)
    (hI : ∀ t s, I s → ∀ w ∈ support ((impl t).run s), I w.2)
    {α : Type} (oa : OracleComp spec α) (s : σ) (hs : I s) :
    (simulateQ impl' oa).run s = (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, hstep t s hs]
    exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw => ih w.1 w.2 (hI t s hs w hw)

/-- **A signing query of G3 leaves the answers kept.** -/
theorem sign3_pend (strict : Bool) (p : S.Piece) (q : SignQuery S) (y : G3St H)
    (z : (signSpec S).Range q × G3St H) (hz : z ∈ support (sign3 H strict p q y)) :
    z.2.g.pend = y.g.pend := by
  cases q with
  | start sid msg ctx => exact (sign3_start_frame H strict p sid msg ctx y z hz).2
  | next sid => exact (sign3_next_frame H strict p sid y z hz).2
  | round2 sid cmt => exact (sign3_round2_frame H strict p sid cmt y z hz).1
  | round3 sid w =>
    by_cases hc : ∃ k msg ctx n cmts fd own z r1, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.g.kept sid = some r1
    · obtain ⟨k, msg, ctx, n, cmts, fd, own, z0, r1, hk, hs, hkp⟩ := hc
      rw [sign3_round3_some H strict p sid w y k msg ctx n cmts fd own z0 r1 hk hs hkp] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have b1 := (base3_run_base3 H _ y r hr).pend
      split at hz
      · split at hz
        · rw [mem_pure_eq hz]
          exact b1
        · obtain ⟨z1, hz1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
          have b2 := (base3_run_base3 H _ _ z1 hz1).pend
          rw [mem_pure_eq hz]
          exact b2.trans b1
      · rw [mem_pure_eq hz]
        exact b1
    · rw [sign3_round3_none H strict p sid w y hc] at hz
      rw [mem_pure_eq hz]
      rfl
  | finish sid zz =>
    by_cases hc : ∃ k msg ctx n w zOwn, y.g.st.key = some k ∧
        y.g.st.sess sid = some ⟨msg, ctx, n, .responded w zOwn⟩
    · obtain ⟨k, msg, ctx, n, w, zOwn, hk, hs⟩ := hc
      rw [sign3_finish_some H strict p sid zz y k msg ctx n w zOwn hk hs] at hz
      obtain ⟨r, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [mem_pure_eq hz]
      exact (base3_run_base3 H _ y r hr).pend
    · rw [sign3_finish_none H strict p sid zz y hc] at hz
      rw [mem_pure_eq hz]
      rfl

/-- With no answer kept a query on the oracles of G4a is the query on the oracles of G3. -/
theorem base4a_empty (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hp : y.g.pend = ∅) :
    (base4a H t).run y = (base3 H t).run y := by
  rcases t with n | t
  · rfl
  · exact hash4a_none H t y (by rw [hp]; rfl)

/-- With no answer kept a public operation on the oracles of G4a is the operation on the
oracles of G3. -/
theorem base4a_run_empty {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hp : y.g.pend = ∅) :
    (simulateQ (base4a H) oa).run y = (simulateQ (base3 H) oa).run y :=
  run_eq_of_inv (base4a H) (base3 H) (fun y : G3St H => y.g.pend = ∅)
    (fun t s hs => base4a_empty H t s hs)
    (fun t s hs w hw => (base3_base3 H t s w hw).pend.trans hs) oa y hp

theorem dropWritten_empty (o : Option (Slot S → S.Rk)) (y : G3St H) (hp : y.g.pend = ∅) :
    dropWritten H o y = y := by
  unfold dropWritten
  split
  · exact G3St.dropP_of_none y _ (by rw [hp]; rfl)
  · rfl

theorem round3B_empty (p : S.Piece) (sid : B32) (w : Party → Slot S → S.Rk) (y : G3St H)
    (hp : y.g.pend = ∅) :
    round3B (base4a H) true p sid w y = round3B (base3 H) true p sid w y := by
  unfold round3B
  split
  · rw [base4a_run_empty H _ y hp]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
    have hr' : r.2.g.pend = ∅ := (base3_run_base3 H _ y r hr).pend.trans hp
    split
    · split
      · rfl
      · rw [base4a_run_empty H _ (r.2.mark _) hr']
    · rfl
  · rfl

theorem finishB_empty (sid : B32) (z : Party → Slot S → Option S.Resp) (y : G3St H)
    (hp : y.g.pend = ∅) : finishB (base4a H) sid z y = finishB (base3 H) sid z y := by
  unfold finishB
  split
  · rw [base4a_run_empty H _ y hp]
  · rfl

/-- **With no answer kept a signing query of the game that keeps nothing is the query of
G3.** -/
theorem sign4a_empty (p : S.Piece) (q : SignQuery S) (y : G3St H) (hp : y.g.pend = ∅) :
    sign4a H false p q y = sign3 H true p q y := by
  cases q with
  | start sid msg ctx => rfl
  | next sid => rfl
  | round2 sid cmt =>
    change core2 H p sid cmt y >>= (fun w => sideTail H false sid w.1 w.2) = _
    rw [core2_bind]
    refine Eq.trans (OracleComp.bind_congr_of_forall_mem_support _
      (g := fun r => pure r) fun r hr => ?_) (bind_pure _)
    rw [sideTail_false, dropWritten_empty H r.1 r.2 ((sign3_pend H true p _ y r hr).trans hp)]
    rfl
  | round3 sid w => exact round3B_empty H p sid w y hp
  | finish sid z => exact finishB_empty H sid z y hp

/-- With no answer kept a query of the adversary against the signer that keeps nothing is
the query against the signer of G3. -/
theorem sim4a_empty (p : S.Piece) (q : (unifSpec + S.roSpec + signSpec S).Domain)
    (s : SimTrack S × G3St H) (hp : s.2.g.pend = ∅) :
    (simRunImpl (sim4a H false p) q).run s = (simRunImpl (sim3 H true p) q).run s := by
  rcases q with q | q
  · rw [sim4a_run_inl, sim3_run_inl, base4a_empty H q s.2 hp]
  · rw [sim4a_run_inr, sim3_run_inr, sign4a_empty H p q s.2 hp]

/-- A query of the adversary against the signer of G3 leaves the answers kept. -/
theorem sim3_pend (strict : Bool) (p : S.Piece) (q : (unifSpec + S.roSpec + signSpec S).Domain)
    (s : SimTrack S × G3St H) (w : (unifSpec + S.roSpec + signSpec S).Range q ×
      (SimTrack S × G3St H))
    (hw : w ∈ support ((simRunImpl (sim3 H strict p) q).run s)) :
    w.2.2.g.pend = s.2.g.pend := by
  rcases q with q | q
  · rw [sim3_run_inl, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact (base3_base3 H q s.2 a ha).pend
  · rw [sim3_run_inr, support_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact sign3_pend H strict p q s.2 a ha

/-- A run of the adversary against the signer of G3 leaves the answers kept. -/
theorem sim3_run_pend (strict : Bool) (p : S.Piece) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec + signSpec S) α) (s : SimTrack S × G3St H)
    (w : α × (SimTrack S × G3St H))
    (hw : w ∈ support ((simulateQ (simRunImpl (sim3 H strict p)) oa).run s)) :
    w.2.2.g.pend = s.2.g.pend :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim3 H strict p)) (fun s' => s'.2.g.pend = s.2.g.pend)
    (fun q s' hs' w hw => (sim3_pend H strict p q s' w hw).trans hs') oa rfl w hw

/-- **The game that keeps nothing is the game G3.** -/
theorem game4a_false_eq (A : IdealAdversary S) : game4a H false A = game3 H true A := by
  rw [game4a_eq, game3_eq]
  refine bind_congr fun rho => ?_
  rw [base4a_run_empty H _ _ rfl]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
  have hz' : z.2.g.pend = ∅ := (base3_run_base3 H _ _ z hz).pend
  unfold tail4a tail3
  refine bind_congr fun piece => ?_
  rw [run_eq_of_inv (simRunImpl (sim4a H false piece)) (simRunImpl (sim3 H true piece))
    (fun s : SimTrack S × G3St H => s.2.g.pend = ∅) (fun q s hs => sim4a_empty H piece q s hs)
    (fun q s hs w hw => (sim3_pend H true piece q s w hw).trans hs) _ _ hz']
  refine OracleComp.bind_congr_of_forall_mem_support _ fun y hy => ?_
  rw [base4a_run_empty H _ y.2.2 ((sim3_run_pend H true piece _ _ y hy).trans hz')]

/-! ## The comparison -/

/-- **The game G4a is the game G3**: every event that does not read the answers kept has the
same probability in both. No hypothesis. -/
theorem g4a_eq_g3 (A : IdealAdversary S) (P : Bool × G3St H → Prop) :
    Pr{let z ← g4aRun H A}[P (z.1, z.2.eraseP)] = Pr{let z ← g3Run H A}[P (z.1, z.2.eraseP)] := by
  unfold g4aRun g3Run
  rw [← game4a_false_eq H A]
  exact game4a_side H A P

/-- **The game G4a is won with its flag down as often as the game G3.** The flag of G4a is
the flag of G3 of its last state. No hypothesis. -/
theorem g4a_good_eq_g3 (A : IdealAdversary S) :
    Pr{let z ← g4aRun H A}[z.1 = true ∧ ¬z.2.flag = true] =
      Pr{let z ← g3Run H A}[z.1 = true ∧ ¬z.2.flag = true] :=
  g4a_eq_g3 H A (fun r => r.1 = true ∧ ¬r.2.flag = true)

end Group101Proof
