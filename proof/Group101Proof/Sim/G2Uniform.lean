import Group101Proof.Sim.G2CoupleRun

/-!
# The uniform world of the distinguisher of the hop G2, and the hop G2 as one theorem

`Sim/Plan.md`, section 5, game G2, goal (d4), sub-goals (i) to (iv), goal (d6) on the side of
the uniform world, and goal (e).

* `stopFrom_le_stopN`: (i) applied. The game with the vector `v` in the first slot of the
  attempt number `j`, stopped, says that the mark of `j` is set at most as often as the game
  in which that attempt keeps no answer ends in a state that is bad for `v`;
* `openIdx`, `listN`, `badJ_mem`: (ii). The list read at the end of the second game: the list
  of the inputs asked, and the inputs of the attempts that were started, but for number `j`,
  which the table does not hold. A state that is bad for `v` has the input made of `v` on
  that list;
* `listN_length_le`, `stopN_count`, `stopN_list_le`: (iii). The list has at most
  `asked.length + waiting + left` entries, the attempts followed one by one by the invariant
  of the second game, and that is at most `qROs` under `HashCostBound` and `SimBudget`;
* `stopFrom_uniform_le`, `stopX_uniform_le`: (iv). For every attempt number `j`, the game
  stopped with a uniform vector in the first slot of that attempt says that its mark is set
  with probability at most `qROs / q^(n·k)`, under `EntropyLaw`;
* `distWorld_uniform_le`: the same for the game the distinguisher plays in the uniform world;
* `g2_two_sided`, `g1Run_le_g2`: the hop G2 between the game G1' and the game G2, by its two
  sides and with the Module-LWE advantage of the distinguisher `maskDist2`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

open MeasureTheory in
/-- An event after a first part is at most as likely as it is after every outcome of the
first part. -/
theorem prEvent_bind_le_const {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (c : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ c) : prEvent (mx >>= f) ≤ c := by
  let : MeasurableSpace α := ⊤
  have he : c = ∫⁻ _, c ∂𝒟[mx] := by
    rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
  rw [prEvent_bind_eq_lintegral', he]
  exact lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- An event that follows from another is at least as likely. -/
theorem prEvent_pure_mono {P Q : Prop} (h : P → Q) :
    prEvent (pure P : ProbComp Prop) ≤ prEvent (pure Q : ProbComp Prop) := by
  have e := prEvent_mono_of_support (pure () : ProbComp Unit) (fun _ => P) (fun _ => Q)
    fun _ _ hp => h hp
  rwa [map_pure, map_pure] at e

variable {S : Scheme} (H : HashShape S)

/-! ## (i) applied: the two games stopped -/

/-- After the first stage the second game has its invariant, with no attempt started. -/
theorem InvN.start (j : ℕ) (z : G2St H) (hb : BaseRel (G2St.init H) z) (k : SimKey S) :
    InvN j (z.setKey k) (G2Aux.init H) := by
  refine ⟨fun sid hc => ?_, ⟨∅, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    fun t ht => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  · change isCommitted (z.st.sess sid) = true at hc
    rw [hb.2.2.2.1] at hc
    cases hc
  · change (z.pend t).isSome = true at ht
    rw [hb.1] at ht
    cases ht

/-- Where the second game stopped in a bad state, what it gives is a bad state. -/
theorem endN_bad (v : S.Rk) (j : ℕ) (pk : S.PK)
    (z : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H))
    (hz : BadJ H v j z.2.1.2 z.2.2) (e : G2St H × G2Aux H) (he : e ∈ support (endN H pk z)) :
    BadJ H v j e.1 e.2 := by
  rcases z with ⟨out | ⟨t, k⟩, s⟩
  · change e ∈ support ((simulateQ (baseOf H (hash2 H false))
      (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>= fun vv =>
        pure (vv.2, s.2.hit s.1.2 vv.2)) at he
    obtain ⟨vv, hvv, he⟩ := (mem_support_bind_iff _ _ _).mp he
    rw [mem_pure_eq he]
    exact base2_run_bad H v j _ s.1.2 s.2 hz vv hvv _ _
  · change e ∈ support (pure (s.1.2, s.2) : ProbComp (G2St H × G2Aux H)) at he
    rw [mem_pure_eq he]
    exact hz

/-- **Where the two runs stopped on related states**: the second game is then not in a bad
state at most as often as the mark of `j` is down in the game with `v`. -/
theorem end_le (v : S.Rk) (j : ℕ) (pk : S.PK)
    (a : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig))
    (s t : (SimTrack S × G2St H) × G2Aux H) (hR : InvN j s.1.2 s.2 ∧ RelJ H v j s t) :
    prEvent ((fun e : G2St H × G2Aux H => ¬BadJ H v j e.1 e.2) <$> endN H pk (a, s)) ≤
      prEvent ((fun b : Bool => ¬b = true) <$> stopEnd H pk j (a, t)) := by
  rcases a with out | ⟨q, k⟩
  · by_cases hj : j < s.2.n
    · have hA := hR.2.2 hj
      obtain ⟨⟨trN, y⟩, b⟩ := s
      obtain ⟨⟨trX, x⟩, a⟩ := t
      have htr : trN = trX := hA.1
      subst htr
      have hstq : y.st = x.st := hA.2.1
      change prEvent ((fun e : G2St H × G2Aux H => ¬BadJ H v j e.1 e.2) <$>
          ((simulateQ (baseOf H (hash2 H false))
            (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run y >>= fun vv =>
              (pure (vv.2, b.hit y vv.2) : ProbComp (G2St H × G2Aux H)))) ≤
        prEvent ((fun b : Bool => ¬b = true) <$>
          ((simulateQ (baseOf H (hash2 H false))
            (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run x >>= fun vv =>
              (pure ((a.hit x vv.2).mark j) : ProbComp Bool)))
      rw [map_bind, map_bind]
      refine base_par_run H _ y x hstq _ _ (fun _ h => h.elim) fun o y' x' hm _ hRb => ?_
      rw [map_pure, map_pure]
      refine prEvent_pure_mono fun hnb => ?_
      have hrel := relA_after_hit H v j trN y x y' x' b a hj hA
        (base2_run_rel H _ y (o, y') hm) hRb hnb
      obtain ⟨-, -, -, -, -, t0, -, -, hmk, -⟩ := hrel
      have hmk' : (a.hit x x').mark j = false := hmk
      rw [hmk']
      exact Bool.false_ne_true
    · have e : s = t := hR.2.1 hj
      subst e
      change prEvent ((fun e : G2St H × G2Aux H => ¬BadJ H v j e.1 e.2) <$>
          ((simulateQ (baseOf H (hash2 H false))
            (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>= fun vv =>
              (pure (vv.2, s.2.hit s.1.2 vv.2) : ProbComp (G2St H × G2Aux H)))) ≤
        prEvent ((fun b : Bool => ¬b = true) <$>
          ((simulateQ (baseOf H (hash2 H false))
            (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>= fun vv =>
              (pure ((s.2.hit s.1.2 vv.2).mark j) : ProbComp Bool)))
      rw [map_bind, map_bind]
      refine prEvent_bind_mono_of_support _ _ _ fun vv _ => ?_
      rw [map_pure, map_pure]
      refine prEvent_pure_mono fun _ => ?_
      rw [hR.1.hit_mark _ _ j (Nat.not_lt.mp hj)]
      exact Bool.false_ne_true
  · have hm : t.2.mark j = false := by
      by_cases hj : j < s.2.n
      · obtain ⟨-, -, -, -, -, t0, -, -, hmk, -⟩ := hR.2.2 hj
        exact hmk
      · have e : s = t := hR.2.1 hj
        rw [← e]
        exact (hR.1.2.2.2 j (Nat.not_lt.mp hj)).2
    refine le_of_le_of_eq (prEvent_le_one _) (Eq.symm ?_)
    refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb => ?_
    have hb' : b ∈ support (pure (t.2.mark j) : ProbComp Bool) := hb
    rw [mem_pure_eq hb', hm]
    exact Bool.false_ne_true

/-- **The game with the vector `v`, against the game in which the attempt number `j` keeps
no answer** (`Sim/Plan.md`, G2, (d4), (i)). The game with `v` in the first slot of the
attempt number `j`, stopped at the `round2` of that attempt, says that the mark of `j` is set
at most as often as the second game, stopped by the same rule, ends in a state that is bad
for `v`. No hypothesis. -/
theorem stopFrom_le_stopN (v : S.Rk) (j : ℕ) (A : IdealAdversary S) (rho : B32) :
    Pr{let b ← stopFrom H (opJ H j (pure v)) j A rho}[b = true] ≤
      Pr{let e ← stopN H j A rho}[BadJ H v j e.1 e.2] := by
  refine prEvent_le_of_not_le _ _ _ _ ?_
  unfold stopFrom stopN
  rw [map_bind, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun z hz => ?_
  rw [map_bind, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun piece _ => ?_
  rw [map_bind, map_bind]
  have hrun := RelLe.run_stop
    (R := fun s t : (SimTrack S × G2St H) × G2Aux H => InvN j s.1.2 s.2 ∧ RelJ H v j s t)
    (bad := fun s : (SimTrack S × G2St H) × G2Aux H => BadJ H v j s.1.2 s.2)
    (implN H j piece) (implX H (opJ H j (pure v)) piece) (stopAt j) (stopAt j)
    (fun t s s' _ hR => by
      by_cases hj : j < s.2.n
      · have hA := hR.2.2 hj
        rcases t with t | q
        · rfl
        · cases q with
          | round2 sid cmt =>
            change (isCommitted (s.1.2.st.sess sid) && decide (s.2.att sid = j)) =
              (isCommitted (s'.1.2.st.sess sid) && decide (s'.2.att sid = j))
            rw [hA.2.1, hA.2.2.2.1]
          | start sid msg ctx => rfl
          | next sid => rfl
          | round3 sid w => rfl
          | finish sid z => rfl
      · rw [hR.2.1 hj])
    (fun t s s' hnb hR hst => stepJ_rel H v j piece t s s' hnb hR hst)
    (fun t s hs w hw => implN_bad H v j piece t s hs w hw)
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H)
    ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H)
    (fun _ => ⟨InvN.start H j z.2 (base2_run_rel H _ _ z hz) _,
      RelJ.same H v j _ (Nat.zero_le j)⟩)
  exact hrun _ _
    (fun y hy => prEvent_eq_zero_of_forall_mem_support _ _ fun e he hne =>
      hne (endN_bad H v j _ y hy e he))
    (fun a s t _ _ hR => end_le H v j _ a s t hR)

/-! ## (ii) The list read at the end of the second game -/

open Classical in
/-- The attempts that were started, but for number `j`, whose input the table does not
hold. -/
noncomputable def openIdx (j : ℕ) (y : G2St H) (b : G2Aux H) : Finset ℕ :=
  (Finset.range b.n).filter fun i => i ≠ j ∧ ∃ t, b.inp i = some t ∧ (y.st.tab t).isSome = false

/-- **The list read at the end of the second game** (`Sim/Plan.md`, G2, (d4), (ii)): the list
of the inputs asked, and the inputs of the attempts that were started, but for number `j`,
which the table does not hold. -/
noncomputable def listN (j : ℕ) (y : G2St H) (b : G2Aux H) : List S.ιRO :=
  y.st.asked ++ (openIdx H j y b).toList.filterMap b.inp

/-- **A state that is bad for `v` has the input made of `v` on the list**, when every input
of the table is on the list of the inputs asked. -/
theorem badJ_mem (v : S.Rk) (j : ℕ) (y : G2St H) (b : G2Aux H) (hL : Listed H y.st)
    (h : BadJ H v j y b) : ∃ t, tvOf H v j b = some t ∧ t ∈ listN H j y b := by
  obtain ⟨-, t, e, hor⟩ := h
  refine ⟨t, e, ?_⟩
  unfold listN
  rcases hor with h1 | h2 | ⟨i, h3, h4, h5⟩
  · exact List.mem_append_left _ h1
  · exact List.mem_append_left _ (hL t h2)
  · rcases ht : (y.st.tab t).isSome with _ | _
    · refine List.mem_append_right _ (List.mem_filterMap.2 ⟨i, Finset.mem_toList.2 ?_, h5⟩)
      unfold openIdx
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h3, h4, t, h5, ht⟩
    · exact List.mem_append_left _ (hL t ht)

/-! ## (iii) The length of the list -/

variable {H}

/-- Attempts that each wait on a session are at most the sessions that wait in number. It is
stated for sessions named by the values of any finite type. -/
theorem card_le_waiting {ι : Type} [Fintype ι] (f : ι → Option (SimSess S)) (att : ι → ℕ)
    (A : Finset ℕ) (h : ∀ i ∈ A, ∃ sid, isCommitted (f sid) = true ∧ att sid = i) :
    A.card ≤ waiting f := by
  unfold waiting
  have h1 : A ⊆ (Finset.univ.filter fun a : ι => isCommitted (f a) = true).image att :=
    fun i hi => by
      obtain ⟨sid, hw, rfl⟩ := h i hi
      refine Finset.mem_image_of_mem _ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
  exact (Finset.card_le_card h1).trans Finset.card_image_le

/-- **The list has at most `asked.length + waiting + left` entries** (`Sim/Plan.md`, G2,
(d4), (iii)), in a state of the invariant of the second game: every attempt whose input the
table does not hold waits or was left and is counted. -/
theorem listN_length_le {j : ℕ} {y : G2St H} {b : G2Aux H} (hI : InvN j y b) :
    (listN H j y b).length ≤ y.st.asked.length + waiting y.st.sess + b.left := by
  unfold listN
  rw [List.length_append]
  have h1 : ((openIdx H j y b).toList.filterMap b.inp).length ≤ (openIdx H j y b).card :=
    (List.length_filterMap_le _ _).trans (le_of_eq (Finset.length_toList _))
  obtain ⟨-, ⟨F, hF, h2⟩, -, -⟩ := hI
  have hsplit : (openIdx H j y b) \ F ⊆ openIdx H j y b := Finset.sdiff_subset
  have hw : ((openIdx H j y b) \ F).card ≤ waiting y.st.sess :=
    card_le_waiting y.st.sess b.att _ fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      unfold openIdx at hi1
      obtain ⟨hr, hij, t, e, ht⟩ := Finset.mem_filter.1 hi1
      rcases h2 i (Finset.mem_range.1 hr) hij with hF' | hsid | ⟨t', e1, e2⟩
      · exact absurd hF' hi2
      · exact hsid
      · rw [e] at e1
        cases e1
        rw [e2] at ht
        cases ht
  have h3 : (openIdx H j y b).card ≤ ((openIdx H j y b) \ F).card + F.card :=
    Finset.card_le_card_sdiff_add_card
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (h1.trans (h3.trans (Nat.add_le_add hw hF))) _

variable (H)

/-- What the second game stopped is made of. -/
theorem stopN_mem (j : ℕ) (A : IdealAdversary S) (rho : B32) (e : G2St H × G2Aux H)
    (he : e ∈ support (stopN H j A rho)) :
    ∃ (z1 : ((Party → S.Rk) × A.St) × G2St H) (piece : S.Piece) (k : SimKey S) (st : A.St)
      (th : S.Rk) (pk : S.PK)
      (y : Stopped (IdealSpec S) (S.Msg × S.Ctx × S.Sig) × ((SimTrack S × G2St H) × G2Aux H)),
      z1 ∈ support ((simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H)) ∧
      y ∈ support (runUntil (implN H j piece) (stopAt j) (A.main st th pk)
        ((⟨[], []⟩, z1.2.setKey k), G2Aux.init H)) ∧
      e ∈ support (endN H pk y) := by
  unfold stopN at he
  obtain ⟨z1, hz1, he⟩ := (mem_support_bind_iff _ _ _).mp he
  obtain ⟨piece, -, he⟩ := (mem_support_bind_iff _ _ _).mp he
  obtain ⟨y, hy, he⟩ := (mem_support_bind_iff _ _ _).mp he
  exact ⟨z1, piece, _, _, _, _, y, hz1, hy, he⟩

/-- **The last state of the second game stopped** has every input of its table on the list
of the inputs asked, and has the invariant of the second game. -/
theorem stopN_inv (j : ℕ) (A : IdealAdversary S) (rho : B32) (e : G2St H × G2Aux H)
    (he : e ∈ support (stopN H j A rho)) : Listed H e.1.st ∧ InvN j e.1 e.2 := by
  obtain ⟨z1, piece, k, st, th, pk, y, h1, h2, h3⟩ := stopN_mem H j A rho e he
  have hb1 := base2_run_rel H _ _ z1 h1
  have hL1 : Listed H z1.2.st := base2_run_listed H false _ _ (listed_init H) z1 h1
  have hL0 : Listed H (z1.2.setKey k).st := hL1
  obtain ⟨⟨hLy, hIy⟩, -⟩ := runUntil_support (implN H j piece) (stopAt j)
    (fun s : (SimTrack S × G2St H) × G2Aux H => Listed H s.1.2.st ∧ InvN j s.1.2 s.2)
    (fun t s hs w hw => ⟨implN_listed H j piece t s hs.1 w hw,
      implN_inv H j piece t s hs.2 w hw⟩) _ _ ⟨hL0, InvN.start H j z1.2 hb1 k⟩ y h2
  rcases y with ⟨out | ⟨t, kk⟩, s⟩
  · change e ∈ support ((simulateQ (baseOf H (hash2 H false))
      (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>= fun vv =>
        pure (vv.2, s.2.hit s.1.2 vv.2)) at h3
    obtain ⟨vv, hvv, h3⟩ := (mem_support_bind_iff _ _ _).mp h3
    rw [mem_pure_eq h3]
    exact ⟨base2_run_listed H false _ _ hLy vv hvv, hIy.hit (base2_run_rel H _ _ vv hvv) _ _⟩
  · change e ∈ support (pure (s.1.2, s.2) : ProbComp (G2St H × G2Aux H)) at h3
    rw [mem_pure_eq h3]
    exact ⟨hLy, hIy⟩

/-- **The count at the end of the second game stopped**: under `HashCostBound` and
`SimBudget`, for an adversary bounded as the lemma asks, the list of the inputs asked, the
sum over the sessions and the attempts left are together at most `qROs`. -/
theorem stopN_count {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) (j : ℕ)
    (rho : B32) (e : G2St H × G2Aux H) (he : e ∈ support (stopN H j A rho)) :
    e.1.st.asked.length + pot S c e.1.st.sess + e.2.left ≤ qROs := by
  obtain ⟨hS, a, b, hab, ha, hbm⟩ := hA
  obtain ⟨z1, piece, k, st, th, pk, y, h1, h2, h3⟩ := stopN_mem H j A rho e he
  have e1 := base2_asked_le H false _ (ha rho) (G2St.init H) z1 h1
  have i1 := (base2_run_rel H _ _ z1 h1).2.2.2.1
  have ep : pot S c (z1.2.setKey k).st.sess = 0 := by
    change pot S c z1.2.st.sess = 0
    rw [i1]
    exact pot_none c
  have e0 : (G2St.init H).st.asked.length = 0 := rfl
  have e2 := runUntil_count (implN H j piece) (stopAt j)
    (fun s : (SimTrack S × G2St H) × G2Aux H =>
      s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left)
    (fun t => isIdealSchemeHash S t = true) (fun t => isIdealAttemptStart S t = true)
    (attCost S c) (fun t s w hw => implN_left_count H j hc piece t s w hw) _
    (hbm st th pk) (hS st th pk) _ y h2
  dsimp only at e2
  rw [ep] at e2
  change y.2.1.2.st.asked.length + pot S c y.2.1.2.st.sess + y.2.2.left ≤
    z1.2.st.asked.length + 0 + 0 + b + attCost S c * qS at e2
  rw [attCost_eq] at e2
  unfold SimBudget at hb
  have hm : (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) * qS =
      qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)) := Nat.mul_comm _ _
  rcases y with ⟨out | ⟨t, kk⟩, s⟩
  · change e ∈ support ((simulateQ (baseOf H (hash2 H false))
      (S.mldsa.verify pk (out.1, out.2.1) out.2.2)).run s.1.2 >>= fun vv =>
        pure (vv.2, s.2.hit s.1.2 vv.2)) at h3
    obtain ⟨vv, hvv, h3⟩ := (mem_support_bind_iff _ _ _).mp h3
    rw [mem_pure_eq h3]
    have e3 := base2_asked_le H false _ (hc.verify pk (out.1, out.2.1) out.2.2) s.1.2 vv hvv
    have i3 := (base2_run_rel H _ _ vv hvv).2.2.2.1
    change vv.2.st.asked.length + pot S c vv.2.st.sess + s.2.left ≤ qROs
    rw [i3]
    change s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left ≤ _ at e2
    omega
  · change e ∈ support (pure (s.1.2, s.2) : ProbComp (G2St H × G2Aux H)) at h3
    rw [mem_pure_eq h3]
    change s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left ≤ _ at e2
    change s.1.2.st.asked.length + pot S c s.1.2.st.sess + s.2.left ≤ qROs
    omega

/-- **The list read at the end of the second game has at most `qROs` entries**
(`Sim/Plan.md`, G2, (d4), (iii)), under `HashCostBound` and `SimBudget`, for an adversary
bounded as the lemma asks. The count does not go outside `qROs`. -/
theorem stopN_list_le {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO) (j : ℕ)
    (rho : B32) (e : G2St H × G2Aux H) (he : e ∈ support (stopN H j A rho)) :
    (listN H j e.1 e.2).length ≤ qROs := by
  have h1 := listN_length_le (stopN_inv H j A rho e he).2
  have h2 := waiting_le_pot (c := c) (hashCommit_pos H hc) e.1.st.sess
  have h3 := stopN_count H hc hb A hA j rho e he
  omega

/-! ## (iv) The probability, for a uniform vector -/

variable {H}

/-- The family with a vector in its first slot is the family with that slot replaced. -/
theorem repl_eq_update (hK : 0 < S.slots) (v : S.Rk) (w : Slot S → S.Rk) :
    repl v w = Function.update w ⟨0, hK⟩ v := by
  funext s
  unfold repl
  by_cases h : s.val = 0
  · have e : s = ⟨0, hK⟩ := Fin.ext h
    subst e
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne fun e => h (by rw [e])]

variable (H)

/-- **The input of a family with a uniform vector in its first slot is a stated input with
probability at most `1 / q^(n·k)`**, under `EntropyLaw`, in a scheme with a slot. -/
theorem repl_guess (hE : EntropyLaw H) (hK : 0 < S.slots) (tr : B64) (i : Party)
    (w : Slot S → S.Rk) (t : S.ιRO) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[H.cmtIn tr i (repl v w) = t] ≤
      ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ := by
  have h := cmtIn_uniform_slot_guess H hE tr i ⟨0, hK⟩ (pure w) t
  have e : uniformSlot ⟨0, hK⟩ (pure w) =
      (fun v => repl v w) <$> ($ᵗ S.Rk : ProbComp S.Rk) := by
    unfold uniformSlot
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    change pure (Function.update w ⟨0, hK⟩ u) = pure (repl u w)
    rw [repl_eq_update hK]
  rw [e, prEvent_map] at h
  exact h

/-- **A state of the second game is bad for a uniform vector with probability at most the
length of its list over `q^(n·k)`** (`Sim/Plan.md`, G2, (d4), (iv)). -/
theorem badJ_uniform_le (hE : EntropyLaw H) (hK : 0 < S.slots) (j : ℕ) (y : G2St H)
    (b : G2Aux H) (hL : Listed H y.st) :
    Pr{let v ← ($ᵗ S.Rk : ProbComp S.Rk)}[BadJ H v j y b] ≤
      ((listN H j y b).length : ℝ≥0∞) * ((modulusQ : ℝ≥0∞) ^ rkCoeffs)⁻¹ := by
  rcases hin : b.inp j with _ | t0
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun v _ hb => ?_) zero_le
    obtain ⟨-, t, e, -⟩ := hb
    unfold tvOf at e
    rw [hin] at e
    cases e
  · rcases hc : H.cmtOf t0 with _ | ⟨tr, i, w⟩
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun v _ hb => ?_) zero_le
      obtain ⟨-, t, e, -⟩ := hb
      unfold tvOf at e
      rw [hin] at e
      change (H.cmtOf t0).map _ = some t at e
      rw [hc] at e
      cases e
    · refine le_trans (prEvent_mono_of_support _ _
        (fun v => H.cmtIn tr i (repl v w) ∈ listN H j y b) fun v _ hb => ?_)
        (prEvent_mem_list_le _ _ _ (fun t => repl_guess H hE hK tr i w t) _)
      obtain ⟨t, e, hm⟩ := badJ_mem H v j y b hL hb
      unfold tvOf at e
      rw [hin] at e
      change (H.cmtOf t0).map _ = some t at e
      rw [hc] at e
      have e' : H.cmtIn tr i (repl v w) = t := Option.some.inj e
      rw [e']
      exact hm

/-- **The game stopped with a uniform vector in the first slot of the attempt number `j`,
from a given matrix seed**: it says that the mark of `j` is set with probability at most
`qROs / q^(n·k)`. -/
theorem stopFrom_uniform_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) (j : ℕ) (rho : B32) :
    Pr{let b ← stopFrom H (opJ H j ($ᵗ S.Rk : ProbComp S.Rk)) j A rho}[b = true] ≤
      (qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  rw [stopFrom_lazy, map_bind]
  refine le_trans (prEvent_bind_mono_of_support _ _
    (fun v => (fun e : G2St H × G2Aux H => BadJ H v j e.1 e.2) <$> stopN H j A rho)
    fun v _ => stopFrom_le_stopN H v j A rho) ?_
  have e1 : ∀ v : S.Rk, (fun e : G2St H × G2Aux H => BadJ H v j e.1 e.2) <$> stopN H j A rho =
      stopN H j A rho >>= fun e => (pure (BadJ H v j e.1 e.2) : ProbComp Prop) :=
    fun v => map_eq_bind_pure_comp _ _ _
  have e2 : ∀ e : G2St H × G2Aux H,
      (fun v : S.Rk => BadJ H v j e.1 e.2) <$> ($ᵗ S.Rk : ProbComp S.Rk) =
        ($ᵗ S.Rk : ProbComp S.Rk) >>= fun v => (pure (BadJ H v j e.1 e.2) : ProbComp Prop) :=
    fun e => map_eq_bind_pure_comp _ _ _
  have hsw : prEvent (($ᵗ S.Rk : ProbComp S.Rk) >>= fun v =>
        (fun e : G2St H × G2Aux H => BadJ H v j e.1 e.2) <$> stopN H j A rho) =
      prEvent (stopN H j A rho >>= fun e =>
        (fun v : S.Rk => BadJ H v j e.1 e.2) <$> ($ᵗ S.Rk : ProbComp S.Rk)) := by
    simp only [e1, e2]
    exact OracleComp.prEvent_bind_bind_swap _ _ _
  rw [hsw]
  refine prEvent_bind_le_const _ _ _ fun e he => ?_
  refine (badJ_uniform_le H hE hK j e.1 e.2 (stopN_inv H j A rho e he).1).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul' (Nat.cast_le.2 (stopN_list_le H hc hb A hA j rho e he)) le_rfl

/-- **The uniform world, for one attempt** (`Sim/Plan.md`, G2, (d4), (iv)). Under
`EntropyLaw`, `HashCostBound` and `SimBudget`, for an adversary that starts at most `qS`
attempts and asks the hash functions at most `qRO` times, in a scheme with a slot, and for
every attempt number `j`: the game G2b with its attempts counted, with a uniform vector as
the commitment of the first slot of the attempt number `j`, stopped at the `round2` of that
attempt, says that the mark of `j` is set with probability at most `qROs / q^(n·k)`. -/
theorem stopX_uniform_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) (j : ℕ) :
    Pr{let b ← stopX H (opJ H j ($ᵗ S.Rk : ProbComp S.Rk)) j A}[b = true] ≤
      (qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  rw [stopX_eq, map_bind]
  exact prEvent_bind_le_const _ _ _ fun rho _ => stopFrom_uniform_le H hE hK hc hb A hA j rho

/-- **The uniform world of the distinguisher** (`Sim/Plan.md`, G2, (d4) and (d6)). Under the
same hypotheses: the game the distinguisher `maskDist2` plays in the uniform world says
`true` with probability at most `qROs / q^(n·k)`. -/
theorem distWorld_uniform_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    Pr{let b ← distWorld H A qS (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))}[b = true] ≤
      (qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  unfold distWorld
  rw [map_bind]
  refine prEvent_bind_le_const _ _ _ fun rho _ => ?_
  rw [map_bind]
  exact prEvent_bind_le_const _ _ _ fun j _ => stopFrom_uniform_le H hE hK hc hb A hA j.val rho

/-- The uniform world of the Module-LWE game of the distinguisher `maskDist2`. -/
theorem maskMLWE2_false_le (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost}
    {qS qRO qROs : ℕ} (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs)
    (A : IdealAdversary S) (hA : A.Bounded qS qRO) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) false) {true} ≤
      (qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs := by
  rw [maskMLWE2_false]
  exact distWorld_uniform_le H hE hK hc hb A hA

/-! ## The hop G2 as one theorem -/

/-- **The hop G2, by its two sides** (`Sim/Plan.md`, G2, goal (e); the paper's Game 2).
Under `EntropyLaw`, `HashCostBound` and `SimBudget`, for an adversary that starts at most
`qS` attempts and asks the hash functions at most `qRO` times, in a scheme with a slot: the
probability that the game G1' is won, and `qS` times the uniform world of the Module-LWE game
of the distinguisher `maskDist2`, weigh at most as much as the probability that the game G2
is won with its flag down, `qS` times the world of the masks of the same game, and
`qS · qROs / q^(n·k)`. Nothing is subtracted. The uniform world stands beside the game
before the hop and the world of the masks beside the game after it, as in
`g7_g8_two_sided`. -/
theorem g2_two_sided (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g1Run H A}[b = true] +
        (qS : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) false) {true} ≤
      Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] +
        (qS : ℝ≥0∞) *
          (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) true) {true} +
        (qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) :=
  add_le_add (g1Run_le_g2_add_maskWorld H hK A hA)
    (mul_le_mul' le_rfl (maskMLWE2_false_le H hE hK hc hb A hA))

/-- **The hop G2** (`Sim/Plan.md`, G2; the paper's Game 2). Under the same hypotheses: the
game G1' is won at most as often as the game G2 is won with its flag down, plus `qS` times
the Module-LWE advantage of the distinguisher `maskDist2` for the secret randomness, plus
`qS · qROs / q^(n·k)`. -/
theorem g1Run_le_g2 (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g1Run H A}[b = true] ≤
      Pr{let z ← g2Run H A}[z.1 = true ∧ ¬z.2.bad = true] +
        (qS : ℝ≥0∞) * maskMLWEAdvantage S (maskDist2 H A qS) +
        (qS : ℝ≥0∞) * ((qROs : ℝ≥0∞) / (modulusQ : ℝ≥0∞) ^ rkCoeffs) := by
  have h1 := g1Run_le_g2_add_maskWorld H hK A hA
  have h2 := le_add_distinguishAdvantage S (maskMLWEGame S (maskDist2 H A qS))
  have h3 := maskMLWE2_false_le H hE hK hc hb A hA
  unfold maskMLWEAdvantage
  refine h1.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl (h2.trans ?_)
  rw [add_comm]
  exact add_le_add le_rfl h3

end Group101Proof
