import Group101Proof.Sim.G5Round2

/-!
# The hop G5: from the game G4 to the game `g5Run`

`Sim/PlanG5.md`, sections 3 and 4 (the paper's Appendix G, Game 5). The game G4, won with the
flag `Bad5` down (its own flag, and no value of the message hash read twice), is won at most
as often as the game `g5Run` of `Sim/Round2.lean`. With the bound of the event of the paper's
Game 5 (`g4_le_bad5`) this is the hop as one theorem.

* `sign_rel5`: a signing query of G4 and of `g5Run`, from related states;
* `sim5_run_inl`, `sim5_run_inr`, `RelM5`, `main_rel5`: a query of the adversary against the
  two signers;
* `g5Pair`, `g5Run_eq_pair`: the game `g5Run` with its last state, of which the flag is read;
* `g4_rel_g5`: the two games compare until the bad state;
* `g4_bad5_le_g5`: G4 won with `Bad5` down against `g5Run` won, with no hypothesis;
* `g4_le_g5`: the hop: G4 won with its flag down is at most `g5Run` won plus
  `qROs² / 2^512`, the fifth term of `signHashLoss`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S} (F : RejShape S)

/-- **A signing query of G4 and of `g5Run`**, from related states: the same answer and
related states, unless the state of G4 is then bad. -/
theorem sign_rel5 (p : S.Piece) (q : SignQuery S) (y : G3St H) (kp : Kept H)
    (hK : KeptOK y kp) (hkey : ∃ k, y.g.st.key = some k) :
    RelLe (Rel5 (H := H)) (Bad5 (H := H)) (sign4 H p q y)
      ((sign5 H F p q).run (proj5 y, kp)) := by
  cases q with
  | start sid msg ctx => exact start_rel5 F p sid msg ctx y kp hK hkey
  | next sid => exact next_rel5 F p sid y kp hK hkey
  | round2 sid cmt => exact round2_rel5 F p sid cmt y kp hK hkey
  | round3 sid w => exact round3_rel5 F p sid w y kp hK hkey
  | finish sid zz => exact finish_rel5 F p sid zz y kp hK hkey

/-- A sampling or hash query of the adversary against the signer `sim5`, written out. -/
theorem sim5_run_inl (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : SimTrack S × (SimState H × Kept H)) :
    (simRunImpl (sim5 H F p) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × SimState H => (a.1, (s.1, (a.2, s.2.2)))) <$>
        (simBase H t).run s.2.1 := by
  rcases t with n | t
  · change flatSt <$> ((fun a => (a, s.2)) <$>
        (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2)) =
      (fun a : (unifSpec + S.roSpec).Range (Sum.inl n) × SimState H =>
          (a.1, (s.1, (a.2, s.2.2)))) <$>
        ((fun a => (a, s.2.1)) <$> (liftM (unifSpec.query n) : ProbComp _))
    simp only [Functor.map_map, map_bind, bind_map_left, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · change flatSt <$> (((fun r : S.roSpec.Range t × SimState H => (r.1, (r.2, s.2.2))) <$>
        (simHash H t).run s.2.1) >>= fun a => pure ((a.1, s.1), a.2)) =
      (fun a : (unifSpec + S.roSpec).Range (Sum.inr t) × SimState H =>
          (a.1, (s.1, (a.2, s.2.2)))) <$> (simHash H t).run s.2.1
    simp only [map_bind, bind_map_left, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl

/-- A signing query of the adversary against the signer `sim5`, written out. -/
theorem sim5_run_inr (p : S.Piece) (q : SignQuery S) (s : SimTrack S × (SimState H × Kept H)) :
    (simRunImpl (sim5 H F p) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × (SimState H × Kept H) => (a.1, (s.1.after q, a.2))) <$>
        (sign5 H F p q).run s.2 := by
  change flatSt <$> ((sign5 H F p q).run s.2 >>= fun a => pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- The relation of the two states of the second stage: the record of the game is the same,
and the states are related. -/
abbrev RelM5 : SimTrack S × G3St H → SimTrack S × (SimState H × Kept H) → Prop :=
  fun s t => s.1 = t.1 ∧ Rel5 s.2 t.2

/-- The sessions as the simulator keeps them stay through a hash query and a public
operation of the scheme. -/
theorem Base3.sess5 {y y' : G3St H} (b : Base3 y y') : sess5 y' = sess5 y := by
  funext sid
  unfold Group101Proof.sess5
  rw [b.sess, b.found]

/-- **One query of the adversary against the signer of G4 and against the signer of
`g5Run`**, from related states. -/
theorem main_rel5 (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (s' : SimTrack S × (SimState H × Kept H)) (hR : RelM5 s s') :
    RelLe (RelM5 (H := H)) (fun s : SimTrack S × G3St H => Bad5 s.2)
      ((simRunImpl (sim4 H p) t).run s) ((simRunImpl (sim5 H F p) t).run s') := by
  obtain ⟨tr', st, kp⟩ := s'
  obtain ⟨htr, hst, hK, hkey⟩ := hR
  dsimp only at htr hst hK
  subst htr
  subst hst
  rcases t with t | q
  · rw [sim4_run_inl, sim5_run_inl]
    refine RelLe.map (base_rel5 (sess5 s.2) t s.2) (fun a => (a.1, (s.1, a.2)))
      (fun a => (a.1, (s.1, (a.2, kp)))) (fun _ h => h) fun a x1 y1 hm _ h1 => ⟨rfl, fun _ => ?_⟩
    have b := base3_base3 H t s.2 (a, x1) hm
    obtain ⟨k, hk⟩ := hkey
    refine ⟨rfl, ?_, hK.base b, ⟨k, b.key.trans hk⟩⟩
    change y1 = projF false (sess5 x1) x1
    rw [h1, b.sess5]
  · rw [sim4_run_inr, sim5_run_inr]
    exact RelLe.map (sign_rel5 F p q s.2 kp hK hkey) (fun a => (a.1, (s.1.after q, a.2)))
      (fun a => (a.1, (s.1.after q, a.2))) (fun _ h => h)
      fun a x1 y1 _ _ h1 => ⟨rfl, fun _ => ⟨rfl, h1⟩⟩

variable (H)

/-- **The game `g5Run` with its last state**: the outcome before the flag is read, and the
state of the simulator after the verification. -/
def g5Pair (A : IdealAdversary S) : ProbComp (Bool × SimState H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (simBase H) (A.choose rho)).run (SimState.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        (simulateQ (simRunImpl (sim5 H F piece))
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          (⟨[], []⟩, ({ z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }, fun _ => none)) >>=
        fun y =>
        (simulateQ (simBase H)
            (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
              (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2.1 >>= fun v =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- The game `g5Run` is the game with its last state, and then the flag read. -/
theorem g5Run_eq_pair (A : IdealAdversary S) :
    g5Run H F A = g5Pair H F A >>= fun w => pure (w.1 && !w.2.failed) := by
  unfold g5Run g5Pair
  simp only [bind_assoc, pure_bind]

variable {H}

/-- **The game G4 and the game `g5Run` compare until the bad state** (`Sim/PlanG5.md`, 3): on
the runs in which the state of G4 is not bad, the two games give the same outcome and the
flag of the simulator is down. -/
theorem g4_rel_g5 (A : IdealAdversary S) :
    RelLe (fun (_ : G3St H) (st : SimState H) => st.failed = false) (Bad5 (H := H))
      (g4Run H A) (g5Pair H F A) := by
  unfold g4Run g5Pair
  rw [game4_eq]
  refine RelLe.bind_same _ fun rho _ => ?_
  refine RelLe.bind (base_run_rel5 (fun _ => none) (A.choose rho) (G3St.init H))
    (fun a s t hm _ hR => ?_) (fun z hz w hw => ?_)
  · have b1 := base3_run_base3 H _ _ (a, s) hm
    unfold tail4
    refine RelLe.bind_same _ fun piece _ => ?_
    refine RelLe.bind (R := RelM5 (H := H)) (bad := fun s : SimTrack S × G3St H => Bad5 s.2)
      (RelLe.simulateQ_run (simRunImpl (sim4 H piece)) (simRunImpl (sim5 H F piece))
        (fun t s s' _ hR => main_rel5 F piece t s s' hR)
        (fun t s hs z hz => sim4_bad5 piece t s hs z hz) _ _ _ fun _ => ⟨rfl, ?_, ?_, ⟨_, rfl⟩⟩)
      (fun out s2 t2 _ _ hR2 => ?_) (fun z hz w hw => ?_)
    · rw [hR]
      refine simState_ext rfl rfl rfl rfl rfl ?_ rfl
      funext sid
      change (none : Option (SimSess S)) = conv5 _ (s.g.st.sess sid)
      rw [b1.sess]
      rfl
    · intro sid
      refine KeptAt.of_not ?_
      change isRevealed (s.g.st.sess sid) = false
      rw [b1.sess]
      rfl
    · obtain ⟨tr2, st2, kp2⟩ := t2
      obtain ⟨e1, e2, -, -⟩ := hR2
      dsimp only at e1 e2
      subst e1
      subst e2
      rw [bind_pure_comp, bind_pure_comp]
      exact RelLe.map (base_run_rel5 (sess5 s2.2) _ s2.2) _ _ (fun _ h => h)
        fun a x1 y1 _ _ h1 => ⟨rfl, fun _ => by rw [h1]; rfl⟩
    · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
      rw [mem_pure_eq hw]
      exact base3_run_bad5 _ _ hz v hv
  · unfold tail4 at hw
    obtain ⟨piece, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [mem_pure_eq hw]
    refine base3_run_bad5 _ _ ?_ v hv
    exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
      (simRunImpl (sim4 H piece)) (fun s : SimTrack S × G3St H => Bad5 s.2)
      (fun t s hs z hz => sim4_bad5 piece t s hs z hz) _
      (Bad5.mono (y := z.2) ⟨⟨id, id, id⟩, id⟩ ⟨List.suffix_refl _, le_refl _, le_refl _⟩ hz) y hy

/-- **The game G4 with the flag of the hop against the game `g5Run`** (`Sim/PlanG5.md`, 3):
the game G4 is won, with its flag down and no value of the message hash read twice, at most
as often as the game `g5Run` is won. No hypothesis: it holds for every scheme, every shape of
the hash and of the response, and every adversary. -/
theorem g4_bad5_le_g5 (A : IdealAdversary S) :
    Pr{let z ← g4Run H A}[z.1 = true ∧ ¬Bad5 z.2] ≤ Pr{let b ← g5Run H F A}[b = true] := by
  have key : prEvent (g4Run H A >>= fun z => pure (z.1 = true ∧ ¬Bad5 z.2)) ≤
      prEvent (g5Pair H F A >>= fun w => pure ((w.1 && !w.2.failed) = true)) :=
    g4_rel_g5 F A _ _ (fun z hz => prEvent_pure_false fun h => h.2 hz)
      fun a s t _ hs ht => le_of_eq (congrArg (fun q : Prop => prEvent (pure q : ProbComp Prop))
        (propext ⟨fun h => by rw [h.1, ht]; rfl, fun h => ⟨by
          rw [ht] at h
          simpa using h, hs⟩⟩))
  have e1 : Pr{let z ← g4Run H A}[z.1 = true ∧ ¬Bad5 z.2] =
      prEvent (g4Run H A >>= fun z => pure (z.1 = true ∧ ¬Bad5 z.2)) := by
    rw [bind_pure_comp]
  have e2 : Pr{let b ← g5Run H F A}[b = true] =
      prEvent (g5Pair H F A >>= fun w => pure ((w.1 && !w.2.failed) = true)) := by
    rw [g5Run_eq_pair, map_bind]
    simp only [map_pure]
  rw [e1, e2]
  exact key

/-- **The hop G5** (`Sim/PlanG5.md`, 4; the paper's Appendix G, Game 5, with the map of the
game G4 onto the game before its Game 6). Under `EntropyLaw`, `HashCostBound` and
`SimBudget`, in a scheme with a slot, for an adversary that starts at most `qS` attempts and
asks the hash functions at most `qRO` times, and for every shape `F` of the response: the
game G4 is won with its flag down at most as often as the game `g5Run H F` is won, plus
`qROs² / 2^512`, the fifth term of `signHashLoss` at `qROs`. -/
theorem g4_le_g5 (hE : EntropyLaw H) (hK : 0 < S.slots) {c : HashCost} {qS qRO qROs : ℕ}
    (hc : HashCostBound S c) (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S)
    (hA : A.Bounded qS qRO) :
    Pr{let z ← g4Run H A}[z.1 = true ∧ ¬z.2.flag4 = true] ≤
      Pr{let b ← g5Run H F A}[b = true] + (qROs : ℝ≥0∞) ^ 2 / 2 ^ 512 :=
  (g4_le_bad5 H hE hK hc hb A hA).trans (add_le_add (g4_bad5_le_g5 F A) le_rfl)

end Group101Proof
