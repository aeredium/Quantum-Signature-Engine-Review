import Group101Proof.Sim.G4RelHash

/-!
# A public operation of the scheme keeps the relation of the game G4a and the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the second kind of step: a public operation of
the scheme, run on the oracles of the two games. It is a run of hash queries, so it keeps
the relation by the step for one query (`base4_rel`) carried over a run.

* `ValClash.mono`: the event of the early values passes to a state with the same answers
  kept and a list `seen` that has lost nothing;
* `base4a_run_badA`: a public operation on the oracles of G4a keeps a bad state bad;
* `base4_run_rel`: a public operation on the oracles of G4a and on those of G4, from related
  states, makes the same draws and leads to related states, unless the state of G4a is then
  bad;
* `BadA.setSess`, `BadA.keep`, `BadA.mark`: a bad state stays bad when a session is set, the
  flag of G2 of another state is kept, or the flag `late` is raised;
* `signM_of_not_round2`, `implM_inr_rel`: a signing query of the adversary that is no
  `round2` keeps the relation of the game with marks and the game G4 when the query itself
  keeps the relation of the two states.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- The event of the early values passes to a state with the same answers kept and a list
`seen` that has lost nothing. -/
theorem ValClash.mono {y y' : G3St H} (h : ValClash y) (hp : y'.g.pend = y.g.pend)
    (hs : ∀ v, v ∈ y.seen → v ∈ y'.seen) : ValClash y' := by
  obtain ⟨t, u, v, h1, h2, h3⟩ := h
  refine ⟨t, u, v, by rw [hp]; exact h1, h2, ?_⟩
  rcases h3 with hm | ⟨t', u', hne, h4, h5⟩
  · exact Or.inl (hs v hm)
  · exact Or.inr ⟨t', u', hne, by rw [hp]; exact h4, h5⟩

/-- A bad state stays bad when a session is set. -/
theorem BadA.setSess {X : G3St H} (hX : BadA X) (sid : B32) (v : Option (SimSess S)) :
    BadA (X.setSess sid v) := by
  rcases hX with hf | hc
  · exact Or.inl hf
  · exact Or.inr (hc.mono rfl fun _ hv => hv)

/-- A bad state stays bad when the flag of G2 of another state is kept. -/
theorem BadA.keep {X : G3St H} (hX : BadA X) (y : G3St H) : BadA (y.keep X) := by
  rcases hX with hf | hc
  · left
    have hf' : (X.g.bad || X.hit || X.late) = true := hf
    change ((y.g.bad || X.g.bad) || X.hit || X.late) = true
    rcases Bool.or_eq_true_iff.mp hf' with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · rw [h1, Bool.or_true, Bool.true_or, Bool.true_or]
      · rw [h2, Bool.or_true, Bool.true_or]
    · rw [h3, Bool.or_true]
  · exact Or.inr (hc.mono rfl fun _ hv => hv)

/-- A bad state stays bad when the flag `late` is raised or left. -/
theorem BadA.mark {X : G3St H} (hX : BadA X) (ok : Bool) : BadA (X.mark ok) := by
  rcases hX with hf | hc
  · left
    have hf' : (X.g.bad || X.hit || X.late) = true := hf
    change (X.g.bad || X.hit || (X.late || !ok)) = true
    rcases Bool.or_eq_true_iff.mp hf' with h12 | h3
    · rw [h12, Bool.true_or]
    · rw [h3, Bool.true_or, Bool.or_true]
  · exact Or.inr (hc.mono rfl fun _ hv => hv)

variable (H)

/-- **A public operation of the scheme on the oracles of G4a keeps a bad state bad.** -/
theorem base4a_run_badA {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hy : BadA y) (z : α × G3St H) (hz : z ∈ support ((simulateQ (base4a H) oa).run y)) :
    BadA z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (base4a H) BadA (fun t s hs w hw => base4a_badA H t s hs w hw) oa hy z hz

/-- **A public operation of the scheme keeps the relation** (`Sim/Plan.md`, G4, goal E2, a
public operation): run on the oracles of G4a and on those of G4 from related states, it
makes the same draws and leads to related states, unless the state of G4a is then bad. -/
theorem base4_run_rel (h : Party) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA ((simulateQ (base4a H) oa).run ya) ((simulateQ (base3 H) oa).run yb) :=
  RelLe.simulateQ_run (base4a H) (base3 H) (fun t s s' _ hR => base4_rel H h t s s' hR)
    (fun t s hs z hz => base4a_badA H t s hs z hz) oa ya yb (fun _ => R)

/-- A signing query with marks that is no `round2` is the query of G4a, with what is beside
the state left. -/
theorem signM_of_not_round2 (p : S.Piece) (q : SignQuery S)
    (hq : ∀ sid cmt, q ≠ .round2 sid cmt) (y : G3St H) (a : G4Aux S) :
    signM H p q y a = liftAux H a (sign4a H true p q y) := by
  cases q with
  | round2 sid cmt => exact absurd rfl (hq sid cmt)
  | start sid msg ctx => rfl
  | next sid => rfl
  | round3 sid w => rfl
  | finish sid z => rfl

/-- **A signing query of the adversary that is no `round2`**: if the query of G4a and the
query of G4 keep the relation of the two states, the query against the handler with marks
and the query against the signer of G4 keep the relation of the two games. -/
theorem implM_inr_rel (h : Party) (p : S.Piece) (q : SignQuery S)
    (hq : ∀ sid cmt, q ≠ .round2 sid cmt)
    (hsign : ∀ ya yb : G3St H, Rel4 H h ya yb →
      RelLe (Rel4 H h) BadA (sign4a H true p q ya) (sign4 H p q yb))
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr q)).run s)
      ((simRunImpl (sim4 H p) (Sum.inr q)).run s') := by
  rw [implM_run_inr, sim4_run_inr, signM_of_not_round2 H p q hq]
  unfold liftAux
  rw [Functor.map_map]
  exact RelLe.map (hsign s.1.2 s'.2 hR.2) _ _ (fun z hz => Bad4M.of_badA hz)
    fun a y1 y2 _ _ hR' => ⟨rfl, fun _ => ⟨congrArg (fun tr : SimTrack S => tr.after q) hR.1, hR'⟩⟩

end Group101Proof
