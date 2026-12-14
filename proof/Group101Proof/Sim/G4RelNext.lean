import Group101Proof.Sim.G4RelStart

/-!
# A `next` keeps the relation of the game G4a and the game G4

`Sim/Plan.md`, section 5, game G4, goal E2, the fourth kind of step: a `next`. In both games
it is the `next` of G3. Where the session may start another attempt, 32 uniform bytes are
drawn and noted as at a `start`; beyond the last attempt the session is closed; elsewhere
the query is refused.

* `next_rel`: the step;
* `implM_next_rel`: the query of the adversary.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **A `next` keeps the relation** (`Sim/Plan.md`, G4, goal E2, a `next`). -/
theorem next_rel (h : Party) (p : S.Piece) (sid : B32) (ya yb : G3St H) (R : Rel4 H h ya yb) :
    RelLe (Rel4 H h) BadA (sign4a H true p (.next sid) ya) (sign4 H p (.next sid) yb) := by
  change RelLe _ _
    ((fun r : Option B32 × G2St H => (r.1, ya.see r.1 r.2)) <$> signG H p (.next sid) ya.g)
    ((fun r : Option B32 × G2St H => (r.1, yb.see r.1 r.2)) <$> signG H p (.next sid) yb.g)
  by_cases hc : ∃ k ss, ya.g.st.key = some k ∧ ya.g.st.sess sid = some ss
  · obtain ⟨k, ss, hk, hs⟩ := hc
    have hk' : yb.g.st.key = some k := R.key.trans hk
    have hs' : yb.g.st.sess sid = some ss := by rw [R.sess]; exact hs
    by_cases hlt : ss.attempt < S.maxAttempts
    · rw [signG_next_some H p sid ya.g k ss hk hs hlt,
        signG_next_some H p sid yb.g k ss hk' hs' hlt, map_bind, map_bind]
      refine RelLe.bind_same _ fun c _ => ?_
      rw [map_pure, map_pure]
      exact RelLe.pure _ _ _ fun hnb => R.opened c sid _ hnb
    · rw [signG_next_last H p sid ya.g k ss hk hs hlt,
        signG_next_last H p sid yb.g k ss hk' hs' hlt, map_pure, map_pure]
      exact RelLe.pure _ _ _ fun _ => R.setSess_kb sid _
  · have hc' : ¬∃ k ss, yb.g.st.key = some k ∧ yb.g.st.sess sid = some ss := by
      rw [R.key, R.sess]
      exact hc
    rw [signG_next_none H p sid ya.g hc, signG_next_none H p sid yb.g hc', map_pure, map_pure]
    exact RelLe.pure _ _ _ fun _ => R.kb

/-- **A `next` of the adversary keeps the relation of the game with marks and the game
G4.** -/
theorem implM_next_rel (h : Party) (p : S.Piece) (sid : B32)
    (s : (SimTrack S × G3St H) × G4Aux S) (s' : SimTrack S × G3St H) (hR : Rel4M h s s') :
    RelLe (Rel4M h) Bad4M ((implM H p (Sum.inr (.next sid))).run s)
      ((simRunImpl (sim4 H p) (Sum.inr (.next sid))).run s') :=
  implM_inr_rel H h p _ (fun _ _ e => by cases e) (fun ya yb R => next_rel H h p sid ya yb R)
    s s' hR

end Group101Proof
