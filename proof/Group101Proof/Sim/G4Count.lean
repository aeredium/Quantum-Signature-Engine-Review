import Group101Proof.Sim.G4aG3
import Group101Proof.Sim.G2Count

/-!
# Two facts for the count of the hash inputs along the game G4

`Sim/Plan.md`, section 5, game G4, the route for the comparison, step (v). The game G4 puts
at a `round2`, on the list of the inputs asked, the input of the message hash of the session
and the input of the challenge hash of every slot; the budget `SimBudget` counts for every
slot the challenge, which by the shape of the hash asks exactly these two inputs.

* `challenge_cost_two`: under `HashCostBound` the challenge of one slot costs at least two
  queries;
* `challenge_run_held`: on the oracles of G3, from a state whose table holds the input of the
  message hash and the input of the challenge hash made of the value read from its answer,
  the challenge leaves the table and the list of the inputs asked.

This file does not prove the count itself: it needs that the table of G4 holds these inputs
when `round3` runs the slots. `Sim/G4CountRun.lean` proves the count (`g4_count`), with the
invariant of `Sim/G4Inv.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

include H in
/-- **The challenge of one slot costs at least two queries**, by the shape of the hash. -/
theorem challenge_cost_two {c : HashCost} (hc : HashCostBound S c) (msg : S.Msg) (ctx : S.Ctx) :
    2 ≤ c.challenge := by
  have h := hc.challenge default msg ctx 0
  rw [H.challenge_eq] at h
  have e : ∀ t, (liftM (S.roSpec.query t) : SchemeComp S _) =
      (liftM ((unifSpec + S.roSpec).query (Sum.inr t)) : SchemeComp S _) := fun _ => rfl
  rw [e, isQueryBoundP_query_bind_iff] at h
  have h1 : 0 < c.challenge := h.1.resolve_left (fun hn => hn rfl)
  obtain ⟨u, -⟩ := support_nonempty ($ᵗ S.roSpec.Range (H.muIn default msg ctx) :
    ProbComp (S.roSpec.Range (H.muIn default msg ctx)))
  have h2 := h.2 u
  rw [e, isQueryBoundP_query_bind_iff] at h2
  have h3 := h2.1.resolve_left (fun hn => hn rfl)
  have hp : isChooseSchemeHash S (Sum.inr (H.muIn default msg ctx)) = true := rfl
  rw [ite_eq_left hp] at h3
  omega

/-- **The challenge at inputs that the table holds leaves the table and the list of the
inputs asked**, on the oracles of G3. -/
theorem challenge_run_held (tr : B64) (msg : S.Msg) (ctx : S.Ctx) (w : S.Rk) (y : G3St H)
    (a : S.roSpec.Range (H.muIn tr msg ctx))
    (b : S.roSpec.Range (H.chalIn (H.muRead tr msg ctx a) (H.high w)))
    (ha : y.g.st.tab (H.muIn tr msg ctx) = some a)
    (hb : y.g.st.tab (H.chalIn (H.muRead tr msg ctx a) (H.high w)) = some b)
    (z : _ × G3St H) (hz : z ∈ support ((simulateQ (base3 H) (S.challenge tr msg ctx w)).run y)) :
    z.2.g.st.tab = y.g.st.tab ∧ z.2.g.st.asked = y.g.st.asked := by
  rw [H.challenge_eq] at hz
  simp only [simulateQ_bind, StateT.run_bind] at hz
  obtain ⟨r1, hr1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [base3_roQuery, hash3_run_some H _ y a ha] at hr1
  rw [mem_pure_eq hr1] at hz
  obtain ⟨r2, hr2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [base3_roQuery] at hr2
  change r2 ∈ support ((hash3 H (H.chalIn (H.muRead tr msg ctx a) (H.high w))).run
    (y.see none (y.g.kb y.g))) at hr2
  rw [hash3_run_some H _ (y.see none (y.g.kb y.g)) b hb] at hr2
  rw [mem_pure_eq hr2] at hz
  rw [simulateQ_pure] at hz
  rw [mem_pure_eq hz]
  exact ⟨rfl, rfl⟩

end Group101Proof
