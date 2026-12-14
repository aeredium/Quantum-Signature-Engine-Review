import Group101Proof.Sim.G4aG3
import Group101Proof.Sim.G3Count

/-!
# The count of the hash inputs along the game G4a

`Sim/Plan.md`, section 5, game G4, the count. The game G4a is the game G3 for every event
that does not read the answers kept (`g4a_eq_g3`). An event that never happens in the game
G3 has probability 0 there, so it has probability 0 in the game G4a, so it happens in no run
of the game G4a. The count of the game G3 (`g3_count`) reads the list of the inputs asked
and the list `seen`, and no answer kept: so it holds at the end of every run of G4a, with no
condition on a flag.

* `g4a_support_of_g3`: what holds of every last state of G3 with the answers kept erased
  holds of every last state of G4a with the answers kept erased;
* `g4a_count`: the count along the game G4a.

The count is of the two lists. The answers kept beside the table are on neither list and
are not counted here.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-- **What holds at the end of every run of G3 holds at the end of every run of G4a**, for a
property that does not read the answers kept. No hypothesis. -/
theorem g4a_support_of_g3 (A : IdealAdversary S) (P : Bool × G3St H → Prop)
    (h : ∀ z ∈ support (g3Run H A), P (z.1, z.2.eraseP)) :
    ∀ z ∈ support (g4aRun H A), P (z.1, z.2.eraseP) := by
  have h3 : Pr{let z ← g3Run H A}[¬P (z.1, z.2.eraseP)] = 0 :=
    (OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz hn => hn (h z hz)
  have h4 : Pr{let z ← g4aRun H A}[¬P (z.1, z.2.eraseP)] = 0 :=
    (g4a_eq_g3 H A fun r => ¬P r).trans h3
  intro z hz
  by_contra hn
  exact (OracleComp.prEvent_eq_zero_iff _ _).1 h4 z hz hn

/-- **The count along the game G4a** (`Sim/Plan.md`, G4). Under `HashCostBound` and
`SimBudget`, for an adversary that starts at most `qS` attempts and asks the hash functions
at most `qRO` times: at the end of the game G4a the list of the inputs asked holds at most
`qROs` inputs and the list `seen` at most `qROs + 2 · qS` values. -/
theorem g4a_count {c : HashCost} {qS qRO qROs : ℕ} (hc : HashCostBound S c)
    (hb : SimBudget S c qS qRO qROs) (A : IdealAdversary S) (hA : A.Bounded qS qRO)
    (z : Bool × G3St H) (hz : z ∈ support (g4aRun H A)) :
    z.2.g.st.asked.length ≤ qROs ∧ z.2.seen.length ≤ qROs + 2 * qS :=
  g4a_support_of_g3 H A
    (fun r => r.2.g.st.asked.length ≤ qROs ∧ r.2.seen.length ≤ qROs + 2 * qS)
    (fun z hz => g3_count H hc hb A hA z hz) z hz

end Group101Proof
