import Group101Proof.Final.Witness

/-!
# The hypotheses the statement carries can be met

The propositions of `Statement/Target.lean` name what they assume: the law of the seed of a
piece (`SeedPieceLaw`), the bounds on the hash queries of the scheme's own algorithms
(`HashCostBound`), the relation of the budget of the adversary of the ideal game to the other
numbers (`IdealBudget`), and the two hypotheses of the final step (`SimTransfersUpTo`,
`KeygenLaw`).
A proposition under premises that nothing satisfies would say nothing. Here:

* `seedPieceLaw_of_laws`: the law of the seed of a piece is the first property of `Laws`;
* `hashCostBound_of_le`: bounds that hold stay true when the numbers grow, so the numbers are
  honest upper bounds and nothing forces them to be exact;
* `idealBudget_iff`, `idealBudget_double`: the relation is an inequality between natural
  numbers, and for all values of the other numbers a finite `qROi` meets it;
* `hashCostBound_unitScheme`, `seedPieceLaw_unitScheme`: for the scheme with one value in every
  type the bounds hold with every number zero, and the law holds;
* `statement_hypotheses_satisfiable`: all five hold together for one scheme, one simulator and
  one family of forgers, the hypothesis on the simulator for all budgets and every term. It is
  a check of consistency and nothing more: that scheme's verifier accepts everything.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The law of the seed of a piece is the first property of `Laws`.** -/
theorem seedPieceLaw_of_laws (L : Laws S) : SeedPieceLaw S := L.seed_piece

variable {S}

/-- **Larger numbers bound as well.** If the hash queries of the scheme's algorithms are bounded
by the numbers `c`, they are bounded by any numbers that are at least as large, field by
field. -/
theorem hashCostBound_of_le {c c' : HashCost} (h : HashCostBound S c)
    (hk : c.keygen ≤ c'.keygen) (hs : c.sign ≤ c'.sign) (hv : c.verify ≤ c'.verify)
    (hh : c.hashCommit ≤ c'.hashCommit) (hc : c.challenge ≤ c'.challenge)
    (hb : c.combine ≤ c'.combine) (hg : c.gate ≤ c'.gate) : HashCostBound S c' where
  keygen := h.keygen.mono hk
  sign := fun pk sk m => (h.sign pk sk m).mono hs
  verify := fun pk m sig => (h.verify pk m sig).mono hv
  hashCommit := fun tr i w => (h.hashCommit tr i w).mono hh
  challenge := fun tr msg ctx w => (h.challenge tr msg ctx w).mono hc
  combine := fun pk msg ctx w z => (h.combine pk msg ctx w z).mono hb
  gate := fun pk msg ctx sig => (h.gate pk msg ctx sig).mono hg

variable (S)

/-- **The relation of the budgets, spelled out.** -/
theorem idealBudget_iff (c : HashCost) (nC qS qRO qROi : ℕ) :
    IdealBudget S c nC qS qRO qROi ↔
      2 * (qRO + (c.keygen + nC * (c.sign + 3 * c.verify) +
        qS * (4 * c.hashCommit + S.slots * (c.challenge + c.combine + c.gate)))) ≤ qROi :=
  Iff.rfl

/-- **The relation is met by a finite budget, whatever the other numbers are**: twice the real
adversary's hash queries and the cost of the honest party's operations. -/
theorem idealBudget_double (c : HashCost) (nC qS qRO : ℕ) :
    IdealBudget S c nC qS qRO (2 * (qRO + honestSchemeCost S c nC qS)) :=
  le_refl _

/-- A larger budget meets the relation too. -/
theorem idealBudget_mono (c : HashCost) (nC qS qRO : ℕ) {q q' : ℕ}
    (h : IdealBudget S c nC qS qRO q) (hq : q ≤ q') : IdealBudget S c nC qS qRO q' :=
  le_trans h hq

/-- **The bounds hold, with every number zero, for the scheme with one value in every type**:
none of its algorithms queries a hash. -/
theorem hashCostBound_unitScheme : HashCostBound unitScheme ⟨0, 0, 0, 0, 0, 0, 0⟩ where
  keygen := trivial
  sign := fun _ _ _ => trivial
  verify := fun _ _ _ => trivial
  hashCommit := fun _ _ _ => trivial
  challenge := fun _ _ _ _ => trivial
  combine := fun _ _ _ _ _ => trivial
  gate := fun _ _ _ _ => trivial

/-- **The law of the seed of a piece holds for the scheme with one value in every type.** -/
theorem seedPieceLaw_unitScheme : SeedPieceLaw unitScheme := by
  intro p
  have hp : ∀ x : unitScheme.Piece, x = p := fun x => (rfl : (x : Unit) = p)
  rw [prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x,
    prEvent_eq_one_of_forall_mem_support _ _ fun x _ => hp x]

/-- **The hypotheses of the statement hold together** for some scheme, some bounds, some
simulator and some family of forgers: the three of the step of the ceremony (with a finite
budget for all values of the other numbers) and the two of the final step, of which the
hypothesis on the simulator holds for all budgets and every term. -/
theorem statement_hypotheses_satisfiable :
    ∃ (S : Scheme) (c : HashCost) (sim : SignSimulator S)
      (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig)),
      SeedPieceLaw S ∧ HashCostBound S c ∧
        (∀ nC qS qRO : ℕ, ∃ qROi : ℕ, IdealBudget S c nC qS qRO qROi) ∧
        (∀ (qS qRO : ℕ) (delta : ℝ≥0∞), Statement.SimTransfersUpTo sim F qS qRO delta) ∧
        KeygenLaw S :=
  ⟨unitScheme, ⟨0, 0, 0, 0, 0, 0, 0⟩, lazySim unitScheme, refuseForger,
    seedPieceLaw_unitScheme, hashCostBound_unitScheme,
    fun nC qS qRO => ⟨_, idealBudget_double unitScheme _ nC qS qRO⟩,
    simTransfersUpTo_lazySim, keygenLaw_unitScheme⟩

end Group101Proof
