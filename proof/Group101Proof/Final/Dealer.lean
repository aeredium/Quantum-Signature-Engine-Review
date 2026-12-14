import Group101Proof.Final.FinalStep

/-!
# The paper's game is the ideal game of the dealer's adversary

`docs/statement.md` says that the ideal game played by `A.toIdeal` is the paper's game played by
`A`. Here that is a theorem, for every scheme (`Final/Plan.md`, FS5): the dealer draws the three
pieces in the order of the parties, the ideal game draws the adversary's two first and the honest
one last, and three draws that do not read each other may be made in any order.

With it the paper's theorem, in the statement's terms, follows from the two lemmas
(`paperTheorem_of_two_lemmas`), and from the simulation lemma alone for the named programs
(`paperTheorem_final`); the hypotheses of the simulation lemma and the two of the final step
are premises that the paper's theorem carries.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- Three draws of one distribution may be rotated: the third value may take the first place. -/
theorem prEvent_rotate3 {α β : Type} (d : ProbComp α) (G : α → α → α → ProbComp β)
    (p : β → Prop) :
    prEvent (p <$> (d >>= fun x => d >>= fun y => d >>= fun z => G x y z)) =
      prEvent (p <$> (d >>= fun u => d >>= fun v => d >>= fun w => G w u v)) := by
  have h1 : prEvent (p <$> (d >>= fun u => d >>= fun v => d >>= fun w => G w u v)) =
      prEvent (p <$> (d >>= fun u => d >>= fun w => d >>= fun v => G w u v)) := by
    refine prEvent_bind_congr _ _ _ _ _ fun u => ?_
    simp only [map_bind]
    exact prEvent_bind_bind_swap _ _ _
  rw [h1]
  simp only [map_bind]
  exact prEvent_bind_bind_swap _ _ _

/-- The rotation the other way: the first value may take the third place. -/
theorem prEvent_rotate3' {α β : Type} (d : ProbComp α) (G : α → α → α → ProbComp β)
    (p : β → Prop) :
    prEvent (p <$> (d >>= fun x => d >>= fun y => d >>= fun z => G x y z)) =
      prEvent (p <$> (d >>= fun u => d >>= fun v => d >>= fun w => G v w u)) :=
  (prEvent_rotate3 d (fun x y z => G y z x) p).symm

variable {S : Scheme}

/-- **The paper's game is the ideal game of `A.toIdeal`.** For every scheme and every adversary
of the paper's game, whichever party is honest: its advantage in the paper's game with a dealer
is its advantage, as an adversary of the ideal game that draws its own two pieces, in the ideal
game. -/
theorem dealerAdvantage_eq_idealAdvantage (A : DealerAdversary S) :
    dealerAdvantage S A = idealAdvantage S A.toIdeal := by
  obtain ⟨h, main⟩ := A
  unfold dealerAdvantage idealAdvantage
  rw [schemeRuntime_evalDist_true, schemeRuntime_evalDist_true]
  unfold dealerGame idealGame idealKeyGen DealerAdversary.toIdeal
  simp only [bind_assoc, pure_bind, run'_lift_bind]
  refine prEvent_bind_congr _ _ _ _ _ fun rho => ?_
  fin_cases h
  · refine (prEvent_rotate3 _ _ _).trans ?_
    simp [Function.update]
  · refine (prEvent_rotate3' _ _ _).trans ?_
    simp [Function.update]
  · simp [Function.update]

variable (S)

/-- **The two lemmas give the paper's theorem.** For every scheme, simulator, programs, terms,
budgets and term of the hypothesis on the simulator: `lemmaSimulation` and `lemmaFinalStep`,
at the same budgets `qS` and `qRO`, give `paperTheorem`. -/
theorem paperTheorem_of_two_lemmas (sim : SignSimulator S) (R : Reductions S) (T : Terms)
    (H : HashShape S) (F : RejShape S) (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool)
    (c : HashCost) (qS qRO qROs : ℕ) (delta : ℝ≥0∞)
    (ha : lemmaSimulation S sim R T H F short coin c qS qRO qROs)
    (hb : lemmaFinalStep S sim R qS qRO delta) :
    paperTheorem S sim R T H F short coin c qS qRO qROs delta :=
  paperTheorem_of_lemmas S sim R T H F short coin c qS qRO qROs delta ha hb fun A =>
    (dealerAdvantage_eq_idealAdvantage A).le

variable {S}

/-- **The paper's theorem from the simulation lemma, for the named programs.** If the simulation
lemma holds for a simulator and the programs `finalReductions sim F K R₀`, then the paper's
theorem for three parties of three holds in the statement's terms. Its premises are carried by
the proposition: the seven of the simulation lemma, and the two of the final step, that the
simulator is faithful to the game's oracle for `F` up to `delta`, for the adversaries within
the budgets, and that the law of key generation holds. -/
theorem paperTheorem_final (sim : SignSimulator S)
    (F : IdealAdversary S → B32 → S.Rk → SchemeComp S (S.Msg × S.Ctx × S.Sig))
    (K : KeyResampler S) (R₀ : Reductions S) (T : Terms) (H : HashShape S) (Fr : RejShape S)
    (short : S.Chal → S.Piece → Prop) (coin : ProbComp Bool) (c : HashCost) (qS qRO qROs : ℕ)
    (delta : ℝ≥0∞)
    (ha : lemmaSimulation S sim (finalReductions sim F K R₀) T H Fr short coin c qS qRO qROs) :
    paperTheorem S sim (finalReductions sim F K R₀) T H Fr short coin c qS qRO qROs delta :=
  paperTheorem_of_two_lemmas S sim _ T H Fr short coin c qS qRO qROs delta ha
    (lemmaFinalStep_final sim F K R₀ qS qRO delta)

end Group101Proof
