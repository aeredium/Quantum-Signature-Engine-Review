import Group101Proof.Proof.FourHops
import Group101Proof.Proof.EagerTable

/-!
# An answer drawn early, through the game after the third hop

`Proof/Plan.md`, section 8.2 (F7, step 5). The last hop writes the matrix seed into the table
when the honest random string is drawn, in the place of leaving it to the oracle. What follows
that moment in the game after the fourth hop is not one program over the oracles of the world:
it is a program, then the game after the third hop (`pieceK`), which runs a program, writes the
commitment to the partial public key into the table, and runs another program. So
`eager_fresh_answer` does not apply as it stands.

`eager_then_pieceK` is the statement that does: at an input `X` with no answer in the table,
other than the commitment inputs of the honest partial public key, drawing the answer first
and writing it, or leaving it to the oracle, gives every event of what the game returns the
same probability, for a program followed by `pieceK`. The proof uses `eager_fill` for each
program in turn and moves the filling past the write (`pieceK_eager`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **An answer drawn early, for the outcome of one program.** -/
theorem eager_end {α : Type} (X : (S.roSpec + cerSpec S).Domain) (oa : OracleComp (World S) α)
    (c : WCache S) (hc : c X = none) (G : α → ProbComp Prop) :
    prEvent (($ᵗ (S.roSpec + cerSpec S).Range X : ProbComp _) >>= fun y =>
        (Prod.fst <$> worldRun S oa (c.cacheQuery X y)) >>= G) =
      prEvent ((Prod.fst <$> worldRun S oa c) >>= G) := by
  simp only [bind_map_left]
  exact (eager_fresh_answer (spec := S.roSpec + cerSpec S) oa X G c hc).symm

/-- **An answer drawn early, for the game after the third hop from its first stage on.** `X`
is an input with no answer in the table, other than every commitment input of the honest
partial public key. -/
theorem pieceK_eager (h : Party) (X : (S.roSpec + cerSpec S).Domain)
    (hXW : ∀ ctx rho p, X ≠ commitTPieceInput S h ctx rho p) (x : PrivSt S) (c1 : WCache S)
    (hc : c1 X = none) (G : LogRes S → ProbComp Prop) :
    prEvent (($ᵗ (S.roSpec + cerSpec S).Range X : ProbComp _) >>= fun y =>
        pieceK S h (x, c1.cacheQuery X y) >>= G) =
      prEvent (pieceK S h (x, c1) >>= G) := by
  cases x with
  | inr f =>
    simp only [pieceK, bind_assoc]
    rw [prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun kh _ => ?_
    exact eager_end S X (f kh) c1 hc G
  | inl d =>
    simp only [pieceK, bind_assoc]
    rw [prEvent_bind_bind_swap]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun dc _ => ?_
    refine (eager_fill (spec := S.roSpec + cerSpec S) (pieceD S h (Sum.inl d) dc) X
      (fun w => S.dealerPiece >>= fun p =>
        pieceE S h (Sum.inl d) w.1 p
          (w.2.cacheQuery (commitTPieceInput S h d.ctx d.rho p) dc) >>= G) c1 hc).symm.trans ?_
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
    rcases hw : w.2 X with _ | u
    · rw [fillAt_of_none X w hw, bind_assoc]
      simp only [pure_bind]
      rw [prEvent_bind_bind_swap]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun p _ => ?_
      have hcomm : ∀ y, (w.2.cacheQuery X y).cacheQuery (commitTPieceInput S h d.ctx d.rho p) dc =
          (w.2.cacheQuery (commitTPieceInput S h d.ctx d.rho p) dc).cacheQuery X y :=
        fun y => QueryCache.cacheQuery_comm _ (hXW d.ctx d.rho p) y dc
      simp only [hcomm]
      have hc' : (w.2.cacheQuery (commitTPieceInput S h d.ctx d.rho p) dc) X = none :=
        (QueryCache.cacheQuery_of_ne _ _ (hXW d.ctx d.rho p)).trans hw
      rcases w with ⟨_ | z4, c2⟩
      · exact OracleComp.prEvent_bind_const _ _
      · exact eager_end S X _ _ hc' G
    · rw [fillAt_of_some X w (by rw [hw]; rfl), pure_bind]

/-- **An answer drawn early, for a program followed by the game after the third hop.** -/
theorem eager_then_pieceK (h : Party) (X : (S.roSpec + cerSpec S).Domain)
    (hXW : ∀ ctx rho p, X ≠ commitTPieceInput S h ctx rho p)
    (prog : OracleComp (World S) (PrivSt S)) (c : WCache S) (hc : c X = none)
    (G : LogRes S → ProbComp Prop) :
    prEvent (($ᵗ (S.roSpec + cerSpec S).Range X : ProbComp _) >>= fun y =>
        (worldRun S prog (c.cacheQuery X y) >>= pieceK S h) >>= G) =
      prEvent ((worldRun S prog c >>= pieceK S h) >>= G) := by
  simp only [bind_assoc]
  refine (eager_fill (spec := S.roSpec + cerSpec S) prog X
    (fun z => pieceK S h z >>= G) c hc).symm.trans ?_
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rcases hz : z.2 X with _ | u
  · rw [fillAt_of_none X z hz, bind_assoc]
    simp only [pure_bind]
    exact pieceK_eager S h X hXW z.1 z.2 hz G
  · rw [fillAt_of_some X z (by rw [hz]; rfl), pure_bind]

end Group101Proof
