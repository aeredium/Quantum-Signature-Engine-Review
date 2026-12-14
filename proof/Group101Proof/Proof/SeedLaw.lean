import Group101Proof.Proof.HidingCond

/-!
# The law of the seed of a piece, as a step of a game

`Proof/Plan.md`, hop G6 and section 7.4, part d. Once the seed of the honest piece is 64
uniform bytes that nothing else reads, the piece derived from it may be replaced by a piece
drawn as the dealer draws one. `SeedPieceLaw` says that the two give every single piece the
same probability. Both are draws with finitely many outcomes, so they give every event the
same probability, and so does every game that goes on from the piece.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **A piece derived from a uniform seed is a piece of the dealer, in distribution.** -/
theorem seedPiece_evalDistEq (hlaw : SeedPieceLaw S) :
    (S.expandPiece <$> ($ᵗ B64 : ProbComp B64)) =ᵈ S.dealerPiece :=
  OracleComp.evalDistEq_of_forall_prEvent_eq_output hlaw

/-- **The step of the seed.** Whatever a game does with the piece, deriving the piece from 64
uniform bytes or drawing it as the dealer draws it gives every event of what the game returns
the same probability. -/
theorem seedPiece_bind (hlaw : SeedPieceLaw S) {α : Type} (f : S.Piece → ProbComp α)
    (P : α → Prop) :
    Pr{let a ← ($ᵗ B64 : ProbComp B64) >>= fun seed => f (S.expandPiece seed)}[P a] =
      Pr{let a ← S.dealerPiece >>= f}[P a] := by
  have h := ((seedPiece_evalDistEq S hlaw).bind_left f).prEvent_eq P
  rwa [bind_map_left] at h

end Group101Proof
