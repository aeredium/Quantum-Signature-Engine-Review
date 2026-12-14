import Group101Proof.Proof.PrivateHop

/-!
# The second hop: the honest piece of the guessed ceremony is the dealer's draw

`Proof/Plan.md`, sections 8.2 (F7, step 2) and 9. After the first hop the seed of the honest
piece of the guessed ceremony is 64 uniform bytes that nothing else reads, and the game goes on
from the piece derived from them (`hopP`, `hopD_eq`). Under `SeedPieceLaw` the piece may be
drawn as the dealer draws it, at no cost (`seed_hop`, from `seedPiece_bind`).

`seedGame S A i` is the game `G^2_i`. It is written without the draw of the private value
after the second stage and without the write into the table, which the first hop leaves and
which no event of what the game returns can see (`prEvent_drop_draw`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- A draw whose value is not used does not change the probability of what follows. -/
theorem prEvent_drop_draw {α X : Type} (M : ProbComp α) (samp : ProbComp X)
    (G : α → ProbComp Prop) :
    prEvent (M >>= fun w => samp >>= fun _ => G w) = prEvent (M >>= G) :=
  OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ =>
    OracleComp.prEvent_bind_const samp (G w)

/-- **The rest of the game from the honest piece**: its partial public key and the commitment
to it; the answer of round 3; the run of the adversary to its end; and the end of the game. -/
def hopP (h : Party) (d : PrivData S) (piece : S.Piece) : OracleComp (World S) (LogRes S) :=
  (simulateQ (logW S h) (hCommitT S d.ctx h (S.partialKey d.rho piece))).run d.s.log >>= fun dd =>
    (simulateQ (logImpl S h d.lpk d.lsk) (d.k (some dd.1))).run
        (setCer S d.s d.n (.sent3 d.lpks d.ctx d.c d.r
          ⟨d.rho, piece, S.partialKey d.rho piece, dd.1⟩) dd.2) >>=
      logEnd S h

/-- The rest of the game from the seed is the rest of the game from the piece derived from
it. -/
theorem hopD_eq (h : Party) (d : PrivData S) (seed : B64) :
    hopD S h d seed = hopP S h d (S.expandPiece seed) := rfl

/-- What follows the first stage in the game after the second hop: where the hop is taken the
piece is drawn as the dealer draws it and the game goes on from it; elsewhere a private value
is drawn and the rest of the game runs. -/
def seedK (h : Party) (x : PrivSt S × WCache S) : ProbComp (LogRes S) :=
  match x.1 with
  | .inl d => S.dealerPiece >>= fun piece => Prod.fst <$> worldRun S (hopP S h d piece) x.2
  | .inr f => ($ᵗ B32 : ProbComp B32) >>= fun kh => Prod.fst <$> worldRun S (f kh) x.2

/-- **The game after the second hop** (the game `G^2_i` of the plan): in the ceremony opened by
the start query of number `i`, the honest piece is drawn as the dealer draws a piece. -/
def seedGame (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  worldRun S (privA S A i) ∅ >>= seedK S A.honest

/-- **The second hop.** Under the law of the seed of a piece, for every number `i` and every
event `P` of what the game returns, the game after the first hop and the game in which the
honest piece of the guessed ceremony is the dealer's draw give `P` the same probability. -/
theorem seed_hop (hlaw : SeedPieceLaw S) (A : Adversary S) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let a ← privGame S A i}[P a] = Pr{let a ← seedGame S A i}[P a] := by
  unfold privGame hideIdealC seedGame
  change prEvent ((fun a => P a) <$> (worldRun S (privA S A i) ∅ >>= _)) =
    prEvent ((fun a => P a) <$> (worldRun S (privA S A i) ∅ >>= _))
  rw [map_bind, map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change prEvent ((fun a => P a) <$> (if true = true then _ else _)) = _
    rw [ite_eq_left rfl]
    change prEvent ((fun a => P a) <$> (($ᵗ B64 : ProbComp B64) >>= fun seed =>
        worldRun S (hopD S A.honest d seed) c >>= fun w =>
          ($ᵗ B32 : ProbComp B32) >>= fun _ => pure w.1)) =
      prEvent ((fun a => P a) <$> (S.dealerPiece >>= fun piece =>
        Prod.fst <$> worldRun S (hopP S A.honest d piece) c))
    have key := seedPiece_bind S hlaw
      (fun piece => Prod.fst <$> worldRun S (hopP S A.honest d piece) c) P
    refine Eq.trans ?_ key
    simp only [map_bind, map_pure, hopD_eq, Functor.map_map]
    refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun seed _ => ?_
    rw [map_eq_bind_pure_comp]
    exact prEvent_drop_draw _ _ _
  | inr f =>
    change prEvent ((fun a => P a) <$> (if false = true then _ else _)) = _
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-- **The first two hops together.** For every adversary within its budgets, under the law of
the seed of a piece: the probability of an event of what the game returns, in the game with
the list, is at most its probability in the game `G^2_i` plus `(qH + 16 * nC) / 2^256`. -/
theorem logGame_le_seedGame (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] ≤
      Pr{let a ← seedGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← seed_hop S hlaw A i P]
  exact private_hop S A hA i P

end Group101Proof
