import Group101Proof.Proof.SeedHop

/-!
# The third hop: the commitment to the honest partial public key is 32 uniform bytes

`Proof/Plan.md`, sections 8.2 (F7, step 3) and 9. In the game after the second hop the honest
piece of the guessed ceremony is drawn as the dealer draws one, at the round 3 query, and the
honest party commits to its partial public key at once. The run from there to the round 4
query does not read the piece (`log_frame_piece`), so the game is in the form of `hideRealC`
with the piece as the hidden value (`seedGame_eq_pieceReal`). `deferred_hiding_cond` with the
input of the commitment to the partial public key gives the hop (`piece_hop`), at the cost
`(qH + 16 * nC) * partialKeyGuess S`.

`pieceGame S A i` is the game `G^3_i`: in the guessed ceremony the answer of round 3 is 32
uniform bytes; the piece is drawn at the round 4 query, and the table is then given those
bytes as its answer at the commitment input of the partial public key.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- One query to `H`, with the list. -/
theorem logW_run_hashH (h : Party) (q : HashQuery S) (l : HLog S) :
    (simulateQ (logW S h) (hashH S q)).run l =
      (liftM ((World S).query (Sum.inr (Sum.inr q))) : OracleComp (World S) _) >>= fun u =>
        pure (u, logPush S h (Sum.inr (Sum.inr q)) u l) := by
  have e := simulateQ_run_query_bind (logW S h) (Sum.inr (Sum.inr q))
    (fun u => (pure u : OracleComp (World S) _)) l
  rw [bind_pure] at e
  change (simulateQ (logW S h)
    (liftM ((World S).query (Sum.inr (Sum.inr q))) : OracleComp (World S) _)).run l = _
  rw [e, logW_apply, bind_assoc]
  refine bind_congr fun u => ?_
  rw [pure_bind]
  rfl

/-- The honest party's own commitment to a partial public key is not written to the list. -/
theorem logPush_commitT_own (h : Party) (ctx : B64) (t : S.Rk) (u : B32) (l : HLog S) :
    logPush S h (Sum.inr (Sum.inr (.commitT ctx h t))) u l = l := by
  simp [logPush, logged]

/-- The matrix seed of the hop. -/
def privRho : PrivSt S → B32
  | .inl d => d.rho
  | .inr _ => default

/-- A piece that stands in the state where the honest piece is not drawn yet. -/
def piece0 : S.Piece := S.expandPiece default

/-- The state after round 3 of the guessed ceremony, with a piece, a partial public key and a
commitment. -/
def r3State (d : PrivData S) (p : S.Piece) (t : S.Rk) (dc : B32) : LogState S :=
  setCer S d.s d.n (.sent3 d.lpks d.ctx d.c d.r ⟨d.rho, p, t, dc⟩) d.s.log

/-- Putting a piece into the state after round 3. -/
theorem r3State_setPiece (d : PrivData S) (p p' : S.Piece) (t t' : S.Rk) (dc : B32) :
    mapLog S d.n (setPiece S p t) (r3State S d p' t' dc) = r3State S d p t dc := by
  unfold r3State setCer mapLog mapCer
  simp [Function.update_idem, setPiece]

/-- **The rest of the game from the honest piece, cut at the round 4 query**: the commitment
to the partial public key; the run of the adversary from the answer of round 3 until the
round 4 query of the guessed ceremony, from the state with another piece in the place of the
honest one; then the piece is put in and the rest of the game runs. -/
theorem hopP_eq (h : Party) (d : PrivData S) (p : S.Piece) :
    hopP S h d p =
      (liftM ((World S).query (Sum.inr (Sum.inr (.commitT d.ctx h (S.partialKey d.rho p))))) :
          OracleComp (World S) B32) >>= fun dc =>
        runUntil (logImpl S h d.lpk d.lsk) (fun t _ => isRound4 S d.n t) (d.k (some dc))
            (r3State S d (piece0 S) 0 dc) >>= fun z4 =>
          logTail S h d.lpk d.lsk
            (z4.1, mapLog S d.n (setPiece S p (S.partialKey d.rho p)) z4.2) := by
  unfold hopP
  refine (congrArg (· >>= _) (logW_run_hashH S h _ _)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun dc => ?_)
  refine (pure_bind _ _).trans ?_
  change (simulateQ (logImpl S h d.lpk d.lsk) (d.k (some dc))).run
      (setCer S d.s d.n (.sent3 d.lpks d.ctx d.c d.r ⟨d.rho, p, S.partialKey d.rho p, dc⟩)
        (logPush S h (Sum.inr (Sum.inr (.commitT d.ctx h (S.partialKey d.rho p)))) dc
          d.s.log)) >>= logEnd S h = _
  rw [logPush_commitT_own S h d.ctx (S.partialKey d.rho p) dc d.s.log,
    run_logEnd_eq_cut S h d.lpk d.lsk (fun t _ => isRound4 S d.n t)]
  have hst : setCer S d.s d.n (.sent3 d.lpks d.ctx d.c d.r
      ⟨d.rho, p, S.partialKey d.rho p, dc⟩) d.s.log =
      mapLog S d.n (setPiece S p (S.partialKey d.rho p)) (r3State S d (piece0 S) 0 dc) :=
    (r3State_setPiece S d p (piece0 S) (S.partialKey d.rho p) 0 dc).symm
  have hrank : 3 ≤ cerRank S ((r3State S d (piece0 S) 0 dc).hon.cer d.n) := by
    unfold r3State setCer
    simp [cerRank]
  rw [hst, log_frame_piece S h d.lpk d.lsk d.n p (S.partialKey d.rho p) (isRound4 S d.n)
    (isRound4_self S d.n) _ _ hrank, bind_map_left]

/-- The second stage of the third hop: the run from the answer of round 3 until the round 4
query of the guessed ceremony. -/
def pieceD (h : Party) : PrivSt S → B32 → OracleComp (World S) (Option (LogStop S))
  | .inl d, dc =>
    some <$> runUntil (logImpl S h d.lpk d.lsk) (fun t _ => isRound4 S d.n t) (d.k (some dc))
      (r3State S d (piece0 S) 0 dc)
  | .inr _, _ => pure none

/-- The third stage of the third hop: the piece is put into the state and the rest of the game
runs, from the table as it stands. -/
def pieceE (h : Party) :
    PrivSt S → Option (LogStop S) → S.Piece → WCache S → ProbComp (LogRes S)
  | .inl d, some z4, p, c =>
    Prod.fst <$> worldRun S (logTail S h d.lpk d.lsk
      (z4.1, mapLog S d.n (setPiece S p (S.partialKey d.rho p)) z4.2)) c
  | _, _, _, _ => pure (noRes S)

/-- **The game after the second hop, in the form of the third hop.** -/
def pieceReal (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideRealC (spec := S.roSpec + cerSpec S)
    (fun s p => commitTPieceInput S A.honest (privCtx S s) (privRho S s) p)
    (fun _ _ (y : B32) => y) (fun _ => S.dealerPiece) (privA S A i) Sum.isLeft
    (pieceD S A.honest) (pieceE S A.honest) (privElse S) ∅

/-- **The game after the third hop** (the game `G^3_i` of the plan): in the ceremony opened by
the start query of number `i`, the answer of round 3 is 32 uniform bytes; the honest piece is
drawn at the round 4 query, and the table is then given those bytes as its answer at the
commitment input of the partial public key. -/
def pieceGame (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideIdealC (spec := S.roSpec + cerSpec S)
    (fun s p => commitTPieceInput S A.honest (privCtx S s) (privRho S s) p)
    (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32)) (fun _ => S.dealerPiece)
    (privA S A i) Sum.isLeft (pieceD S A.honest) (pieceE S A.honest) (privElse S) ∅

/-- **The game after the second hop is the game in the form of the third hop.** -/
theorem seedGame_eq_pieceReal (A : Adversary S) (i : ℕ) :
    seedGame S A i = pieceReal S A i := by
  unfold seedGame pieceReal hideRealC
  change worldRun S (privA S A i) ∅ >>= _ = worldRun S (privA S A i) ∅ >>= _
  refine bind_congr fun z => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change _ = (if true = true then _ else _)
    rw [ite_eq_left rfl]
    change S.dealerPiece >>= _ = S.dealerPiece >>= _
    refine bind_congr fun p => ?_
    change Prod.fst <$> worldRun S (hopP S A.honest d p) c =
      worldRun S ((liftM ((World S).query
          (Sum.inr (Sum.inr (.commitT d.ctx A.honest (S.partialKey d.rho p))))) :
            OracleComp (World S) B32) >>= fun dc => pieceD S A.honest (Sum.inl d) dc) c >>=
        fun w => pieceE S A.honest (Sum.inl d) w.1 p w.2
    rw [hopP_eq, ← bind_assoc, worldRun_bind, map_bind]
    change _ = worldRun S ((liftM ((World S).query
        (Sum.inr (Sum.inr (.commitT d.ctx A.honest (S.partialKey d.rho p))))) :
          OracleComp (World S) B32) >>= fun dc =>
        some <$> runUntil (logImpl S A.honest d.lpk d.lsk) (fun t _ => isRound4 S d.n t)
          (d.k (some dc)) (r3State S d (piece0 S) 0 dc)) c >>= _
    have eQ : ∀ (Q : OracleComp (World S) B32) (R : B32 → OracleComp (World S) (LogStop S)),
        (Q >>= fun dc => some <$> R dc) = some <$> (Q >>= R) :=
      fun Q R => (map_bind _ _ _).symm
    rw [eQ, worldRun_map, bind_map_left]
    rfl
  | inr f =>
    change _ = (if false = true then _ else _)
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-! ## The budget of the two stages -/

/-- What follows the first stage in the budget of the third hop: a draw `u` in the place of the
commitment, and the second stage. -/
def pieceT (h : Party) (u : ProbComp B32) (s : PrivSt S) : OracleComp (World S) (PrivSt S) :=
  (liftM u : OracleComp (World S) B32) >>= fun c => (fun _ => s) <$> pieceD S h s c

theorem pieceT_inr_bound (h : Party) (u : ProbComp B32)
    (f : B32 → OracleComp (World S) (LogRes S)) (m : ℕ) :
    IsQueryBoundP (pieceT S h u (Sum.inr f))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m := by
  unfold pieceT
  refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun c _ => ?_) (m := m) (by omega)
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_pure _ _ _

theorem pieceT_tailBound (h : Party) (u : ProbComp B32) : TailBound S (pieceT S h u) := by
  intro d qH nC φ hH hC hφ hcer
  unfold pieceT
  refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun dc _ => ?_)
    (m := qH + 16 * nC + (φ + 8 - 14)) (by omega)
  rw [isQueryBoundP_map_iff]
  change IsQueryBoundP (some <$> runUntil (logImpl S h d.lpk d.lsk)
    (fun t _ => isRound4 S d.n t) (d.k (some dc)) (r3State S d (piece0 S) 0 dc)) _ _
  rw [isQueryBoundP_map_iff]
  refine log_runUntil_alone S h d.lpk d.lsk _ _ (hH _) (hC _) _ ?_
  have key := cerPotential_update_le S d.s.hon.cer d.n
    (.sent3 d.lpks d.ctx d.c d.r ⟨d.rho, piece0 S, 0, dc⟩) hφ (r := 8) (by simp [cerRemaining])
  rw [hcer] at key
  exact key

/-! ## The hop -/

/-- **The third hop.** For every adversary within its budgets, every number `i` and every
event `P` of what the game returns: the probability of `P` in the game after the second hop is
at most its probability in the game in which the commitment to the honest partial public key
of the guessed ceremony is 32 uniform bytes, plus `(qH + 16 * nC) * partialKeyGuess S`. -/
theorem piece_hop (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) (P : LogRes S → Prop) :
    Pr{let a ← seedGame S A i}[P a] ≤
      Pr{let a ← pieceGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S := by
  rw [seedGame_eq_pieceReal]
  exact (deferred_hiding_cond (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s p => commitTPieceInput S A.honest (privCtx S s) (privRho S s) p) (fun _ _ => rfl)
    (fun _ => S.dealerPiece) _
    (fun s t => commitTPieceInput_guess S A.honest (privCtx S s) (privRho S s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) (privA S A i) Sum.isLeft (pieceD S A.honest)
    (privA_budget_of S _ (pieceT_inr_bound S A.honest ($ᵗ B32 : ProbComp B32))
      (pieceT_tailBound S A.honest ($ᵗ B32 : ProbComp B32)) A hA i)
    (pieceE S A.honest) (privElse S) ∅ (fun _ _ => rfl) P).1

/-- **The first three hops together.** For every adversary within its budgets, under the law
of the seed of a piece, every number `i` and every event `P` of what the game returns:
`Pr[P in the game with the list] ≤ Pr[P in G^3_i] + Q / 2^256 + Q * partialKeyGuess S`, with
`Q = qH + 16 * nC`. -/
theorem logGame_le_pieceGame (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] ≤
      Pr{let a ← pieceGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  (logGame_le_seedGame S hlaw A hA i P).trans (add_le_add (piece_hop S A hA i P) le_rfl)

end Group101Proof
