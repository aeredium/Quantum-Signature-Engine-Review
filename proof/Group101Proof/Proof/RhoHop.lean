import Group101Proof.Proof.EagerPiece
import Group101Proof.Proof.FamilyFresh
import Group101Proof.Proof.Reduction

/-!
# The fifth hop: the matrix seed is drawn early and written at the round 2 query

`Proof/Plan.md`, section 8.2 (F7, step 5). After the fourth hop the honest random string of
the guessed ceremony is drawn at the round 2 query. At that moment an input `X` that holds the
string is chosen from what the game holds (`RhoPick`, `PickOK`); in the game after the fifth
hop (`rhoGame`) a uniform answer is drawn and written into the table at `X` then, in the place
of being left to the oracle.

The hop (`rho_hop`): for every event of what the game returns, the game after the fourth hop
is at most the game after the fifth hop plus `(qH + 16 * nC) / 2^256`. The cost is the chance
that an input which holds the string has an answer when the string is drawn
(`honest_string_fresh` for the two stages of the fourth hop as one program, `strBadGame`).
Where it has none, the two games give every event the same probability
(`eager_then_pieceK`).

`rhoPick` is the choice the reduction makes: the input of the matrix seed formed by the honest
string and the two strings read from the list at the two commitments of the round 2 query
(`extractR`). `rhoGame S (rhoPick S h) A i` is the game `G^5_i`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The game after the fourth hop, from its first stage -/

/-- What follows the first stage in the game after the fourth hop. -/
def strIdealK (h : Party) (x : StrSt S × WCache S) : ProbComp (LogRes S) :=
  match x.1 with
  | .inl d =>
    ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
      worldRun S (strD S h (Sum.inl d) c0) x.2 >>= fun w =>
        ($ᵗ B32 : ProbComp B32) >>= fun r =>
          strE S h (Sum.inl d) w.1 r (w.2.cacheQuery (commitRInput S h d.ctx r) c0)
  | .inr f => strElse S (Sum.inr f) x.2

/-- The game after the fourth hop is its first stage followed by `strIdealK`. -/
theorem stringGame_eq (A : Adversary S) (i : ℕ) :
    stringGame S A i = worldRun S (strA S A i) ∅ >>= strIdealK S A.honest := by
  unfold stringGame hideIdealC
  change worldRun S (strA S A i) ∅ >>= _ = _
  refine bind_congr fun z => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change (if true = true then _ else _) = _
    rw [ite_eq_left rfl]
    rfl
  | inr f =>
    change (if false = true then _ else _) = _
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-! ## The game after the fifth hop -/

/-- A choice of the input at which the answer is written: from the data of the fourth hop,
where its second stage stopped, and the honest random string. -/
abbrev RhoPick : Type :=
  StrData S → LogStop S → B32 → Option (S.roSpec + cerSpec S).Domain

/-- What the hop asks of the choice: the input holds the honest random string, and it is not
the commitment input of a random string of the honest party. -/
def PickOK (h : Party) (pick : RhoPick S) : Prop :=
  ∀ d z r X, pick d z r = some X →
    holdsString S h X = some r ∧ ∀ ctx r', X ≠ commitRInput S h ctx r'

/-- The third stage of the fourth hop, with the answer at the chosen input drawn and written
first. -/
def rhoE (h : Party) (pick : RhoPick S) (d : StrData S) :
    Option (LogStop S) → B32 → WCache S → ProbComp (LogRes S)
  | some z, r, T =>
    match pick d z r with
    | some X =>
      ($ᵗ (S.roSpec + cerSpec S).Range X : ProbComp _) >>= fun y =>
        strE S h (Sum.inl d) (some z) r (T.cacheQuery X y)
    | none => strE S h (Sum.inl d) (some z) r T
  | none, r, T => strE S h (Sum.inl d) none r T

/-- What follows the first stage in the game after the fifth hop. -/
def rhoK (h : Party) (pick : RhoPick S) (x : StrSt S × WCache S) : ProbComp (LogRes S) :=
  match x.1 with
  | .inl d =>
    ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
      worldRun S (strD S h (Sum.inl d) c0) x.2 >>= fun w =>
        ($ᵗ B32 : ProbComp B32) >>= fun r =>
          rhoE S h pick d w.1 r (w.2.cacheQuery (commitRInput S h d.ctx r) c0)
  | .inr f => strElse S (Sum.inr f) x.2

/-- **The game after the fifth hop**, for a choice of the input: when the honest random string
of the guessed ceremony is drawn, at the round 2 query, a uniform answer is written into the
table at the chosen input. -/
def rhoGame (pick : RhoPick S) (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  worldRun S (strA S A i) ∅ >>= rhoK S A.honest pick

/-! ## Where the chosen input has no answer, the two games agree -/

/-- An input that holds the drawn string has an answer in the table. -/
def StrBad (h : Party) (T : WCache S) (r : B32) : Prop :=
  ∃ t, (∅ : WCache S) t = none ∧ (T t).isSome ∧ holdsString S h t = some r

/-- **Where no input that holds the string has an answer, writing the answer early changes
nothing**, for every event of what the game returns. -/
theorem rhoE_eq (h : Party) (pick : RhoPick S) (hpick : PickOK S h pick) (d : StrData S)
    (w : Option (LogStop S)) (r c0 : B32) (T0 : WCache S) (hbad : ¬ StrBad S h T0 r)
    (P : LogRes S → Prop) :
    prEvent ((fun a => P a) <$>
        strE S h (Sum.inl d) w r (T0.cacheQuery (commitRInput S h d.ctx r) c0)) =
      prEvent ((fun a => P a) <$>
        rhoE S h pick d w r (T0.cacheQuery (commitRInput S h d.ctx r) c0)) := by
  cases w with
  | none => rfl
  | some z =>
    simp only [rhoE]
    rcases hp : pick d z r with _ | X
    · rfl
    · obtain ⟨hX1, hX2⟩ := hpick d z r X hp
      have hXW : ∀ ctx rho p, X ≠ commitTPieceInput S h ctx rho p := by
        intro ctx rho p e
        rw [e] at hX1
        cases hX1
      have hT0 : T0 X = none := by
        rcases hx : T0 X with _ | u
        · rfl
        · exact absurd ⟨X, rfl, by rw [hx]; rfl, hX1⟩ hbad
      have hc : (T0.cacheQuery (commitRInput S h d.ctx r) c0) X = none :=
        (QueryCache.cacheQuery_of_ne _ _ (hX2 d.ctx r)).trans hT0
      have key := eager_then_pieceK S h X hXW
        (runOn (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
          (z.1, mapLog S d.n (setString S r) z.2) >>= atRound3 S h d.lpk d.lsk d.n)
        (T0.cacheQuery (commitRInput S h d.ctx r) c0) hc (fun a => pure (P a))
      simp only [strE, map_eq_bind_pure_comp, bind_assoc, Function.comp_def] at key ⊢
      exact key.symm

/-! ## The chance that an input holding the string has an answer -/

/-- The first two stages of the fourth hop, then the draw of the string: whether an input that
holds it has an answer. -/
def strBadGame (A : Adversary S) (i : ℕ) : ProbComp Prop :=
  worldRun S (strA S A i) ∅ >>= fun z =>
    ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
      worldRun S (strD S A.honest z.1 c0) z.2 >>= fun w =>
        ($ᵗ B32 : ProbComp B32) >>= fun r => pure (StrBad S A.honest w.2 r)

/-- **The honest random string is in no answered input when it is drawn**, in the game after
the fourth hop: at most `(qH + 16 * nC) / 2^256`. -/
theorem strBadGame_bound (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) :
    prEvent (strBadGame S A i) ≤
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have key : prEvent (worldRun S (strA S A i >>= strT S A.honest ($ᵗ B32 : ProbComp B32)
        (fun s w => (s, w))) ∅ >>= fun z =>
      (fun x => ∃ t, (∅ : WCache S) t = none ∧ (z.2 t).isSome ∧
        holdsString S A.honest t = some x) <$> ($ᵗ B32 : ProbComp B32)) ≤
      ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
    honest_string_fresh S A.honest _
      (strA_budget S A hA i ($ᵗ B32 : ProbComp B32) (fun s w => (s, w))) ∅
  have e : worldRun S (strA S A i >>= strT S A.honest ($ᵗ B32 : ProbComp B32)
        (fun s w => (s, w))) ∅ =
      worldRun S (strA S A i) ∅ >>= fun z =>
        ($ᵗ B32 : ProbComp B32) >>= fun c0 =>
          (fun w : Option (LogStop S) × WCache S => ((z.1, w.1), w.2)) <$>
            worldRun S (strD S A.honest z.1 c0) z.2 := by
    rw [worldRun_bind]
    refine bind_congr fun z => ?_
    unfold strT
    rw [worldRun_bind, worldRun_liftM, bind_map_left]
    refine bind_congr fun c0 => ?_
    exact worldRun_map S _ _ _
  rw [e] at key
  unfold strBadGame StrBad
  simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind] at key ⊢
  exact key

/-! ## The hop -/

/-- **The game after the fourth hop is at most the game after the fifth, up to the event that
an input holding the string has an answer.** -/
theorem string_le_rho (pick : RhoPick S) (A : Adversary S) (hpick : PickOK S A.honest pick)
    (i : ℕ) (P : LogRes S → Prop) :
    Pr{let a ← stringGame S A i}[P a] ≤
      Pr{let a ← rhoGame S pick A i}[P a] + prEvent (strBadGame S A i) := by
  rw [stringGame_eq]
  unfold rhoGame strBadGame
  change prEvent ((fun a => P a) <$> (worldRun S (strA S A i) ∅ >>= _)) ≤
    prEvent ((fun a => P a) <$> (worldRun S (strA S A i) ∅ >>= _)) + _
  rw [map_bind, map_bind]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun z _ => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inr f => exact le_add_right le_rfl
  | inl d =>
    simp only [strIdealK, rhoK, map_bind]
    refine prEvent_bind_le_add_of_support _ _ _ _ fun c0 _ => ?_
    refine prEvent_bind_le_add_of_support _ _ _ _ fun w _ => ?_
    refine prEvent_bind_le_add_of_support _ _ _ _ fun r _ => ?_
    by_cases hbad : StrBad S A.honest w.2 r
    · have h1 : prEvent (pure (StrBad S A.honest w.2 r) : ProbComp Prop) = 1 := by
        have := prEvent_eq_one_of_forall_mem_support (pure () : ProbComp Unit)
          (fun _ => StrBad S A.honest w.2 r) (fun _ _ => hbad)
        rwa [map_pure] at this
      rw [h1]
      exact (prEvent_le_one _).trans le_add_self
    · rw [rhoE_eq S A.honest pick hpick d w.1 r c0 w.2 hbad P]
      exact le_add_right le_rfl

/-- **The fifth hop.** For every adversary within its budgets, every choice of the input that
holds the honest random string, every number `i` and every event `P` of what the game returns:
the probability of `P` in the game after the fourth hop is at most its probability in the game
in which the answer at the chosen input is drawn and written at the round 2 query, plus
`(qH + 16 * nC) / 2^256`. -/
theorem rho_hop (pick : RhoPick S) (A : Adversary S) (hpick : PickOK S A.honest pick)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let a ← stringGame S A i}[P a] ≤
      Pr{let a ← rhoGame S pick A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  (string_le_rho S pick A hpick i P).trans (add_le_add le_rfl (strBadGame_bound S A hA i))

/-! ## The choice of the reduction -/

/-- The entries of the list under the label `COMMIT-R`, in the form the extraction reads:
context, party, string, answer. -/
def logROf (l : HLog S) : List (B64 × Party × B32 × B32) :=
  l.filterMap fun e =>
    match e with
    | ⟨.commitR ctx i r, u⟩ => some (ctx, i, r, u)
    | _ => none

/-- The commitments given in the round 2 query at which a run stopped, when it stopped at a
round 2 query of the ceremony `n` with round 1 sent there. -/
def round2View (n : ℕ) (z : LogStop S) : Option (Party → B32) :=
  match z.1, z.2.hon.cer n with
  | Sum.inr ⟨Sum.inr (Sum.inl (CerQuery.round2 m c')), _⟩, .sent1 .. =>
    if m = n then some c' else none
  | _, _ => none

/-- **The choice of the reduction**: the input of the matrix seed formed by the honest random
string and the two strings read from the list at the two commitments of the round 2 query;
nothing when the run did not stop at such a query or a string is not found. -/
def rhoPick (h : Party) : RhoPick S := fun d z r =>
  match round2View S d.n z with
  | some c' =>
    match extractR (logROf S z.2.log) d.ctx (h + 1) (c' (h + 1)),
        extractR (logROf S z.2.log) d.ctx (h + 2) (c' (h + 2)) with
    | some r1, some r2 =>
      some (Sum.inr (.rho d.ctx fun j => if j = h then r else if j = h + 1 then r1 else r2))
    | _, _ => none
  | none => none

/-- The choice of the reduction holds the honest random string and is no commitment input. -/
theorem rhoPick_ok (h : Party) : PickOK S h (rhoPick S h) := by
  intro d z r X hX
  unfold rhoPick at hX
  split at hX
  · split at hX
    · cases hX
      refine ⟨?_, fun ctx r' e => ?_⟩
      · simp [holdsString]
      · cases e
    · cases hX
  · cases hX

/-- **The game after the fifth hop** (the game `G^5_i` of the plan), with the choice of the
reduction. -/
def rhoGameR (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  rhoGame S (rhoPick S A.honest) A i

/-- **The five hops together.** For every adversary within its budgets, under the law of the
seed of a piece, every number `i` and every event `P` of what the game returns:
`Pr[P in the game with the list] ≤ Pr[P in G^5_i] + 3 * (Q / 2^256) + Q * partialKeyGuess S`,
with `Q = qH + 16 * nC`. -/
theorem logGame_le_rhoGame (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] ≤
      Pr{let a ← rhoGameR S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  (logGame_le_stringGame S hlaw A hA i P).trans
    (add_le_add (add_le_add (add_le_add
      (rho_hop S (rhoPick S A.honest) A (rhoPick_ok S A.honest) hA i P) le_rfl) le_rfl) le_rfl)

/-- **The game after the five hops, with the number drawn first.** -/
def rhoGuess (A : Adversary S) (nC : ℕ) : ProbComp Prop :=
  (liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1))) >>= fun i =>
    (fun a => resWin S a ∧ resIdx S a = i.val) <$> rhoGameR S A i.val

/-- **The chain of the guess and the five hops.** For every adversary within its budgets,
under the law of the seed of a piece: the real advantage is at most `nC` times the probability
of a win in the game after the five hops with the number drawn first, plus the loss of the
ceremony. -/
theorem realAdvantage_le_rhoGuess (hlaw : SeedPieceLaw S) (A : Adversary S)
    {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤ (nC : ℝ≥0∞) * prEvent (rhoGuess S A nC) + ceremonyLoss S qH nC := by
  have hstep : prEvent (guessGame S A nC) ≤
      prEvent (rhoGuess S A nC) +
        (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
            (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
              ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹))) := by
    unfold guessGame rhoGuess
    refine prEvent_bind_le_add_const _ _ _ _ fun i => ?_
    have key := logGame_le_rhoGame S hlaw A hA i.val
      (fun a => resWin S a ∧ resIdx S a = i.val)
    rw [add_assoc, add_assoc, add_assoc] at key
    exact key
  refine (realAdvantage_le_guess S A hA).trans ?_
  rw [ceremonyLoss_eq_sum]
  have hmul := mul_le_mul' (le_refl (nC : ℝ≥0∞)) hstep
  revert hmul
  generalize prEvent (guessGame S A nC) = x
  generalize prEvent (rhoGuess S A nC) = y
  generalize ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) = Q
  generalize (2 ^ 256 : ℝ≥0∞)⁻¹ = δ
  generalize partialKeyGuess S = g
  generalize (nC : ℝ≥0∞) = n
  intro hmul
  calc n * x + Q * (Q * δ) + n * (4 * (Q * δ))
      ≤ n * (y + (Q * δ + (Q * δ + (Q * g + Q * δ)))) + Q * (Q * δ) + n * (4 * (Q * δ)) :=
        add_le_add (add_le_add hmul le_rfl) le_rfl
    _ ≤ n * y + (Q * (Q * δ) + n * (4 * (Q * δ)) + n * (2 * (Q * δ)) + n * (n * δ) +
          n * (Q * δ) + n * (Q * g)) := by
        have e : n * y + (Q * (Q * δ) + n * (4 * (Q * δ)) + n * (2 * (Q * δ)) + n * (n * δ) +
            n * (Q * δ) + n * (Q * g)) =
            n * (y + (Q * δ + (Q * δ + (Q * g + Q * δ)))) + Q * (Q * δ) + n * (4 * (Q * δ)) +
              n * (n * δ) := by
          ring
        rw [e]
        exact le_add_right le_rfl

end Group101Proof
