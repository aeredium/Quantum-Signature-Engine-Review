import Group101Proof.Proof.LogFrame
import Group101Proof.Proof.Guess

/-!
# The guess, for the game with the list

`Proof/Plan.md`, section 8.3, goal 2, and section 9. A forgery names a ceremony that passed
round 5, and that ceremony was opened by a start query whose number is below `nC`
(`logGame_win_index`). So `guess_bound` applies to the game with the list: the probability of
a forgery with neither bad event is at most `nC` times the probability of the same in the game
in which a number `i` below `nC` is drawn first and the forgery must name the ceremony opened
by the start query of number `i` (`guessGame`).

`realAdvantage_le_guess` is the real advantage bounded by `nC` times the probability of a win
in that game, plus the bounds of the two bad events of the real game. The hops for the guessed
ceremony start from `guessGame`.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **A win in the game with the list**: a forgery, no two commitments that collide, and no
opening asked after its commitment. -/
def logWin (z : (Bool × ℕ × LogState S) × WCache S) : Prop :=
  z.1.1 = true ∧ ¬ LogCollision S z.1.2.2.log ∧ ¬ LogOpened S z.1.2.2.vals z.1.2.2.log

/-- The number of the start query that opened the ceremony the adversary named; 0 when the
ceremony was never opened. -/
def logIdx (z : (Bool × ℕ × LogState S) × WCache S) : ℕ :=
  (z.1.2.2.sr.idx z.1.2.1).getD 0

/-- A forgery names a ceremony that the honest party finished. -/
theorem isForgery_live (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx) (sig : S.Sig)
    {b : Bool} (hb : b ∈ support (isForgery S st n msg ctx sig)) (htrue : b = true) :
    cerLive S (st.cer n) = true := by
  unfold isForgery at hb
  split at hb
  · rename_i cctx key hst
    rw [hst]
    rfl
  · rw [support_pure, Set.mem_singleton_iff] at hb
    rw [hb] at htrue
    cases htrue

/-- **A forgery names a start query below `nC`.** In every run of the game with the list that
ends with a forgery, the ceremony the adversary named was opened by a start query whose number
is below `nC`, for an adversary within its budgets. -/
theorem logGame_win_index (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    ∀ z ∈ support (worldRun S (logGame S A) ∅), z.1.1 = true → logIdx S z < nC := by
  intro z hz htrue
  rw [logGame_run] at hz
  obtain ⟨kz, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hw1 : w.1 ∈ support ((simulateQ (logW S A.honest)
      (isForgery S y.1.2.hon y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2)).run y.1.2.log) :=
    mem_support_of_mem_support_simulateQ_run _ _ y.2 hw
  have hw2 : w.1.1 ∈ support
      (isForgery S y.1.2.hon y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2) :=
    mem_support_of_mem_support_simulateQ_run _ _ y.1.2.log hw1
  have hlive := isForgery_live S _ _ _ _ _ hw2 htrue
  obtain ⟨i, hi, hlt⟩ := log_run_start_index S A.honest kz.1.1.1 kz.1.1.2 (A.main kz.1.1.1)
    (hA kz.1.1.1).2.1 kz.1.2 kz.2 y hy y.1.1.1 hlive
  change (y.1.2.sr.idx y.1.1.1).getD 0 < nC
  rw [hi]
  exact hlt

/-- **The game of the guess** (the game `G^0` of the plan). A number below `nC` is drawn first;
then the game with the list is played; it is won when it ends with a forgery, with neither bad
event, and the ceremony the adversary named was opened by the start query of the drawn
number. -/
def guessGame (A : Adversary S) (nC : ℕ) : ProbComp Prop :=
  (liftM (unifSpec.query (nC - 1)) : ProbComp (Fin (nC - 1 + 1))) >>= fun i =>
    (fun z => logWin S z ∧ logIdx S z = i.val) <$> worldRun S (logGame S A) ∅

/-- **The guess, for the game with the list.** The probability of a win in the game with the
list is at most `nC` times the probability of a win in the game of the guess. -/
theorem logGame_le_guess (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO) :
    Pr{let z ← worldRun S (logGame S A) ∅}[logWin S z] ≤
      (nC : ℝ≥0∞) * prEvent (guessGame S A nC) :=
  guess_bound (worldRun S (logGame S A) ∅) (logWin S) (logIdx S) nC
    fun z hz hw => logGame_win_index S A hA z hz hw.1

/-- **The real advantage, up to the two bad events of the real game, by the game of the
guess.** For every adversary within its budgets:
`realAdvantage ≤ nC * Pr[guessGame is won] + Q * (Q / 2^256) + nC * (4 * (Q / 2^256))`, with
`Q = qH + 16 * nC`. -/
theorem realAdvantage_le_guess (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    realAdvantage S A ≤
      (nC : ℝ≥0∞) * prEvent (guessGame S A nC) +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) *
          (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        (nC : ℝ≥0∞) *
          (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) :=
  (realAdvantage_le_logGame S A hA).trans
    (add_le_add (add_le_add (logGame_le_guess S A hA) le_rfl) le_rfl)

end Group101Proof
