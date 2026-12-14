import Group101Proof.Proof.Collision
import Group101Proof.Proof.FreshPoint
import Group101Proof.Statement.Target

/-!
# The general bounds at the hash of the ceremony

The lemmas of this folder are stated for any oracle. Here they are stated for the oracles of the
real world of the statement (`World S`: private coins, the hash functions of the scheme, and the
hash `H` of the ceremony), with only the queries to `H` counted and with `1 / 2^256` as the
chance of a given 32-byte answer:

* `commitment_collision_bound`: two different inputs of `H` under the labels `COMMIT-R` and
  `COMMIT-T` get the same answer with probability at most `Q * (Q / 2^256)` (hop G1);
* `commitment_binding`: an opening of a commitment that was not queried before the commitment
  was handed over passes the check with probability at most `(q + 1) / 2^256` (hop G2);
* `rho_input_fresh`: the input of the matrix seed, which holds the honest party's 32 uniform
  bytes, has no answer when those bytes are drawn, up to `q / 2^256` (hops G3 and G5);
* `partial_key_input_fresh`: the input of the commitment to the honest partial public key has no
  answer when the honest piece is drawn, up to `q * partialKeyGuess` (hop G7).

The programs here are any programs over `World S`. This file does not prove that the real game
with its adversary is such a program with at most `qH + 16 * nC` queries to `H`
(`Proof/Plan.md`, R1); `Proof/Budget.lean` does (`realGame_hash_budget`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- A string of 32 bytes has `2^256` values. -/
theorem card_B32 : Fintype.card B32 = 2 ^ 256 := by
  change Fintype.card (Vector UInt8 32) = 2 ^ 256
  rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, ← pow_mul]

/-- The same count, as an extended non-negative real. -/
theorem card_B32_cast : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_B32, Nat.cast_pow, Nat.cast_ofNat]

/-- The queries that are counted: those to the hash `H` of the ceremony. The queries to the hash
functions of the scheme are not counted. -/
def cerCounted : (S.roSpec + cerSpec S).Domain → Bool
  | .inl _ => false
  | .inr _ => true

/-- The commitment that an answer of `H` is: the 32-byte answer under the label `COMMIT-R` or
`COMMIT-T`. The answers under the other labels and those of the scheme's hash functions are no
commitments. -/
def commitValue : (t : (S.roSpec + cerSpec S).Domain) → (S.roSpec + cerSpec S).Range t → Option B32
  | .inr (.commitR ..), u => some u
  | .inr (.commitT ..), u => some u
  | _, _ => none

/-- An answer that is not an answer of `H` is no commitment. -/
theorem commitValue_of_not_counted (t : (S.roSpec + cerSpec S).Domain)
    (ht : cerCounted S t = false) (u : (S.roSpec + cerSpec S).Range t) :
    commitValue S t u = none := by
  rcases t with t | t
  · rfl
  · cases ht

/-- A uniform answer is a given commitment with probability at most `1 / 2^256`. -/
theorem prEvent_commitValue_le (t : (S.roSpec + cerSpec S).Domain) (v : B32) :
    Pr{let u ← ($ᵗ (S.roSpec + cerSpec S).Range t :
      ProbComp ((S.roSpec + cerSpec S).Range t))}[commitValue S t u = some v] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hsingle : Pr{let u ← ($ᵗ B32 : ProbComp B32)}[some u = some v] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    refine le_trans (prEvent_mono_of_support _ _ _ fun u _ hu => Option.some.inj hu)
      (le_of_eq ?_)
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_B32_cast]
  rcases t with t | t
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by cases hu)
      zero_le
  · cases t with
    | commitR ctx i r => exact hsingle
    | commitT ctx i t => exact hsingle
    | _ =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by cases hu)
        zero_le

/-- **No two commitments of the ceremony collide.** A program over the oracles of the real world
that makes at most `Q` queries to `H` is run with every hash a lazily sampled random oracle from
the empty table. The probability that two different inputs under the labels `COMMIT-R` and
`COMMIT-T` end with the same answer is at most `Q * (Q / 2^256)`. -/
theorem commitment_collision_bound {α : Type} (oa : OracleComp (World S) α) {Q : ℕ}
    (h : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) Q) :
    Pr{let z ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
        (S.roSpec + cerSpec S).randomOracle) oa).run ∅}[
      HasValueCollision (commitValue S) z.2] ≤ (Q : ℝ≥0∞) * ((Q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) :=
  collision_bound (cerCounted S) (commitValue S) _ (prEvent_commitValue_le S)
    (commitValue_of_not_counted S) oa h

/-- **A commitment of the ceremony binds, with extraction.** A first stage hands over a 32-byte
commitment `c`. A second stage, which makes at most `q` queries to `H`, gives an opening: an
input of an oracle of the real world. The check queries the oracle there. The probability that
the opening had no answer in the table when the commitment was handed over and that its answer is
the commitment `c` (under the label `COMMIT-R` or `COMMIT-T`) is at most `(q + 1) / 2^256`. -/
theorem commitment_binding {σ : Type} (A₁ : OracleComp (World S) (B32 × σ))
    (A₂ : B32 × σ → OracleComp (World S) (S.roSpec + cerSpec S).Domain) (q : ℕ)
    (hq : ∀ x, IsQueryBoundP (A₂ x)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z₁ ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
          (S.roSpec + cerSpec S).randomOracle) A₁).run c₀
       let z₂ ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
          (S.roSpec + cerSpec S).randomOracle) (A₂ z₁.1 >>= openCheck)).run z₁.2}[
      z₁.2 z₂.1.1 = none ∧ commitValue S z₂.1.1 z₂.1.2 = some z₁.1.1] ≤
      ((q + 1 : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  binding_extraction (cerCounted S) (fun c t u => commitValue S t u = some c) _
    (fun c t => prEvent_commitValue_le S t c)
    (fun c t ht u hu => by rw [commitValue_of_not_counted S t ht u] at hu; cases hu)
    A₁ A₂ q hq c₀

/-- The input of the matrix seed: the context and the three random strings, with the honest
party's string in its place. -/
def rhoInput (h : Party) (s : B64 × (Party → B32)) (x : B32) : (S.roSpec + cerSpec S).Domain :=
  .inr (.rho s.1 (Function.update s.2 h x))

/-- The input of the matrix seed determines the honest party's string. -/
theorem rhoInput_injective (h : Party) (s : B64 × (Party → B32)) :
    Function.Injective (rhoInput S h s) := by
  intro x y hxy
  have h1 : HashQuery.rho (S := S) s.1 (Function.update s.2 h x) =
      HashQuery.rho s.1 (Function.update s.2 h y) := Sum.inr.inj hxy
  have h2 : Function.update s.2 h x = Function.update s.2 h y := by
    injection h1
  have h3 := congrFun h2 h
  simpa using h3

/-- **The input of the matrix seed has no answer when the honest string is drawn.** A first
stage that makes at most `q` queries to `H` fixes a context and the two other random strings.
Then the honest party's 32 bytes are drawn uniformly. The probability that the input of the
matrix seed built from them has an answer the first stage caused is at most `q / 2^256`. -/
theorem rho_input_fresh (h : Party) (A : OracleComp (World S) (B64 × (Party → B32))) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let a ← hiddenDraw (X := B32) A c₀}[
      c₀ (rhoInput S h a.1.1 a.2) = none ∧ (a.1.2 (rhoInput S h a.1.1 a.2)).isSome] ≤
      (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have key := hidden_input_fresh (X := B32) (cerCounted S) (rhoInput S h)
    (rhoInput_injective S h) (fun _ _ => rfl) A hq c₀
  rw [card_B32_cast] at key
  exact key

/-- **The matrix seed is a fresh uniform answer.** A first stage that makes at most `q` queries
to `H` from the empty table fixes a context and the two other random strings; then the honest
party's 32 bytes are drawn uniformly. Whether the matrix seed is the oracle's answer at the input
built from them, or a uniform 32-byte value drawn apart from the oracle and written into the
table there, changes the probability that any second stage ends with `true` by at most
`q / 2^256`, in both directions. -/
theorem rho_answer_uniform (h : Party) (A : OracleComp (World S) (B64 × (Party → B32))) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (D : (s : B64 × (Party → B32)) → (x : B32) → (S.roSpec + cerSpec S).Range (rhoInput S h s x) →
      OracleComp (World S) Bool) :
    Pr{let w ← hiddenDraw (X := B32) A ∅ >>= answerReal (rhoInput S h) D}[w.1 = true] ≤
        Pr{let w ← hiddenDraw (X := B32) A ∅ >>= answerIdeal (rhoInput S h) D}[w.1 = true] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ∧
      Pr{let w ← hiddenDraw (X := B32) A ∅ >>= answerIdeal (rhoInput S h) D}[w.1 = true] ≤
        Pr{let w ← hiddenDraw (X := B32) A ∅ >>= answerReal (rhoInput S h) D}[w.1 = true] +
          (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have key := fresh_answer_uniform (X := B32) (cerCounted S) (rhoInput S h)
    (rhoInput_injective S h) (fun _ _ => rfl) D A hq
  rw [card_B32_cast] at key
  exact key

/-- The input of the commitment to the honest partial public key. -/
def commitTInput (h : Party) (s : B64 × B32) (t : S.Rk) : (S.roSpec + cerSpec S).Domain :=
  .inr (.commitT s.1 h t)

/-- The input of the commitment determines the partial public key. -/
theorem commitTInput_injective (h : Party) (s : B64 × B32) :
    Function.Injective (commitTInput S h s) := by
  intro x y hxy
  have h1 : HashQuery.commitT (S := S) s.1 h x = HashQuery.commitT s.1 h y := Sum.inr.inj hxy
  injection h1

/-- **The honest partial public key is not queried before it exists.** A first stage that makes
at most `q` queries to `H` fixes a context and a matrix seed. Then a piece is drawn as the dealer
draws it and its partial public key is formed. The probability that the input of the commitment
to that partial public key has an answer the first stage caused is at most
`q * partialKeyGuess S`. -/
theorem partial_key_input_fresh (h : Party) (A : OracleComp (World S) (B64 × B32)) {q : ℕ}
    (hq : IsQueryBoundP A (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) q)
    (c₀ : (S.roSpec + cerSpec S).QueryCache) :
    Pr{let z ← (simulateQ (unifFwdImpl (S.roSpec + cerSpec S) +
          (S.roSpec + cerSpec S).randomOracle) A).run c₀
       let t ← S.partialKey z.1.2 <$> S.dealerPiece}[
      c₀ (commitTInput S h z.1 t) = none ∧ (z.2 (commitTInput S h z.1 t)).isSome] ≤
      (q : ℝ≥0∞) * partialKeyGuess S :=
  hidden_input_fresh_of_unpredictable (cerCounted S) (commitTInput S h)
    (commitTInput_injective S h) (fun _ _ => rfl)
    (fun s => S.partialKey s.2 <$> S.dealerPiece) (partialKeyGuess S)
    (fun s x => le_iSup₂ (f := fun (rho : B32) (t : S.Rk) =>
      Pr{let x ← S.partialKey rho <$> S.dealerPiece}[x = t]) s.2 x) A hq c₀

end Group101Proof
