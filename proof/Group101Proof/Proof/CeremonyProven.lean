import Group101Proof.Proof.CutStart

/-!
# The step of the ceremony

`Proof/Plan.md`, section 13. The five cuts are put together. The last game with the number
drawn first is key generation with the list followed by `g5Pre` (`rhoGameR_eq`). The ideal
game against the reduction without its meters, run with the table of the hash functions of
the scheme, is the draw of the matrix seed, the guess, key generation and `firstSide`
(`idealRun_eq`). With the guess first on both sides and the draw of the seed moved behind
key generation, the two key generations have the same image (`liftS_run_table`,
`worldRun_logW_fst`) and what follows is `cut1`.

* `rhoGuess_le_rawIdeal`: the last game is won with the guessed number no more often than
  the ideal game against the reduction without its meters.
* `ceremonyStep_proven`: the step of the ceremony, for the reduction `toIdeal` with the
  ceilings of the statement.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- A draw, run with the table of the scheme's hashes, is the draw. -/
theorem schemeRun_liftM {α : Type} (x : ProbComp α) (c : S.roSpec.QueryCache) :
    schemeRun S (liftM x : SchemeComp S α) c = (fun a => (a, c)) <$> x := by
  unfold schemeRun
  rw [roSim.run_liftM]

/-- A query for coins, run with the table of the scheme's hashes, is the query. -/
theorem schemeRun_query (n : ℕ) (c : S.roSpec.QueryCache) :
    schemeRun S (liftM (unifSpec.query n) : SchemeComp S _) c =
      (fun a => (a, c)) <$> (liftM (unifSpec.query n) : ProbComp _) :=
  schemeRun_liftM S (liftM (unifSpec.query n) : ProbComp _) c

/-- A value, run with the table of the scheme's hashes, is the value and the table. -/
theorem schemeRun_pure {α : Type} (a : α) (c : S.roSpec.QueryCache) :
    schemeRun S (pure a : SchemeComp S α) c = pure (a, c) := rfl

/-- The two empty tables, joined, are the empty table. -/
theorem joinTab_empty : joinTab S ∅ (RedTable.empty S) = ∅ := by
  unfold joinTab
  ext t u
  rcases t with t | q <;> rfl

/-- The ideal game against the reduction, from the seed, the guess and the key pair with the
table key generation left. -/
def idealFrom (A : Adversary S) (rho : B32) (i : ℕ)
    (kz : (S.PK × S.LSK) × S.roSpec.QueryCache) : ProbComp Prop :=
  firstSide S A.honest kz.1.1 kz.1.2 i rho (A.main kz.1.1)
    ⟨HonestState.init S, 0, none, .early⟩ (RedTable.empty S) kz.2

/-- **The ideal game against the reduction without its meters, run with the table of the
hash functions of the scheme**: the matrix seed, the guess, key generation, the first stage
and what the ideal game does after it. -/
theorem idealRun_eq (A : Adversary S) (nC : ℕ) :
    (fun z : Bool × S.roSpec.QueryCache => z.1 = true) <$>
        schemeRun S (idealGame S (rawIdeal S A nC)) ∅ =
      ($ᵗ B32 : ProbComp B32) >>= fun rho =>
        (liftM (unifSpec.query (nC - 1)) : ProbComp _) >>= fun i =>
          schemeRun S S.mldsa.keygen ∅ >>= fun kz => idealFrom S A rho i.val kz := by
  unfold idealGame idealKeyGen idealFrom
  simp only [bind_assoc, pure_bind]
  change (fun z : Bool × S.roSpec.QueryCache => z.1 = true) <$>
    schemeRun S ((liftM ($ᵗ B32 : ProbComp B32) : SchemeComp S B32) >>= fun rho =>
      chooseRaw S A nC rho >>= _) ∅ = _
  unfold chooseRaw
  simp only [schemeRun_bind, schemeRun_liftM, map_bind, bind_map_left]
  refine bind_congr fun rho => ?_
  erw [schemeRun_bind]
  erw [schemeRun_bind]
  erw [schemeRun_query]
  rw [bind_map_left, map_bind, bind_assoc]
  refine bind_congr fun i => ?_
  erw [schemeRun_bind]
  rw [bind_assoc]
  refine bind_congr (m := ProbComp) fun kz => ?_
  unfold firstSide
  erw [schemeRun_bind]
  rw [bind_assoc]
  refine bind_congr fun z => ?_
  erw [schemeRun_pure]
  erw [pure_bind]
  unfold idealTail
  erw [schemeRun_bind]
  erw [schemeRun_liftM]
  rw [bind_map_left, map_bind]
  refine bind_congr fun piece => ?_
  erw [schemeRun_bind]
  rw [map_bind]
  unfold mainRun
  rw [bind_map_left]
  obtain ⟨⟨⟨st, rs⟩, tbl⟩, c⟩ := z
  rcases st with out | ⟨t, k⟩ <;>
  · refine bind_congr fun y => ?_
    erw [schemeRun_bind]
    rw [map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun v => ?_
    rfl

/-- **The last game with a given number**: key generation with the list, and the last game
from the state before the guess. -/
theorem rhoGameR_eq (A : Adversary S) (i : ℕ) :
    (fun a : LogRes S => resWin S a ∧ resIdx S a = i) <$> rhoGameR S A i =
      worldRun S ((simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run []) ∅ >>= fun kz =>
        g5Pre S A.honest kz.1.1.1 kz.1.1.2 i (A.main kz.1.1.1) (LogState.init S kz.1.2)
          kz.2 := by
  unfold rhoGameR rhoGame strA g5Pre
  rw [worldRun_bind, bind_assoc, map_bind]
  refine bind_congr fun kz => ?_
  rw [map_bind]
  rfl

/-- **The last game is won with the guessed number no more often than the ideal game against
the reduction without its meters.** -/
theorem rhoGuess_le_rawIdeal (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    prEvent (rhoGuess S A nC) ≤ idealAdvantage S (rawIdeal S A nC) := by
  have _ := hA
  rw [idealAdvantage_eq_run]
  change _ ≤ prEvent ((fun z : Bool × S.roSpec.QueryCache => z.1 = true) <$>
    schemeRun S (idealGame S (rawIdeal S A nC)) ∅)
  rw [idealRun_eq]
  -- the guess first on both sides
  refine le_of_le_of_eq ?_ (prEvent_bind_bind_swap
    (liftM (unifSpec.query (nC - 1)) : ProbComp _) ($ᵗ B32 : ProbComp B32)
    (fun i rho => schemeRun S S.mldsa.keygen ∅ >>= fun kz => idealFrom S A rho i.val kz))
  unfold rhoGuess
  refine prEvent_bind_mono_of_support _ _ _ fun i _ => ?_
  rw [rhoGameR_eq]
  -- the seed is drawn behind key generation
  refine le_of_le_of_eq ?_ (prEvent_bind_bind_swap (schemeRun S S.mldsa.keygen ∅)
    ($ᵗ B32 : ProbComp B32) (fun kz rho => idealFrom S A rho i.val kz))
  refine prEvent_bind_le_of_proj _ _
    (fun kz : ((S.PK × S.LSK) × HLog S) × WCache S => (kz.1.1, kz.2))
    (fun kz : (S.PK × S.LSK) × S.roSpec.QueryCache =>
      (kz.1, joinTab S kz.2 (RedTable.empty S)))
    ((worldRun_logW_fst S A.honest (liftS S S.mldsa.keygen) [] ∅).trans
      ((congrArg (fun c => worldRun S (liftS S S.mldsa.keygen) c) (joinTab_empty S).symm).trans
        (liftS_run_table S S.mldsa.keygen (RedTable.empty S) ∅).symm))
    (fun kz => LogTab S A.honest kz.1.2 kz.2) (fun _ => True)
    (fun kz hkz => logW_run_logTab S A.honest _ [] ∅ (logTab_empty S A.honest) kz hkz)
    (fun _ _ => trivial) _ _ (fun a b ha _ hab => ?_)
  obtain ⟨⟨kp, l⟩, c⟩ := a
  obtain ⟨kp', c₁⟩ := b
  have hkp : kp = kp' := congrArg Prod.fst hab
  have hc : c = joinTab S c₁ (RedTable.empty S) := congrArg Prod.snd hab
  subst hkp
  exact cut1 S A.honest kp.1 kp.2 i.val (A.main kp.1) (LogState.init S l) c
    ⟨HonestState.init S, 0, none, .early⟩ (RedTable.empty S) c₁ (Prod.ext rfl hc)
    (recInv_init S l) (Nat.zero_le _) (fun _ _ => rfl) (redTabInv_empty S A.honest) ha

/-- **The step of the ceremony.** For the reduction `toIdeal` with the ceilings of the
statement's budget, and for every scheme, every bound on the hash queries of its algorithms
and every budget: under the law of the seed of a piece, the bounds on the hash queries and
the relation of the budgets, an adversary of the real game within its budgets is turned into
an adversary of the ideal game within its budgets, and the real advantage is at most `nC`
times the ideal one plus the loss of the ceremony. -/
theorem ceremonyStep_proven (R₀ : Reductions S) (c : HashCost) (qH nC qS qRO qROi : ℕ) :
    ceremonyStep S { R₀ with toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) }
      c qH nC qS qRO qROi :=
  ceremonyStep_of_rawIdeal S R₀ c qH nC qS qRO qROi fun A hA => rhoGuess_le_rawIdeal S A hA

end Group101Proof
