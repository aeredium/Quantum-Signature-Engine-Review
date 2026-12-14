import Group101Proof.Proof.IdealRaw

/-!
# One table for the two families of hashes, or two

`Proof/Plan.md`, section 10, step 3. In the last game the hash functions of the scheme and the
hash of the ceremony are answered from one lazily sampled table. In the ideal game the
oracle answers the hash functions of the scheme from its table, and the reduction answers the
hash of the ceremony from a table of its own (`lazyH`, `RedTable`). The two tables, joined by
the library's `QueryCache.addEquiv`, are the one table (`joinTab`):

* `worldSim_step_table`: one query to an oracle of the world, answered by the reduction and
  the oracle of the ideal game, is that query answered from the joined table.
* `inW_run_table`: so a program of the world, run by the reduction and then with the table of
  the scheme's hashes, is the program run with the joined table. The lists that `RedTable`
  keeps beside its table are not read here.
* `idealAdvantage_eq_run`: the ideal advantage is the probability of an event of one run
  with the table of the scheme's hashes, as the real advantage is of a run with the one
  table.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The run of a computation of the scheme with private coins and the lazily sampled table of
the hash functions of the scheme, from a table. It is what the runtime of the ideal game does
with a program. -/
def schemeRun {α : Type} (x : SchemeComp S α) (c : S.roSpec.QueryCache) :
    ProbComp (α × S.roSpec.QueryCache) :=
  (simulateQ (unifFwdImpl S.roSpec + S.roSpec.randomOracle) x).run c

/-- **The two tables as one**: the table of the hash functions of the scheme and the
reduction's table for the hash of the ceremony. -/
def joinTab (c₁ : S.roSpec.QueryCache) (T : RedTable S) : WCache S :=
  QueryCache.addEquiv S.roSpec (cerSpec S) (c₁, T.tab)

theorem joinTab_inl (c₁ : S.roSpec.QueryCache) (T : RedTable S) (t : S.ιRO) :
    joinTab S c₁ T (Sum.inl t) = c₁ t := rfl

theorem joinTab_inr (c₁ : S.roSpec.QueryCache) (T : RedTable S) (q : HashQuery S) :
    joinTab S c₁ T (Sum.inr q) = T.tab q := rfl

/-- A write of the reduction into its table is a write into the joined table. -/
theorem joinTab_write (c₁ : S.roSpec.QueryCache) (T : RedTable S) (q : HashQuery S)
    (u : (cerSpec S).Range q) :
    joinTab S c₁ (T.write S q u) = (joinTab S c₁ T).cacheQuery (Sum.inr q) u :=
  QueryCache.addEquiv_cacheQuery_inr c₁ T.tab q u

/-- An answer written into the table of the scheme's hashes is written into the joined
table. -/
theorem joinTab_cache (c₁ : S.roSpec.QueryCache) (T : RedTable S) (t : S.ιRO)
    (u : S.roSpec.Range t) :
    joinTab S (c₁.cacheQuery t u) T = (joinTab S c₁ T).cacheQuery (Sum.inl t) u :=
  QueryCache.addEquiv_cacheQuery_inl c₁ T.tab t u

/-- **One query to an oracle of the world, with two tables or with one.** The reduction
answers the query (sampling and the hash functions of the scheme passed on, the hash of the
ceremony from its own table), and what it passes on is answered with private coins and the
table of the scheme's hashes. With the two tables joined, this is the query answered with
private coins and the one table. -/
theorem worldSim_step_table (t : (World S).Domain) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) :
    (fun z : ((World S).Range t × RedTable S) × S.roSpec.QueryCache =>
        (z.1.1, joinTab S z.2 z.1.2)) <$>
        schemeRun S ((worldSim S (m := SchemeComp S) (fun _ y => y) t).run T) c₁ =
      ((unifFwdImpl (S.roSpec + cerSpec S) + (S.roSpec + cerSpec S).randomOracle) t).run
        (joinTab S c₁ T) := by
  rcases t with n0 | t | q
  · have e : (worldSim S (m := SchemeComp S) (fun _ y => y) (Sum.inl n0)).run T =
        (liftM ((unifSpec + S.roSpec).query (Sum.inl n0)) : SchemeComp S _) >>= fun u =>
          pure (u, T) := rfl
    have e1 : ((unifFwdImpl S.roSpec) n0).run c₁ =
        (liftM (unifSpec.query n0) : ProbComp _) >>= fun u => pure (u, c₁) := rfl
    have e2 : ((unifFwdImpl (S.roSpec + cerSpec S)) n0).run (joinTab S c₁ T) =
        (liftM (unifSpec.query n0) : ProbComp _) >>= fun u => pure (u, joinTab S c₁ T) := rfl
    unfold schemeRun
    rw [e, run_query_bind, QueryImpl.add_apply_inl, QueryImpl.add_apply_inl, e1, e2]
    simp only [bind_assoc, pure_bind, map_bind, simulateQ_pure]
    rfl
  · have e : (worldSim S (m := SchemeComp S) (fun _ y => y) (Sum.inr (Sum.inl t))).run T =
        (liftM ((unifSpec + S.roSpec).query (Sum.inr t)) : SchemeComp S _) >>= fun u =>
          pure (u, T) := rfl
    unfold schemeRun
    rw [e, run_query_bind, QueryImpl.add_apply_inr, QueryImpl.add_apply_inr,
      randomOracle.run_eq, randomOracle.run_eq, joinTab_inl]
    rcases hc : c₁ t with _ | u
    · simp only [bind_assoc, pure_bind, map_bind, simulateQ_pure]
      refine bind_congr fun u => ?_
      exact congrArg (fun c : WCache S => (pure (u, c) : ProbComp _)) (joinTab_cache S c₁ T t u)
    · simp only [pure_bind, simulateQ_pure]
      rfl
  · have e : (worldSim S (m := SchemeComp S) (fun _ y => y) (Sum.inr (Sum.inr q))).run T =
        lazyH S (m := SchemeComp S) (fun _ y => y) q T := rfl
    rw [e, QueryImpl.add_apply_inr, randomOracle.run_eq, joinTab_inr]
    unfold lazyH schemeRun
    rcases hT : T.tab q with _ | u
    · simp only []
      rw [run_bind_eq, roSim.run_liftM]
      simp only [map_bind, bind_map_left, simulateQ_pure]
      refine bind_congr fun u => ?_
      exact congrArg (fun c : WCache S => (pure (u, c) : ProbComp _)) (joinTab_write S c₁ T q u)
    · simp only [simulateQ_pure]
      rfl

/-- **A program of the world, run by the reduction and the oracle of the ideal game, is the
program run with the one table.** For every program `x` over the oracles of the world, every
table `T` of the reduction and every table `c₁` of the hash functions of the scheme: running
`x` as the reduction does, with what it passes on answered with private coins and `c₁`, and
joining the two tables at the end, is running `x` with private coins and the joined table. -/
theorem inW_run_table {α : Type} (x : OracleComp (World S) α) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) :
    (fun z : (α × RedTable S) × S.roSpec.QueryCache => (z.1.1, joinTab S z.2 z.1.2)) <$>
        schemeRun S ((inW S (m := SchemeComp S) (fun _ y => y) x).run T) c₁ =
      worldRun S x (joinTab S c₁ T) := by
  induction x using OracleComp.inductionOn generalizing T c₁ with
  | pure a => rfl
  | query_bind t k ih =>
    unfold inW worldRun
    rw [simulateQ_run_query_bind, run_query_bind, ← worldSim_step_table S t T c₁]
    unfold schemeRun
    rw [run_bind_eq, map_bind, bind_map_left]
    exact bind_congr fun y => ih y.1.1 y.1.2 y.2

/-- **The ideal advantage is the probability of an event of one run with a table**: the run
of the ideal game with private coins and the lazily sampled table of the hash functions of
the scheme, from the empty table. It is `realAdvantage_eq_run` for the ideal game. -/
theorem idealAdvantage_eq_run (B : IdealAdversary S) :
    idealAdvantage S B = Pr{let z ← schemeRun S (idealGame S B) ∅}[z.1 = true] := by
  have h1 : idealAdvantage S B =
      Pr{let b ← (simulateQ S.roSpec.romImpl (idealGame S B)).run' ∅}[b = true] := by
    unfold idealAdvantage
    rw [prEvent_eq_evalDist_singleton]
    rfl
  rw [h1]
  unfold schemeRun
  rw [StateT.run'_eq, Functor.map_map]

end Group101Proof
