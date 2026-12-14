import Group101Proof.Proof.GuessIndex

/-!
# The table for the second stage of the reduction

`Proof/Plan.md`, sections 10.4 (part a) and 11. The second stage of the reduction is a program
with the signing oracle of the ideal game, and the ideal game runs it under the handler
`(unifSpec + S.roSpec).passthrough + signImpl S h key` (`idealImpl`), with the state of the
signing oracle, before the table of the hash functions of the scheme is added.

* `idealImpl_lift`: a computation of the scheme, brought into the second stage, is passed on
  and leaves the signing state as it is. `idealImpl_sign`: a forwarded signing query is the
  signing oracle's answer.
* `inW_main_scheme`: a program of the world, run by the reduction in its second stage and then
  under the handler of the ideal game, is the program run by the reduction among the
  computations of the scheme, with the signing state beside it.
* `inW_main_run_table`: so, with the table of the scheme's hashes, it is the program run with
  the one joined table (`inW_run_table`), the signing state beside the table.
* `liftS_run_table`: a computation of the scheme run with its table is the computation run in
  the world with the joined table; this is what a forwarded signing query is compared by.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- The handler under which the ideal game runs the second stage of its adversary. -/
abbrev idealImpl (h : Party) (key : SigningKey S) :
    QueryImpl (IdealSpec S) (StateT (SignState S) (SchemeComp S)) :=
  (unifSpec + S.roSpec).passthrough + signImpl S h key

/-- **A computation of the scheme in the second stage is passed on**, and the signing state
stays. -/
theorem idealImpl_lift (h : Party) (key : SigningKey S) {α : Type} (y : SchemeComp S α)
    (ss : SignState S) :
    (simulateQ (idealImpl S h key) (liftM y : OracleComp (IdealSpec S) α)).run ss =
      y >>= fun a => pure (a, ss) := by
  unfold idealImpl
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget,
    simulateQ_id']
  rfl

/-- **A forwarded signing query is answered by the signing oracle of the ideal game.** -/
theorem idealImpl_sign (h : Party) (key : SigningKey S) (q : SignQuery S) (ss : SignState S) :
    (simulateQ (idealImpl S h key)
        (liftM ((IdealSpec S).query (Sum.inr q)) : OracleComp (IdealSpec S) _)).run ss =
      (signImpl S h key q).run ss := by
  unfold idealImpl
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_query_right]

/-- The run with the table of the scheme's hashes, for a program that ends by applying a
function. -/
theorem schemeRun_map {α β : Type} (g : α → β) (x : SchemeComp S α) (c : S.roSpec.QueryCache) :
    schemeRun S (g <$> x) c =
      (fun z : α × S.roSpec.QueryCache => (g z.1, z.2)) <$> schemeRun S x c := by
  unfold schemeRun
  rw [map_eq_bind_pure_comp, run_bind_eq, map_eq_bind_pure_comp]
  rfl

/-- The run with the table of the scheme's hashes, for two programs one after the other. -/
theorem schemeRun_bind {α β : Type} (x : SchemeComp S α) (f : α → SchemeComp S β)
    (c : S.roSpec.QueryCache) :
    schemeRun S (x >>= f) c = schemeRun S x c >>= fun z => schemeRun S (f z.1) z.2 :=
  run_bind_eq x f c

/-- One query to an oracle of the world, in the second stage. -/
theorem worldSim_main_scheme (h : Party) (key : SigningKey S) (t : (World S).Domain)
    (T : RedTable S) (ss : SignState S) :
    (simulateQ (idealImpl S h key)
        ((worldSim S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y) t).run T)).run ss =
      (fun p : (World S).Range t × RedTable S => (p, ss)) <$>
        (worldSim S (m := SchemeComp S) (fun _ y => y) t).run T := by
  have lifted : ∀ {β γ : Type} (y : SchemeComp S β) (g : β → γ),
      (simulateQ (idealImpl S h key)
          ((liftM y : OracleComp (IdealSpec S) β) >>= fun u => pure (g u))).run ss =
        (fun p : γ => (p, ss)) <$> (y >>= fun u => pure (g u)) := by
    intro β γ y g
    rw [simulateQ_bind, StateT.run_bind, idealImpl_lift, bind_assoc, map_bind]
    refine bind_congr fun u => ?_
    rw [pure_bind, map_pure]
    rfl
  rcases t with n0 | t | q
  · exact lifted _ _
  · exact lifted _ _
  · change (simulateQ (idealImpl S h key)
        (lazyH S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y) q T)).run ss =
      (fun p => (p, ss)) <$> lazyH S (m := SchemeComp S) (fun _ y => y) q T
    unfold lazyH
    rcases hT : T.tab q with _ | u
    · exact lifted _ _
    · simp only [simulateQ_pure, map_pure]
      rfl

/-- **A program of the world in the second stage, under the handler of the ideal game**, is
the program run by the reduction among the computations of the scheme; the signing state
stays beside it. -/
theorem inW_main_scheme (h : Party) (key : SigningKey S) {α : Type}
    (x : OracleComp (World S) α) (T : RedTable S) (ss : SignState S) :
    (simulateQ (idealImpl S h key)
        ((inW S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y) x).run T)).run ss =
      (fun p : α × RedTable S => (p, ss)) <$>
        (inW S (m := SchemeComp S) (fun _ y => y) x).run T := by
  induction x using OracleComp.inductionOn generalizing T ss with
  | pure a => rfl
  | query_bind t k ih =>
    unfold inW
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, simulateQ_bind, StateT.run_bind,
      worldSim_main_scheme, bind_map_left, map_bind]
    exact bind_congr fun p => ih p.1 p.2 ss

/-- **The table for the second stage.** For every program `x` over the oracles of the world,
every table `T` of the reduction, every state `ss` of the signing oracle and every table `c₁`
of the hash functions of the scheme: running `x` as the reduction does in its second stage,
under the handler of the ideal game and with what that passes on answered with private coins
and `c₁`, and joining the two tables at the end, is running `x` with private coins and the
joined table; the signing state is as it was. -/
theorem inW_main_run_table (h : Party) (key : SigningKey S) {α : Type}
    (x : OracleComp (World S) α) (T : RedTable S) (ss : SignState S)
    (c₁ : S.roSpec.QueryCache) :
    (fun z : ((α × RedTable S) × SignState S) × S.roSpec.QueryCache =>
        ((z.1.1.1, z.1.2), joinTab S z.2 z.1.1.2)) <$>
        schemeRun S ((simulateQ (idealImpl S h key)
          ((inW S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y) x).run T)).run ss) c₁ =
      (fun w : α × WCache S => ((w.1, ss), w.2)) <$> worldRun S x (joinTab S c₁ T) := by
  rw [inW_main_scheme, schemeRun_map, ← inW_run_table S x T c₁, Functor.map_map,
    Functor.map_map]

/-- A computation of the scheme, run in the world by the reduction among the computations of
the scheme, is the computation; the table stays. -/
theorem inW_liftS {α : Type} (y : SchemeComp S α) (T : RedTable S) :
    (inW S (m := SchemeComp S) (fun _ y => y) (liftS S y)).run T =
      y >>= fun a => pure (a, T) := by
  have e : liftS S y = liftComp y (World S) := rfl
  unfold inW
  rw [e, liftComp_def]
  have key := QueryImpl.simulateQ_simulateQ_eq_of_apply
    (so' := worldSim S (m := SchemeComp S) (fun _ y => y))
    (so := (⟨fun t => liftM ((unifSpec + S.roSpec).query t)⟩ :
      QueryImpl (unifSpec + S.roSpec) (OracleComp (World S))))
    (impl := (QueryImpl.id' (unifSpec + S.roSpec)).liftTarget
      (StateT (RedTable S) (SchemeComp S))) (fun t => by rcases t with n | t <;> rfl) y
  rw [key, simulateQ_liftTarget, simulateQ_id']
  rfl

/-- **A computation of the scheme, with its table or in the world with the joined table.** -/
theorem liftS_run_table {α : Type} (y : SchemeComp S α) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) :
    (fun z : α × S.roSpec.QueryCache => (z.1, joinTab S z.2 T)) <$> schemeRun S y c₁ =
      worldRun S (liftS S y) (joinTab S c₁ T) := by
  rw [← inW_run_table S (liftS S y) T c₁, inW_liftS, schemeRun_bind, map_bind]
  simp only [schemeRun, simulateQ_pure, map_eq_bind_pure_comp, Function.comp_def]
  rfl

end Group101Proof
