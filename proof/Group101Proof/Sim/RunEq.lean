import Group101Proof.Sim.Simulator
import Group101Proof.Proof.CeremonyProven
import Group101Proof.Final.HonestHop

/-!
# The two ends of the game sequence as runs against one handler

`Sim/Plan.md`, section 5, games G1 and G10, and section 8, goal 2. The game sequence compares
handlers with values in `StateT σ ProbComp`. The ideal game of the statement runs the
adversary against the honest signer among the computations of the scheme, and those under
the lazily sampled oracle: two layers. The simulated game runs it against the simulator with
the record of sessions beside: two layers of state. Here each is written as the run of the
adversary against one handler with one state:

* `flattenImpl`, `flatten_run`: a handler with a state over a monad with a state is one
  handler with the pair of the states, and the runs agree;
* `idealRunImpl`, `idealRunImpl_run`: the honest signer with the lazily sampled table, as one
  handler with the signing state and the table;
* `idealAdvantage_eq_idealRun` (G1): the ideal advantage is the probability that `idealRun`
  gives `true`;
* `simRunImpl`, `simGame_eq_simRun` (G10), for every simulator, and
  `simGame_paperSim_eq_simRun` for the simulator of this folder: the simulated game is
  `simRun`.

No probability changes in this file: every statement is an equality of programs or of the
probabilities of one event.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- A result beside two states, with the two states as a pair. -/
def flatSt {α σ τ : Type} (z : (α × σ) × τ) : α × (σ × τ) := (z.1.1, (z.1.2, z.2))

section Flatten

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ τ : Type}

/-- **Two layers of state as one.** A handler with a state `σ` whose steps run with a state
`τ` is a handler with the state `σ × τ`. -/
def flattenImpl (impl : QueryImpl spec (StateT σ (StateT τ ProbComp))) :
    QueryImpl spec (StateT (σ × τ) ProbComp) :=
  ⟨fun t p => flatSt <$> ((impl t).run p.1).run p.2⟩

/-- **A run against the handler with two layers of state is the run against the handler with
the pair**, for every program and from every pair of states. By induction on the program. -/
theorem flatten_run (impl : QueryImpl spec (StateT σ (StateT τ ProbComp))) {α : Type}
    (oa : OracleComp spec α) (s : σ) (c : τ) :
    flatSt <$> ((simulateQ impl oa).run s).run c =
      (simulateQ (flattenImpl impl) oa).run (s, c) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, StateT.run_bind, map_bind]
    change _ = (flatSt <$> ((impl t).run s).run c) >>= _
    rw [bind_map_left]
    exact bind_congr fun w => ih w.1.1 w.1.2 w.2

end Flatten

variable (S : Scheme)

/-- **The honest signer and the lazily sampled oracle as one handler** (`Sim/Plan.md`, G1).
Its state is the state of the signing sessions and the table of the hash functions of the
scheme. A step is the step of the handler of the ideal game, run with the table. -/
def idealRunImpl (h : Party) (key : SigningKey S) :
    QueryImpl (IdealSpec S) (StateT (SignState S × S.roSpec.QueryCache) ProbComp) :=
  ⟨fun t p => flatSt <$> schemeRun S ((idealImpl S h key t).run p.1) p.2⟩

/-- **A run of the handler of the ideal game, with the table, is the run against the one
handler**, for every program, signing state and table. -/
theorem idealRunImpl_run (h : Party) (key : SigningKey S) {α : Type}
    (oa : OracleComp (IdealSpec S) α) (ss : SignState S) (c : S.roSpec.QueryCache) :
    flatSt <$> schemeRun S ((simulateQ (idealImpl S h key) oa).run ss) c =
      (simulateQ (idealRunImpl S h key) oa).run (ss, c) := by
  induction oa using OracleComp.inductionOn generalizing ss c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, schemeRun_bind, map_bind]
    change _ = (flatSt <$> schemeRun S ((idealImpl S h key t).run ss) c) >>= _
    rw [bind_map_left]
    exact bind_congr fun w => ih w.1.1 w.1.2 w.2

/-- **The ideal game as one run** (`Sim/Plan.md`, G1). The matrix seed is drawn; the first
stage of the adversary runs with the table; the piece is drawn; the second stage runs against
the one handler, from the first state of the signing sessions and the table the first stage
left; the verification runs with the table. -/
def idealRun (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← schemeRun S (A.choose rho) ∅
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (idealRunImpl S A.honest ⟨rho, S.trOf pk, pk, piece⟩)
    (A.main z.1.2 th pk)).run (SignState.init S, z.2)
  let v ← schemeRun S (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2) y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed))

/-- The ideal game, run with the table from the empty table, is `idealRun`. -/
theorem idealGame_run_eq (A : IdealAdversary S) :
    Prod.fst <$> schemeRun S (idealGame S A) ∅ = idealRun S A := by
  unfold idealGame idealKeyGen idealRun keySum
  simp only [bind_assoc, pure_bind]
  change Prod.fst <$> schemeRun S ((liftM ($ᵗ B32 : ProbComp B32) : SchemeComp S B32) >>= _) ∅
    = _
  rw [schemeRun_bind, schemeRun_liftM, bind_map_left, map_bind]
  refine bind_congr fun rho => ?_
  erw [schemeRun_bind]
  rw [map_bind]
  refine bind_congr fun z => ?_
  erw [schemeRun_bind]
  erw [schemeRun_liftM]
  rw [bind_map_left, map_bind]
  refine bind_congr fun piece => ?_
  erw [schemeRun_bind]
  rw [map_bind, ← idealRunImpl_run, bind_map_left]
  refine bind_congr fun y => ?_
  erw [schemeRun_bind]
  rw [map_bind]
  refine bind_congr fun v => ?_
  rfl

/-- **The ideal advantage is the probability of `true` in the one run** (`Sim/Plan.md`, G1). -/
theorem idealAdvantage_eq_idealRun (A : IdealAdversary S) :
    idealAdvantage S A = Pr{let b ← idealRun S A}[b = true] := by
  rw [idealAdvantage_eq_run, ← idealGame_run_eq, prEvent_map]

variable {S}

/-- **A simulator with the record of sessions as one handler** (`Sim/Plan.md`, G10). Its state
is the record and the state of the simulator. -/
def simRunImpl (sim : SignSimulator S) :
    QueryImpl (IdealSpec S) (StateT (SimTrack S × sim.St) ProbComp) :=
  flattenImpl sim.tracked

variable (S)

/-- **The simulated game as one run** (`Sim/Plan.md`, G10). The matrix seed is drawn; the
first stage of the adversary runs under the simulator's oracle; the piece is drawn and used
for the honest partial public key only; the simulator is set up; the second stage runs against
the one handler, from the empty record; the verification runs under the simulator's oracle;
the adversary wins only if the flag is down. -/
def simRun (sim : SignSimulator S) (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← chooseRun sim A rho
  let piece ← S.dealerPiece
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let u ← (sim.setup A.honest rho th pk).run z.2
  let y ← (simulateQ (simRunImpl sim) (A.main z.1.2 th pk)).run (⟨[], []⟩, u.2)
  let v ← (simulateQ sim.base (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !sim.failed v.2)

/-- **The simulated game of the statement is the one run**, for every simulator
(`Sim/Plan.md`, G10). -/
theorem simGame_eq_simRun (sim : SignSimulator S) (A : IdealAdversary S) :
    simGame S sim A = simRun S sim A := by
  rw [simGame_eq]
  unfold simRun simEnd simTail simRunImpl
  refine bind_congr fun rho => bind_congr fun z => bind_congr fun piece => ?_
  simp only [StateT.run_bind, bind_assoc, ← flatten_run, bind_map_left]
  rfl

/-- The simulated advantage is the probability of `true` in the one run. -/
theorem simAdvantage_eq_simRun (sim : SignSimulator S) (A : IdealAdversary S) :
    simAdvantage S sim A = Pr{let b ← simRun S sim A}[b = true] := by
  unfold simAdvantage
  rw [simGame_eq_simRun]

variable {S}

/-- **The simulated game for the simulator of this folder, as one run** (`Sim/Plan.md`, G10).
The first stage and the verification run on `simBase`, the setup writes what the simulator is
told into its state, and the second stage runs against the one handler `simRunImpl`. -/
theorem simGame_paperSim_eq_simRun (H : HashShape S) (F : RejShape S) (coin : ProbComp Bool)
    (A : IdealAdversary S) :
    simGame S (paperSim H F coin) A = (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
      let piece ← S.dealerPiece
      let th := S.partialKey rho piece
      let pk := S.publicKey rho (keySum A z.1.1 th)
      let y ← (simulateQ (simRunImpl (paperSim H F coin)) (A.main z.1.2 th pk)).run
        (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ })
      let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
      pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !v.2.failed)) := by
  rw [simGame_eq_simRun]
  unfold simRun chooseRun
  rw [paperSim_base]
  refine bind_congr fun rho => bind_congr fun z => bind_congr fun piece => ?_
  change (pure ((), { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
    S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
    S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }) :
      ProbComp (Unit × SimState H)) >>= _ = _
  erw [pure_bind]

end Group101Proof
