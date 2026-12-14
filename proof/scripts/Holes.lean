import Group101Proof
open Lean Elab Command

-- No hole and no new assumption anywhere in the proof.
-- This file asks Lean itself, and not the text of the sources: for every constant
-- declared in a module of the proof, it reads whether the constant is an axiom and
-- which axioms it rests on. A hole (`sorry`) shows here as the axiom `sorryAx`.
-- It is run by scripts/no-holes.sh and is no part of the proof.

/-- Every constant declared in a module of the proof. -/
def proofConsts (env : Environment) : Array ConstantInfo := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (`Group101Proof).isPrefixOf m then out := out.push ci
    | none => pure ()
  return out

run_cmd do
  let env ← getEnv
  let cs := proofConsts env
  let mut bad : Nat := 0
  let mut axs : NameSet := {}
  for ci in cs do
    if let .axiomInfo _ := ci then
      bad := bad + 1
      logInfo m!"PF-LEAN-HOLE axiom {ci.name}"
    for a in (← collectAxioms ci.name) do
      axs := axs.insert a
  for a in axs.toList do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
      bad := bad + 1
      logInfo m!"PF-LEAN-HOLE rests-on {a}"
  logInfo m!"PF-LEAN-HOLES constants={cs.size} axioms={axs.size} findings={bad}"
