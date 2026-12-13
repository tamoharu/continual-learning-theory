import ContinualLearning
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut declarations := 0
  let mut names := #[]
  for (name, info) in env.constants do
    -- Private and generated declarations need not begin with the namespace.
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    unless (`ContinualLearning).isPrefixOf origin do continue
    if info.isAxiom then throwError "Local axiom: {name}"
    names := names.push name
  for name in names.qsort Name.quickLt do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {name}"
    declarations := declarations + 1
    unless (env.find? name).any (·.isTheorem) && !name.isInternal &&
      (privateToUserName? name).isNone do continue
    logInfo m!"{name}: {axioms}"
    checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked {declarations} declarations ({checked} public theorems including generated equations)"
