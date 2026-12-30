import AppliedTheorems

/-! Fails if any theorem of this project rests on more than Lean's three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`AppliedTheorems).isPrefixOf mod do continue
    for info in data.constants do
      if let .thmInfo _ := info then
        n := n + 1
        for a in ← liftCoreM (collectAxioms info.name) do
          unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
            throwError "{info.name} rests on {a}"
  if n < 200 then throwError "only {n} theorems found, the check itself is broken"
  logInfo m!"theorems checked: {n}"
