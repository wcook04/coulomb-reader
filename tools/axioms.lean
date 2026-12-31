
/-! Collects the axioms of every declaration of `CoulombFloer`. It fails if one of them uses an axiom other than the three of Lean's own library,
or `sorry`. The imports are written in front of this text by .github/workflows/lean.yml. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let usual := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut others : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `CoulombFloer do continue
    for (name, info) in data.constNames.zip data.constants do
      if info matches .thmInfo _ then theorems := theorems + 1 else others := others + 1
      for a in ← liftCoreM (collectAxioms name) do
        unless usual.contains a do bad := bad.push (name, a)
  if theorems == 0 then throwError "no theorem of CoulombFloer was found"
  unless bad.isEmpty do throwError m!"{bad.size} uses of other axioms: {bad.toList.take 20}"
  logInfo m!"{theorems} theorems and {others} other declarations use no axiom but propext, Classical.choice and Quot.sound"
