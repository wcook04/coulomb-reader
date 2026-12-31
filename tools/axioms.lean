/-! Collects the axioms that the declarations of `CoulombFloer` use. It fails if one of them uses an axiom other than the three of Lean's own library,
or `sorry`. The imports are written in front of this text by .github/workflows/lean.yml. -/

open Lean Elab Command

/-- Goes through everything that the constant `c` uses and has not been gone through before, and keeps the axioms. `Lean.collectAxioms` begins anew
for every declaration, and each of them uses a large part of Mathlib. -/
partial def visit (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (seen, found) => (seen.insert c, found)
  let inside (e : Expr) := e.getUsedConstants.forM (visit env)
  match env.checked.get.find? c with
  | some (.axiomInfo v) => modify fun (seen, found) => (seen, found.push c)
                           inside v.type
  | some (.defnInfo v) => inside v.type; inside v.value
  | some (.thmInfo v) => inside v.type; inside v.value
  | some (.opaqueInfo v) => inside v.type; inside v.value
  | some (.inductInfo v) => inside v.type; v.ctors.forM (visit env)
  | some (.ctorInfo v) => inside v.type
  | some (.recInfo v) => inside v.type
  | some (.quotInfo _) | none => return

run_cmd do
  let env ← getEnv
  let usual := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut others : Nat := 0
  let mut state : NameSet × Array Name := ({}, #[])
  let mut bad : Array (Name × Name) := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `CoulombFloer do continue
    for (name, info) in data.constNames.zip data.constants do
      if info matches .thmInfo _ then theorems := theorems + 1 else others := others + 1
      let before := state.2.size
      state := (visit env name).run state |>.2
      for a in state.2.extract before state.2.size do
        unless usual.contains a do bad := bad.push (name, a)
  if theorems == 0 then throwError "no theorem of CoulombFloer was found"
  unless bad.isEmpty do throwError m!"{bad.size} other axioms, each with the first declaration that uses it: {bad.toList.take 20}"
  logInfo m!"{theorems} theorems, with those that Lean generates, and {others} other declarations use no axiom but propext, Classical.choice and Quot.sound"
