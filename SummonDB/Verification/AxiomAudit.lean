import Lean

namespace SummonDB.Verification
open Lean

-- Store the checked dependency closure in the importing module's .olean.
-- An environment without that module starts with an empty visited set.
private initialize audited : SimplePersistentEnvExtension NameSet NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ names => names
    addImportedFn := fun modules =>
      modules.foldl (fun names entries => entries.back?.getD names) {}
  }

def auditState (env : Environment) : CollectAxioms.State :=
  { visited := audited.getState env }

def checkAxioms (env : Environment) (state : CollectAxioms.State) (n : Name) :
    Except String CollectAxioms.State := do
  let checked := ((CollectAxioms.collect n).run env).run state |>.2
  for ax in checked.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throw s!"Unexpected axiom {ax} in {n}"
  return checked

/-- Publish only dependencies that passed the same audit as individual tests. -/
def auditDependencies (roots : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut checked := auditState env
  for n in roots do
    unless env.getModuleIdxFor? n |>.isSome do
      throwError "Expected an imported declaration at {n}"
    match checkAxioms env checked n with
    | .error msg => throwError msg
    | .ok next => checked := next
  modifyEnv fun env => audited.addEntry env checked.visited

end SummonDB.Verification
