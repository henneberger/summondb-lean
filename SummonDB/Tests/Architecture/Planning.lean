import SummonDB.Optimizer.Planning

-- A planner client can select a certified plan without loading a runtime.
run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    if (`SummonDB.Optimizer.Execution).isPrefixOf name then
      throwError "Planning transitively imports {name}"

example (o : SummonDB.Optimizer) (q : SummonDB.OptimizationRequest) :
    Option (SummonDB.OptimizationResult o q) := o.optimize q

open SummonDB in
#guard Id.run do
  let o : Optimizer := Optimizer.standard {rows := fun _ => 100, selectivity := fun _ => 1000}
  let q : OptimizationRequest :=
    { plan := .single [.scan "items"], sources := fun _ => some [.number] }
  let some r := o.optimize q | return false
  let invalid : OptimizationRequest := { plan := q.plan, sources := fun _ => none }
  return r.certificate.complete && r.plan == q.plan && (o.optimize invalid).isNone
