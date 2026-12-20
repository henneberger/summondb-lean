import SummonDB.Tests.Integration.Harness
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphOptionalElim
open DAG Integration Verification SummonDB.Rules.Graph.Patterns

private def probe (cap col : Nat) : Witness :=
  { id := "graph.optional-elim", roots := [0,1,0], graph :=
    [.project [.col col] 0, .correlate (.left 1) (.eq (.col 0) (.col 1)) (some cap) 0 1,
     .values [.number] [[4],[1],[4],[.null]], .scan "items"] }

private def pass := optionalElim.toPass "graph.optional-elim"

theorem sound (db : DB) (m : MultiRoot) : (MultiRoot.step pass m).eval db = m.eval db :=
  MultiRoot.step_sound _ _ _

theorem regression :
    (optionalElim.apply (probe 1 0).graph.tail (.project [.col 0] 0)).nodes =
      [.project [.col 0] 1] ∧
    (optionalElim.apply (probe 2 0).graph.tail (.project [.col 0] 0)).nodes =
      [.project [.col 0] 0] := by decide

#guard checkWitness (probe 1 0)
#guard eval Tests.db (probe 1 0).graph == [[4],[1],[4],[.null]]
#guard eval Tests.db (probe 2 0).graph == [[4],[4],[1],[4],[4],[.null]]
#guard eval (fun _ => []) (probe 1 1).graph == [[.null],[.null],[.null],[.null]]
#guard [probe 2 0, probe 1 1].all fun w => Id.run do
  let some p := CertifiedPlan.check w.sources ⟨w.graph,w.roots⟩ | return false
  let some r := standardRegistry.rules.find? (·.id == w.id) | return false
  return (r.offer p.val).isEmpty

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create (standardRegistry.rules.filter (·.id == "graph.optional-elim"))).get (by decide) }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let w := probe 1 0
  let req : OptimizationRequest :=
    { plan := ⟨w.graph, w.roots⟩, sources := w.sources, strategy,
      disabled := if enabled then [] else ["graph.optional-elim"] }
  let some r := opt.optimize req | return false
  let expected := (MultiRoot.eval Tests.db ⟨w.graph, w.roots⟩)
  return r.execute Tests.db == expected &&
    r.plan.validate w.sources == req.plan.validate w.sources &&
    (if enabled then r.cost <= opt.objective req.plan else r.cost == opt.objective req.plan)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.optional-elim", ``optionalElim, ``sound, ``Optimizer.optimize, ``regression,
   "Drop a single-match optional probe only for left-only projections, keeping the shared probe observable through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOptionalElim
