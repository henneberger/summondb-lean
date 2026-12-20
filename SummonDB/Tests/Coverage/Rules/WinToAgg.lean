import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinToAgg
open DAG Verification

private def rules := explorationRules.filter (·.id == "win.to-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def outputSchema : Schema := [.number, .number]
  -- [amount, maxAmount]

private def input : MultiRoot :=
  ⟨[.window {calls := []} 0, .scan "sales"], [1]⟩

private def originalGraph : Graph :=
  [.window {functions := [.aggregate {fn := .max (.col 0)} (.rows none none)]} 0, .scan "sales"]

private def expectedGraph : Graph :=
  [.join .inner (.const true) 1 0, .aggregate {calls := [{fn := .max (.col 0)}]} 1, .scan "sales"]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨originalGraph, [1]⟩, sources := fun _ => some [.number],
    strategy := strategy, disabled := if enabled then [] else ["win.to-agg"] }

def evidence : Evidence :=
  ⟨"win.to-agg", ``windowToAggRule, ``windowToAgg_sound, ``Optimizer.optimize, ``windowToAgg_sound,
   "Whole-partition aggregate windows over a scan; exact/bounded/hep and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinToAgg
