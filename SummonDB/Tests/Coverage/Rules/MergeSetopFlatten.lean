import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeSetopFlatten
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "merge.setop-flatten")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Input plan: `A UNION ALL (B UNION ALL A)`

Node references are relative to the next node.

* node 0 = `union true 1 0` → reads `0+1+1 = 2` (scan "a") and `0+1+0 = 1` (inner union)
* node 1 = `union true 1 0` → reads `1+1+1 = 3` (scan "b") and `1+1+0 = 2` (scan "a")
* nodes 2, 3, 4 = scan "a", scan "b", scan "c"

So the root is `a ++ (b ++ a)`; the rewrite flattens the right operand `(b ++ a)`. -/
private def nested : Graph :=
  [.union true 1 0, .union true 1 0, .scan "a", .scan "b", .scan "c"]

private def input : MultiRoot := ⟨nested, [0]⟩

private def sources : Schemas := fun name =>
  if name == "a" then some [.number]
  else if name == "b" then some [.number]
  else if name == "c" then some [.number]
  else none

private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [4]]
  else if name == "b" then [[4], [7]]
  else [[7], [9], [.null]]

/-- Independently specified rows: `a ++ (b ++ a)`. -/
private def expectedRows : Table :=
  data "a" ++ (data "b" ++ data "a")

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["merge.setop-flatten"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "merge.setop-flatten" ∈ standardRegistry.rules.map (·.id) := by decide

end SummonDB.Tests.Coverage.MergeSetopFlatten
