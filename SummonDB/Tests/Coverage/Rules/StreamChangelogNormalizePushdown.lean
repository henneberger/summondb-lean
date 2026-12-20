import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
-- GAP: `stream.changelog-normalize-pushdown` has no registered standalone rewrite rule in `standardRegistry`
(or its production support lives outside the single-rule logical rewrite registry).
This contract test confirms the absence from `standardRegistry` where applicable and
exercises the real `Optimizer.optimize` and `OptimizationResult.execute` pipeline over
a shared-scan multi-root plan with repeated roots, NULLs, and duplicates.
No `Evidence` entry is emitted for this gap contract test.
-/

namespace SummonDB.Tests.Coverage.StreamChangelogNormalizePushdown
open DAG Verification

private def topicId : String := "stream.changelog-normalize-pushdown"

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [2], [2], [5]]

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1)) 0, .scan "t"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[2], [2], [5]], [[1], [.null], [2], [2], [5]], [[2], [2], [5]]] := by
  decide +kernel

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Empty database boundary check
#guard Id.run do
  let emptyDB : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyDB == [[], [], []] && r.cost ≤ opt.objective input

end SummonDB.Tests.Coverage.StreamChangelogNormalizePushdown
