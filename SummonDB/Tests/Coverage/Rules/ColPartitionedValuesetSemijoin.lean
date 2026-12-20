import SummonDB.Verification.Coverage
import SummonDB.Storage.AdvancedJoin
import SummonDB.Storage.Advanced
import SummonDB.Optimizer.Execution.Run
import SummonDB.Semantics.Joins

/-!
## `col.partitioned-valueset-semijoin`

There is no registered logical-rewrite rule for this topic: the adaptive sharded
ValueSet semi-join lives in the certified storage layer, as
`SummonDB.Storage.AdvancedJoin.Lookup.valueSet` (a `Lookup` carrying a proof that its
result equals `joinRows .semi p l r`).

The production primitive is what the topic description calls the "adaptive 64-shard
partitioned ValueSet semi-join for high-cardinality IN subqueries":

* It requires an eligible equi-join spec with no residual, so the predicate is a
  pure single-column `IN`-style semi-join condition.
* It materializes the distinct non-NULL right-hand keys into a `Std.HashMap Row Bool`
  value set.
* It adapts the shard count: `count := if r.length < 256 then 1 else 64` — a
  monolithic value set for small right inputs, 64 hash shards for large ones.
* It probes the left table, keeping a row iff its key lands in a shard whose value set
  contains that key.

This file exercises the real production API, not a logical rewrite. -/

namespace SummonDB.Tests.Coverage.ColPartitionedValuesetSemijoin
open DAG Verification Storage AdvancedJoin

/-!### The production primitive and its eligibility guard -/

-- A single-column IN semi-join: `left.col 0 = right.col 0`.
private def keyPred : Pred := .eq (.col 0) (.col 1)

-- `extractEquiSpec` on the width-1 left side recovers that equality as one key pair,
-- leaving a trivial residual, so `valueSet`'s eligibility guard passes.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem eligibility :
    (let spec := extractEquiSpec 1 keyPred
     spec.eligible && spec.residual == .const true) = true ∧
    (extractEquiSpec 1 keyPred).leftCols = [0] ∧
    (extractEquiSpec 1 keyPred).rightCols = [0] := by decide

-- The primitive is partial: a non-equi predicate (no keys) and a spec with a non-trivial
-- residual both yield `none` instead of an unsound value set.
private def residualPred : Pred := .and keyPred (.gt (.col 2) (.lit 0))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem ineligible :
    (extractEquiSpec 1 (.gt (.col 0) (.lit 1))).eligible = false ∧
    Lookup.valueSet 1 (.gt (.col 0) (.lit 1)) [[1]] [[1]] = none ∧
    Lookup.valueSet 1 residualPred [[1,1,1]] [[1,1,1]] = none := by decide

/-!### Concrete data spanning both shard regimes

`smallRight` has 4 rows (`count = 1`), `boundaryRight` exactly 256 (`count = 64`),
`bigRight` 300 rows with only 6 distinct keys (`count = 64`, duplicates collapsed). -/

private def smallRight : Table := [[1], [4], [4], [.null]]
private def smallLeft : Table := [[1], [.null], [4], [4], [5], [7]]

private def boundaryRight : Table := (List.range 256).map fun i => [Cell.num (i : ℚ)]
private def boundaryLeft : Table := [[0], [255], [256], [.null], [128], [128]]

private def bigRight : Table :=
  (List.range 300).map fun i => [Cell.num ((i % 6 : Int) : ℚ)]
private def bigLeft : Table := [[0], [5], [6], [.null], [3], [3], [1]]

-- The shard threshold itself, pinned on the public boundary values.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem shard_threshold :
    smallRight.length = 4 ∧ smallRight.length < 256 ∧
    boundaryRight.length = 256 ∧ 256 ≤ boundaryRight.length := by decide

/-!### `valueSet` is exactly a semi-join

`Lookup.valueSet` returns a `Lookup` whose `kind` is `.semi`, whose `condition` is the
supplied predicate, and whose stored `result`/`valid` field says the result equals
`joinRows .semi p l r none`. We read these fields off the returned record: this is the
primitive's own contract, not a re-run of the optimizer. -/

private def hitShape (w : Nat) (p : Pred) (l r : Table) : Bool :=
  match Lookup.valueSet w p l r with
  | some s => s.kind == .semi && s.condition == p
  | none => false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem semijoin_shape :
    hitShape 1 keyPred smallLeft smallRight = true ∧
    hitShape 1 keyPred boundaryLeft boundaryRight = true ∧
    hitShape 1 keyPred bigLeft bigRight = true := by decide

-- Explicit expected tables computed by hand from `joinRows .semi` (a non-reflexive
-- comparison: each side is an independently constructed literal).
private def smallExpected : Table := [[1], [4], [4]]
private def boundaryExpected : Table := [[0], [255], [128], [128]]
private def bigExpected : Table := [[0], [5], [3], [3], [1]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem expected_tables :
    (Lookup.valueSet 1 keyPred smallLeft smallRight).map (·.result) = some smallExpected ∧
    (Lookup.valueSet 1 keyPred boundaryLeft boundaryRight).map (·.result) =
      some boundaryExpected ∧
    (Lookup.valueSet 1 keyPred bigLeft bigRight).map (·.result) = some bigExpected := by
  decide

-- For each dataset the returned `result` agrees with `joinRows .semi`.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem valid_field_agrees :
    (Lookup.valueSet 1 keyPred smallLeft smallRight).map (fun s => s.result)
      = some (joinRows .semi keyPred smallLeft smallRight) ∧
    (Lookup.valueSet 1 keyPred boundaryLeft boundaryRight).map (fun s => s.result)
      = some (joinRows .semi keyPred boundaryLeft boundaryRight) ∧
    (Lookup.valueSet 1 keyPred bigLeft bigRight).map (fun s => s.result)
      = some (joinRows .semi keyPred bigLeft bigRight) := by
  decide

-- NULL keys never match: the build side drops NULL right keys and the probe side drops
-- NULL left keys, so the semi-join over NULLs is empty.
private def nullLeft : Table := [[.null], [.null]]
private def nullRight : Table := [[.null]]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem null_boundary :
    (Lookup.valueSet 1 keyPred nullLeft nullRight).map (·.result) = some ([] : Table) ∧
    joinRows .semi keyPred nullLeft nullRight = [] := by decide

-- A near miss: keys adjacent to build keys (254 / 257 beside 255) must not collide into a
-- hit, and the boundary key 0 must be found in the 64-shard value set.
private def nearMissLeft : Table := [[254], [257], [255], [0]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem near_miss :
    (Lookup.valueSet 1 keyPred nearMissLeft boundaryRight).map (·.result) =
      some ([[255], [0]] : Table) := by decide

/-!### Use through the certified `Advanced` / `Execution` path

`Lookup.valueSet` produces a `Lookup`. The `Advanced.offer` path serves that `Lookup`
for a `.join .semi` node via `Lookup.serve`, and this is what an `Execution` carrying an
`advanced` backend runs. We build the certified `Advanced` from the primitive and check
the served row set equals the unoptimized plan's evaluation. -/

private def smallPlan : MultiRoot :=
  ⟨[.join .semi keyPred 1 2, .scan "l", .scan "r"], [0, 2, 0]⟩

private def smallSources : Schemas := fun name =>
  if name == "l" then some [.number] else if name == "r" then some [.number] else none

private def smallData : DB := fun name =>
  if name == "l" then smallLeft else if name == "r" then smallRight else []

-- The certified `Advanced` value is built from `Lookup.valueSet` on the exact tables the
-- plan materializes, so the `prepared` lookup is present and serves the semi node.
private def advancedFor (p : Pred) (l r : Table) : Storage.Advanced :=
  match Lookup.valueSet 1 p l r with
  | some lk => { prepared := some lk }
  | none => {}

private def smallAdvanced : Storage.Advanced := advancedFor keyPred smallLeft smallRight

-- The lookup is really installed (not the default `none`), so the certified path is used.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem advanced_installed : smallAdvanced.prepared.isSome = true := by decide

-- `Lookup.serve` accepts the semi-join request for the exact tables and predicate it was
-- built from, returning the certified semi-join result.
private def serves (p : Pred) (l r : Table) : Bool :=
  match Lookup.valueSet 1 p l r with
  | some s =>
    (s.serve .semi p none l r).isSome && s.left == l && s.right == r &&
      s.kind == .semi
  | none => false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem serve_contract :
    serves keyPred smallLeft smallRight = true ∧
    serves keyPred boundaryLeft boundaryRight = true ∧
    serves keyPred bigLeft bigRight = true := by decide

-- A lookup built for one table set must not serve a different table set or join kind.
private def rejects (p : Pred) (l r : Table) : Bool :=
  match Lookup.valueSet 1 p l r with
  | some s => (s.serve .semi p none l smallLeft).isNone &&
      (s.serve .inner p none l r).isNone
  | none => false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem serve_rejects_mismatch :
    rejects keyPred boundaryLeft boundaryRight = true ∧
    rejects keyPred bigLeft bigRight = true := by decide

/-!### End-to-end through the real optimizer and execution surface

The plan is a plain semi-join. With every registered rule disabled the optimizer keeps
the plan shape; we then execute it against the certified `advanced` backend and confirm
the result equals the independently computed expected table, and the root schema is
consistent. -/

private def opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def request (m : MultiRoot) (sources : Schemas) (strategy : Strategy)
    (disabled : List String) : OptimizationRequest :=
  { plan := m, sources, strategy, disabled }

private def allIds : List String := standardRegistry.rules.map (·.id)

private def checkAdvanced (m : MultiRoot) (sources : Schemas) (data : DB)
    (adv : Storage.Advanced) (expected : Table) : Bool := Id.run do
  let some r := opt.optimize (request m sources .exact allIds) | return false
  let backend : Execution := { advanced := some adv }
  let rows := m.eval data
  return r.plan == m &&
    r.execute data backend == rows &&
    rows == [expected, data "l", data "r"] &&
    m.validate sources == some [[.number], [.number], [.number]]

private def boundaryData : DB := fun name =>
  if name == "l" then boundaryLeft else if name == "r" then boundaryRight else []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem advanced_regression :
    checkAdvanced smallPlan smallSources smallData smallAdvanced smallExpected = true ∧
    checkAdvanced smallPlan smallSources boundaryData
      (advancedFor keyPred boundaryLeft boundaryRight) boundaryExpected = true := by decide

#guard checkAdvanced smallPlan smallSources smallData smallAdvanced smallExpected
#guard checkAdvanced smallPlan smallSources boundaryData
    (advancedFor keyPred boundaryLeft boundaryRight) boundaryExpected

-- Every search strategy keeps the single semi-join plan and its rows when no rule can
-- rewrite it.
private def checkStrategy (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request smallPlan smallSources strategy allIds) | return false
  return r.plan == smallPlan && r.execute smallData == smallPlan.eval smallData

#guard checkStrategy .exact
#guard checkStrategy (.bounded 1)
#guard checkStrategy (.hep 1)

-- A near miss through the optimizer: an ineligible predicate (extra residual) is not
-- servable by a `valueSet` lookup, so `valueSet` is `none` and the plan falls back to the
-- default evaluator, still producing the exact semi-join result.
private def residualPlan : MultiRoot :=
  ⟨[.join .semi residualPred 1 2, .scan "l", .scan "r"], [0, 2, 0]]

private def residualData : DB := fun name =>
  if name == "l" then [[1, 1, 1], [2, 1, 1], [.null, 1, 3]]
  else if name == "r" then [[1, 1, 1], [2, 1, 0], [.null, 1, 1]]
  else []

#guard Id.run do
  let some r := opt.optimize (request residualPlan smallSources .exact allIds) | return false
  return (Lookup.valueSet 1 residualPred (residualData "l") (residualData "r")).isNone &&
    r.execute residualData {} == residualPlan.eval residualData &&
    r.plan == residualPlan

-- GAP: there is no registered rule whose id is `col.partitioned-valueset-semijoin`
-- (`standardRegistry.rules` has no such id) and no optimizer rewrite selector for it, so
-- this topic is covered by the certified storage primitive above rather than by an
-- `Optimizer.optimize` plan-selection / cost comparison. Asserting an optimizer-driven
-- plan shape or an `objective` improvement here would be fabricated, so no `Evidence`
-- is registered for that unsupported scope.

end SummonDB.Tests.Coverage.ColPartitionedValuesetSemijoin
