import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeView
open DAG Verification

/-!
# `merge.view` — view / derived-table merging (subquery flattening)

`Rules.Materialization.mergeView` is a single-node `Expansion` registered under the topic
`merge.view` (family `materialization`, phase `explore`, priority 58).  Its contract is:

* a `.filter p i` whose input is one hop away from a `.tableSpool s` that itself reads a
  `.project es a` is folded into a single
  `.calc ((Lineage.projection es).predicate p) es a`, i.e. the predicate is pulled through
  the projection and the spool;
* every other shape (filter over a non-spooled view, a spool over a non-projection, or any
  other node) is left untouched (`.keep n`).

The rewrite is sound in the strictest sense: at node `n` the replacement's output equals
`n.exec` for every database, and the surrounding `MultiRoot` rebuild translates every root,
preserving root count/order and duplicates.
-/

/-- Only the production `merge.view` rule, taken from the real registry recipe. -/
private def rules := standardRegistry.rules.filter (·.id == "merge.view")

set_option maxRecDepth 8192 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide +kernel) }

private def sources : Schemas := fun _ => some [.number, .number]

/-- Five rows: a NULL, a duplicate pair matching region = 5, and two non-matching rows. -/
private def data : DB := fun name =>
  if name == "orders" then [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]] else [[2, 5]]

private def id : Expr := .col 0
private def region : Expr := .col 1

private def pred : Pred := .eq region (.lit 5)
private def filterNode : Node := .filter pred 0
private def spoolNode : Node := .tableSpool 0
private def projectNode : Node := .project [id, region] 0
private def scanNode : Node := .scan "orders"

/-- `SELECT id, region FROM (SELECT id, region FROM orders) v WHERE region = 5`:
    an outer filter over a spooled projection whose output feeds the predicate. -/
private def input : MultiRoot :=
  ⟨[filterNode, spoolNode, projectNode, scanNode], [0, 2, 0]⟩

/-- After merging, the predicate is pulled through the projection and the spool. -/
private def expected : MultiRoot :=
  ⟨[.calc pred [id, region] 2, .values [] [], projectNode, scanNode], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := if enabled then [] else ["merge.view"] }

/-- A non-matching near miss: there is no filter consumer at all. -/
private def nonMatching : MultiRoot :=
  ⟨[spoolNode, projectNode, scanNode], [0, 2, 0]⟩

/-- Near miss: a filter directly over a bare view (no spool hop) must be left alone. -/
private def bareView : Graph := [scanNode]

/-- Near miss: the spooled view is a plain filter, not a projection. -/
private def spooledFilter : Graph :=
  [.tableSpool 0, .filter (.gt id (.lit 1)) 0, scanNode]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "merge.view" ∈ standardRegistry.rules.map (·.id) := by decide +kernel

/-- The rule's own contract: the rewrite is sound for every graph and database. -/
theorem sound :
    "merge.view" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (Rules.Materialization.mergeView.apply g n).result db g =
        n.exec db (read (tables db g))) ∧
    ∀ (m : MultiRoot) (db : DB),
      (m.rebuild Rules.Materialization.mergeView none).eval db = m.eval db := by
  refine ⟨registered, ?_, fun m db => MultiRoot.rebuild_correct _ none db m⟩
  intro db g n
  exact Rules.Materialization.mergeView.sound db g n

/-- The expansion actually substitutes at the head node of the derived table. -/
theorem substitution :
    Rules.Materialization.mergeView.apply input.graph.tail filterNode =
      .keep (.calc pred [id, region] 2) ∧
    Rules.Materialization.mergeView.apply ([] : Graph) scanNode =
      .keep scanNode := by
  exact ⟨rfl, rfl⟩

private def expectedRows : Table := [[.null, 5], [4, 5], [4, 5]]

private def expectedSchemas : List Schema :=
  [[.number, .number], [.number, .number], [.number, .number]]

/-- End-to-end check of the real optimizer: plan shape, cost against the baseline,
evaluated rows for all three roots (duplicate `0`), validated schemas and typed execution. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data == [expectedRows, [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]], expectedRows] &&
    r.plan.validate sources == some expectedSchemas &&
    ((r.execute data).zip r.input.schemas).all (fun (t, s) => t.all (fun row => row.length == s.length)) && (r.execute data).length == r.input.schemas.length

/- Independent explicit expectations plus the near misses, all by `decide`. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    Rules.Materialization.mergeView.apply input.graph.tail filterNode =
      .keep (.calc pred [id, region] 2) ∧
    expected.validate sources = some expectedSchemas ∧
    input.validate sources = some expectedSchemas ∧
    Rules.Materialization.mergeView.apply nonMatching.graph.tail spoolNode = .keep spoolNode ∧
    Rules.Materialization.mergeView.apply bareView filterNode = .keep filterNode ∧
    Rules.Materialization.mergeView.apply spooledFilter filterNode = .keep filterNode ∧
    expected.eval data =
      [expectedRows, [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]], expectedRows] ∧
    input.eval data =
      [expectedRows, [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]], expectedRows] := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

#guard expected.eval data ==
  [expectedRows, [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]], expectedRows]
#guard input.eval data ==
  [expectedRows, [[1, 3], [.null, 5], [4, 5], [4, 5], [7, 2]], expectedRows]
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- A filter over a bare view does not expose a spooled projection and is left alone. -/
#guard match Rules.Materialization.mergeView.apply bareView filterNode with
  | .keep n => n == filterNode
  | _ => false

/- Empty base table: the merged and unmerged plans both produce no rows. -/
#guard Id.run do
  let emptyDB : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute emptyDB == [[], [], []] &&
    r.plan.validate sources == some expectedSchemas

def evidence : Evidence :=
  ⟨"merge.view", ``Rules.Materialization.mergeView, ``sound, ``Optimizer.optimize, ``regression,
   "Outer filter merged through a spooled projected derived table with NULLs, duplicates, an empty \
    base and three near misses (no filter, bare view, spooled filter)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeView
