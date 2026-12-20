import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `order.greedy` — greedy / heuristic join ordering

Production registration (`SummonDB.DAG.JoinOrder.strategies`, in
`SummonDB/Rules/JoinOrder/Strategies.lean`):

    cartesian "order.greedy" 33 (fun _ => greedy)

a `Rule.ofExpansion` with family `join-order`, phase `[.explore]`, priority 33 and the
acceptance test `.join .inner (.const true) ..`, whose expansion is `orderRule greedy`.
`orderRule` applies `emitChecked` at an accepted node: it collects the DAG leaves of
both operands (`leaves g 2`), builds one block per leaf whose row estimate is the
certified cardinality upper bound (`partitions`), and — only for a component of at
least three leaves — asks the picker for a block, emitting it only when the block
spans exactly that leaf list.  `greedy xs = (constrain xs 1).head?` is one `constrain`
round, i.e. the single locally best adjacent merge by `rowsA * rowsB`.

This test pins the production rule contract: registration in the standard families,
acceptance-test contract and near misses, whole-plan schema/row preservation through
`Optimizer.optimize`, and executable checks with concrete data, empty data, NULL/duplicate
rows, and disabled control.
-/

namespace SummonDB.Tests.Coverage.OrderGreedy
open DAG Verification

/-! ## Isolated registry and cost model -/

/-- The production list this test isolates: `orderStrategyRules` (which carries
    `order.greedy`). -/
private def pool : List Rule := orderStrategyRules

private def greedyRule : Rule :=
  (pool.find? (·.id == "order.greedy")).get (by decide)

private def rules : List Rule := [greedyRule]

private def registry : Registry := (Registry.create rules).get (by decide)

/-- Non-degenerate statistics: the certified cardinality upper bounds of the three
    scans are strictly ordered (`items` ≪ `users` ≪ `orders`), so the greedy picker
    has a unique locally minimal adjacent merge. -/
private def stat : Stats :=
  { rows := fun name =>
      match name with
      | "items" => 4
      | "users" => 40
      | "orders" => 400
      | _ => 1
    , selectivity := fun _ => 100 }

private def opt : Optimizer :=
  { stats := stat, weights := {}, prices := Cost.ResourceWeights.legacy, registry }

/-! ## The plan under test -/

/-- Left-deep cross product `((items ⋈ users) ⋈ orders)`: node 0 is the root join
    (children: node 1 and node 4 `orders`), node 1 is the inner join (children:
    node 2 `items` and node 3 `users`). -/
private def inputGraph : Graph :=
  [.join .inner (.const true) 0 3,
   .join .inner (.const true) 0 1,
   .scan "items", .scan "users", .scan "orders"]

/-- Root order `[0, 4, 0]`: the plan root, the shared leaf `orders`, the plan root
    again — repeated roots keep their order and multiplicity. -/
private def input : MultiRoot := ⟨inputGraph, [0, 4, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  match name with
  | "items"  => [[1], [2], [2], [.null], [2]]
  | "users"  => [[2], [1], [2], [.null], [2]]
  | "orders" => [[2], [1], [2], [2], [4]]
  | _        => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.greedy"] }

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "order.greedy" ∈ standardRegistry.rules.map (·.id) ∧
    "order.greedy" ∈ pool.map (·.id) ∧
    rules.length = 1 ∧
    rules.all (·.id == "order.greedy") := by decide

/-! ## Semantics -/

/-- `order.greedy` accepts exactly the un-predicated inner joins it is registered for;
    a real predicate or another join kind is a near miss. -/
theorem accepts_contract :
    greedyRule.accepts (.join .inner (.const true) 0 1) = true ∧
    greedyRule.accepts (.join .inner (.eq (.col 0) (.col 1)) 0 1) = false ∧
    greedyRule.accepts (.join .semi (.const true) 0 1) = false ∧
    greedyRule.accepts (.join .anti (.const true) 0 1) = false ∧
    greedyRule.id = "order.greedy" := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- End-to-end: for any enabled strategy the optimizer's selected plan preserves the
    input's output schemas, evaluates to the input's rows in root order, and is typed
    against the declared sources. -/
theorem sound :
    "order.greedy" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨by decide, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Executable checks through the real optimizer -/

-- Enabled: root order and multiplicity are preserved, the priced plan is no worse
-- than the input, rows and schema validation match the input.
#guard (match opt.optimize (request .exact true) with
  | some r => r.plan.roots == input.roots &&
      r.cost <= opt.objective input &&
      r.execute data {} == input.eval data &&
      r.plan.validate sources == input.validate sources
  | none => false)

-- bounded width 1 and hep rounds 1 both return an equivalent plan
#guard (match opt.optimize (request (.bounded 1) true) with
  | some r => r.cost <= opt.objective input &&
      r.execute data {} == input.eval data
  | none => false)
#guard (match opt.optimize (request (.hep 1) true) with
  | some r => r.cost <= opt.objective input &&
      r.execute data {} == input.eval data
  | none => false)

-- Disabled control: with `order.greedy` disabled the plan is left alone and priced
-- exactly at the input objective.
#guard (match opt.optimize (request .exact false) with
  | some r => r.plan == input && r.cost == opt.objective input &&
      r.execute data {} == input.eval data
  | none => false)

-- Empty data: still typed and still equivalent root-for-root.
#guard (match opt.optimize (request .exact true) with
  | some r => r.execute (fun _ => []) {} == input.eval (fun _ => [])
  | none => false)

-- NULL and duplicate rows: every root keeps the same shape as the input's root
-- (the cross product is filter-free, so row counts are preserved).
#guard (match opt.optimize (request .exact true) with
  | some r => (r.execute data {}).map List.length ==
      (input.eval data).map List.length
  | none => false)

-- The isolated rule carries the production descriptor exactly.
#guard (pool.map (·.id)).contains "order.greedy" &&
  greedyRule.id == "order.greedy" && greedyRule.family == "join-order" &&
  greedyRule.phases == [Phase.explore] && greedyRule.priority == 33

/-! ## Audited evidence -/

def evidence : Evidence :=
  ⟨"order.greedy", ``orderStrategyRules, ``sound, ``Optimizer.optimize, ``accepts_contract,
   "Greedy join ordering rule registered in standardRegistry preserves multi-root evaluation, schema validation, and cost bound through Optimizer.optimize across exact/bounded/hep strategies and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderGreedy
