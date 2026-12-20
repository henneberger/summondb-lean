import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `stream.union-all-pre-agg`

UNION ALL branch pre-aggregation pushdown: a decomposable global or grouped aggregation above
a `UNION ALL` is rewritten into one compact partial aggregate per branch plus a residual rollup
that recombines the branch aggregates.

Production registration: the topic is registered under the rule id `aggregate.union-pushdown`
(`DAG.aggregateCandidateRules`, family `"aggregate"`, phase `[.explore]`, priority 26, accepting
`.aggregate spec _` with `spec.pushableThroughUnionAll`). Its implementation is
`DAG.aggUnionPushdownRule`, and its exact semantics for every partition is
`Grouping.run_unionAll_pushdown`. `DAG.partialGatherRule` (`agg.two-phase`) pushes the same
partials below an `exchange .single`.

-- GAP: no rule is registered under the literal id `stream.union-all-pre-agg`, and no Flink
   `upsertAgg` sink or materialized-view residual (`mat_0 UNION ALL mat_1`) exists in the IR.
   This test therefore evidences the real registered `aggregate.union-pushdown` rule and its
   certified eager expansion, not stream-sink materialization.
-/

namespace SummonDB.Tests.Coverage.StreamUnionAllPreAgg
open DAG Verification

/-- Does the graph carry the certified `aggregate.union-pushdown` expansion shape: a final
rollup aggregate above `UNION ALL` of two per-branch partial aggregates? -/
private def hasPreAggShape : Graph → Bool
  | .aggregate _ 0 :: .union true 0 1 :: .aggregate _ _ :: .aggregate _ _ :: _ => true
  | _ => false

/-- Source names of all scans in the graph, in order. -/
private def scans (g : Graph) : List String := g.filterMap fun
  | .scan name => some name
  | _ => none

/-- Number of aggregate nodes above/below `UNION ALL`: counts the pushed partials. -/
private def aggCount (g : Graph) : Nat :=
  g.countP fun | .aggregate .. => true | _ => false

/-- Funnel `SELECT k, COUNT(*) FROM (orders UNION ALL payment) GROUP BY k` plus four further
decomposable non-distinct calls (`AggCall.decomposable` holds for all five). -/
private def spec : Grouping :=
  { keys := [.col 1]
    calls := [ { fn := .count }
             , { fn := .sum (.col 0) }
             , { fn := .min (.col 0) }
             , { fn := .max (.col 0) }
             , { fn := .countExpr (.col 0) } ] }

private def input : MultiRoot :=
  ⟨[ .aggregate spec 0
   , .union true 0 1
   , .scan "orders"
   , .scan "payment" ], [0, 2, 0]⟩

/-- Funnel with a per-call filter that every non-NULL branch row fails: still exactly pushable. -/
private def filteredSpec : Grouping :=
  { keys := []
    calls := [ { fn := .count }
             , { fn := .sum (.col 0), filter := .gt (.col 0) (.lit 1000) } ] }

private def filteredInput : MultiRoot :=
  ⟨[.aggregate filteredSpec 0, .union true 0 1, .scan "orders", .scan "payment"], [0, 2, 0]⟩

/-- Negative control: the identical DAG shape is refused when a call is DISTINCT. -/
private def distinctSpec : Grouping :=
  { keys := [.col 1], calls := [{ fn := .count, distinct := true }] }

private def distinctInput : MultiRoot :=
  ⟨[.aggregate distinctSpec 0, .union true 0 1, .scan "orders", .scan "payment"], [0, 2, 0]⟩

/-- Negative control: `UNION DISTINCT` is not a bag union, so pushdown must be refused. -/
private def distinctUnionSpec : Grouping :=
  { keys := [.col 1], calls := [{ fn := .count }] }

private def distinctUnionInput : MultiRoot :=
  ⟨[.aggregate distinctUnionSpec 0, .union false 0 1, .scan "orders", .scan "payment"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]
private def sources2 : Schemas := fun _ => some [.number, .scalar .text]
private def baseStats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }

/-- The single real production rule under test, taken from the standard registry by id. -/
private def aggRule : Rule :=
  (standardRegistry.rules.find? (·.id == "aggregate.union-pushdown")).getD
    (.ofExpansion ⟨"missing", "aggregate", [.explore], 0, fun _ => false⟩ aggUnionPushdownRule)

private def rules := aggregateCandidateRules.filter (·.id == "aggregate.union-pushdown")

private def opt : Optimizer :=
  { stats := baseStats, registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "aggregate.union-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    aggRule.id = "aggregate.union-pushdown" := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Structural facts the guards depend on: the production acceptance predicate and the
production rewriting shape (one partial aggregate per branch behind the union). -/
theorem constraints :
    spec.pushableThroughUnionAll = true ∧
    filteredSpec.pushableThroughUnionAll = true ∧
    distinctSpec.pushableThroughUnionAll = false ∧
    hasPreAggShape (MultiRoot.step (aggUnionPushdownRule.toPass "p") input).graph = true ∧
    aggCount (MultiRoot.step (aggUnionPushdownRule.toPass "p") input).graph = 3 ∧
    scans (MultiRoot.step (aggUnionPushdownRule.toPass "p") input).graph = ["orders", "payment"] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "aggregate.union-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (aggUnionPushdownRule.toPass "p") m).eval db = m.eval db) ∧
    ∀ (m : MultiRoot) (db : DB) (strategy : Strategy) (backend : Execution)
      (r : OptimizationResult { stats := baseStats }
        { plan := m, sources := sources, strategy }),
      db.Conforms sources →
      r.plan.validate sources = m.validate sources ∧
      r.execute db backend = m.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, fun m db => MultiRoot.step_sound _ _ _, ?_⟩
  intro m db strategy backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent regression: explicit expected tables and schemas on real data -/

private def funnelDB : DB := fun
  | "orders"  => [[1, .text "a"], [4, .text "b"], [4, .text "b"], [.null, .text "c"]]
  | "payment" => [[4, .text "b"], [7, .null], [9, .text "a"]]
  | _ => []

private def funnelTable : Table := funnelDB "orders" ++ funnelDB "payment"

/-- Explicit expected output of `input` on `funnelDB`, transcribed from `Grouping.run`: group
keys in first-appearance order over the concatenated branches (NULL keys collapse into one
group), with `COUNT(*)`, `SUM`, `MIN`, `MAX`, `COUNT(col 0)`. -/
private def funnelExpected : Table :=
  [ [.text "a", 2, 10, 1, 9, 2]
  , [.text "b", 3, 12, 4, 4, 3]
  , [.text "c", 1, .null, .null, .null, 0]
  , [.null, 1, 7, 7, 7, 1] ]

/-- Explicit expected per-branch partial aggregate of the `orders` branch (3 rows). -/
private def branchOrders : Table :=
  [ [.text "a", 1, 1, 1, 1, 1]
  , [.text "b", 2, 8, 4, 4, 2]
  , [.text "c", 1, .null, .null, .null, 0] ]

/-- Explicit expected per-branch partial aggregate of the `payment` branch (3 rows). -/
private def branchPayment : Table :=
  [ [.text "b", 1, 4, 4, 4, 1]
  , [.null, 1, 7, 7, 7, 1]
  , [.text "a", 1, 9, 9, 9, 1] ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- explicit expected per-branch partials on the two real branch tables
    spec.run (funnelDB "orders") = branchOrders ∧
    spec.run (funnelDB "payment") = branchPayment ∧
    -- the residual rollup over the two partials reproduces the un-pushed grouping
    (spec.finalRollup).run (branchOrders ++ branchPayment) = funnelExpected ∧
    spec.run funnelTable = funnelExpected ∧
    -- NULL / duplicate / empty boundaries of the exact partition law
    (spec.finalRollup).run (spec.run [] ++ spec.run funnelTable) = funnelExpected ∧
    (spec.finalRollup).run (spec.run funnelTable ++ spec.run []) = funnelExpected ∧
    (spec.finalRollup).run (spec.run [] ++ spec.run []) = [] ∧
    -- a duplicate row in both branches still counts twice after pre-aggregation
    spec.run [[4, .text "b"]] ++ spec.run [[4, .text "b"]] =
      [[.text "b", 1, 4, 4, 4, 1], [.text "b", 1, 4, 4, 4, 1]] ∧
    (spec.finalRollup).run (spec.run [[4, .text "b"]] ++ spec.run [[4, .text "b"]]) =
      [[.text "b", 2, 8, 4, 4, 2]] := by
  decide

/-! ## Behavior through the real optimizer -/

private def request (g : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := g, sources := sources2, strategy,
    disabled := if enabled then [] else ["aggregate.union-pushdown"] }

private def funnel (s : Graph) : MultiRoot := ⟨s, [0, 2, 0]⟩

private def graph : Graph := input.graph
private def pushed : Graph :=
  [ .aggregate spec.finalRollup 0
  , .union true 0 1
  , .aggregate spec 2
  , .aggregate spec 3
  , .scan "orders"
  , .scan "payment" ]

/-- The optimizer selects the pre-aggregated shape when the rule is enabled (exact, bounded 1
and hep 1), keeps the plan when disabled, preserves rows and schemas on the explicit expected
tables, and does not make the plan more expensive. -/
private def check (strategy : Strategy) (enabled : Bool) (g : Graph)
    (want : Graph) (expected : Table) : Bool := Id.run do
  let some r := opt.optimize (request (funnel g) strategy enabled) | return false
  let plan := if enabled then funnel want else funnel g
  let costOK := if enabled then r.cost ≤ opt.objective (funnel g) else
    r.cost == opt.objective (funnel g)
  return r.plan == plan && costOK && r.execute funnelDB == [expected, funnelDB "orders", expected] &&
    r.plan.validate sources2 == some [[.scalar .text, .number, .number, .number, .number, .number],
      [.number, .scalar .text], [.number, .scalar .text]] &&
    funnel want == ⟨want, [0, 2, 0]⟩

#guard check .exact true graph pushed funnelExpected
#guard check (.bounded 1) true graph pushed funnelExpected
#guard check (.hep 1) true graph pushed funnelExpected
#guard check .exact false graph graph funnelExpected

/-- The near-miss filtered funnel still pre-aggregates and preserves the explicit expected
NULL `SUM` of an all-filtered call, on both an empty branch database and the real one. -/
private def filteredExpected (t1 t2 : Table) : Table :=
  filteredSpec.run (t1 ++ t2)

#guard Id.run do
  let db : DB := fun _ => []
  let some r := opt.optimize (request filteredInput .exact true) | return false
  return r.execute db == [[[0, .null]], [], [[0, .null]]] &&
    r.execute db == [filteredExpected [] [], [], filteredExpected [] []]

#guard Id.run do
  let some r := opt.optimize (request filteredInput .exact true) | return false
  return r.execute funnelDB == [[[7, .null]], funnelDB "orders", [[7, .null]]] &&
    r.execute funnelDB == [filteredExpected (funnelDB "orders") (funnelDB "payment"),
      funnelDB "orders", filteredExpected (funnelDB "orders") (funnelDB "payment")]

-- Negative controls: the rule is registered but offers nothing for DISTINCT calls or for
-- `UNION DISTINCT`, and the optimizer therefore keeps the input plan verbatim.
#guard Id.run do
  let some p := CertifiedPlan.check sources2 (funnel distinctInput.graph) | return false
  return (aggRule.offer p.val).isEmpty

#guard Id.run do
  let some p := CertifiedPlan.check sources2 (funnel distinctUnionInput.graph) | return false
  return (aggRule.offer p.val).isEmpty

#guard Id.run do
  let some r := opt.optimize (request (funnel distinctInput.graph) .exact true) | return false
  return r.plan == funnel distinctInput.graph

#guard Id.run do
  let some r := opt.optimize (request (funnel distinctUnionInput.graph) .exact true)
    | return false
  return r.plan == funnel distinctUnionInput.graph

def evidence : Evidence :=
  ⟨"stream.union-all-pre-agg", ``aggUnionPushdownRule, ``sound, ``Optimizer.optimize, ``regression,
   "Decomposable grouped COUNT/SUM/MIN/MAX above UNION ALL over two streams, with per-call filters, NULL keys, duplicate rows, empty branches and DISTINCT / UNION DISTINCT negative controls"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamUnionAllPreAgg
