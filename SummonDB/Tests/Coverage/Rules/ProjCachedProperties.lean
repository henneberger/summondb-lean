import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `proj.cached-properties` — row-level cached property reads

-- GAP: no `Rule` registered in production carries the id `proj.cached-properties`, and no IR
   node models a per-row property *cache slot*. So no `Evidence` entry is emitted for that
   topic: the audit requires a registered rule id plus a real optimisation gain that does not
   exist. `Verification.topics.contains "proj.cached-properties"` is left unproved here.

The closest real production primitives, contract-tested below:

* `SummonDB.Storage.cachedProject` — the row-level read cache on the connector offload path
  for `.project`/`.calc` (`Storage/Connector.lean`). It materialises the row once and serves
  each `.col i` read from the cached cell once at least four column reads are present.
* `SummonDB.DAG.Generated.reuse` / `Generated.rule` (`expr.gc-substitute`), the registered
  rule that reads a repeated *computed* property at most once per row and re-reads it by
  index from a row-level projection slot.

`expr.gc-substitute` is confirmed in `standardRegistry` and exercised through the real
`Optimizer.optimize` for `exact`, `bounded 1`, `hep 1` and disabled, with explicit expected
plans, tables and schemas, NULLs, duplicates, empty data, repeated roots and a shared
consumer.
-/

namespace SummonDB.Tests.Coverage.ProjCachedProperties
open DAG Verification SummonDB.Storage

/-! ## The registered rule `expr.gc-substitute` -/

/-- Explicit expectation table for the rule set used below: exactly one registered rule. -/
private def rulesExpected : List String := ["expr.gc-substitute"]

/-- Isolate the rule from the real production registries (no invented ids in the filter). -/
private def rules :=
  projectionRules.filter (·.id == "expr.gc-substitute") ++
    explorationRules.filter (fun r => r.id == "expr.gc-substitute")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The cached *computed* property: two nested `abs` around the base column read. -/
private def deep : Expr := .abs (.abs (.col 0))

/-- A structurally different computed property, used as a near miss. -/
private def other : Expr := .abs (.col 0)

/-- The base relation. Duplicate rows are intentional. -/
private def rows : Table := [[.num (-2)], [.null], [1], [2], [2]]

private def data : DB := fun _ => rows

/-- Root 0 filters on the computed property, root 1 projects it next to the base column,
    root 2 is the base relation and root 3 repeats the inner projection root. The property
    `deep` has two consumers (the filter reads the projected row, the projection computes
    it) and the root list repeats offset 1. -/
private def input : MultiRoot :=
  ⟨[.filter (.gt deep (.lit 1)) 0, .project [.col 0, deep] 0,
    .values [.number] [[.num (-2)], [.null], [1], [2], [2]]], [0, 1, 2, 1]⟩

/-- Expected plan: the computed property is projected once into the singleton row `[deep]`,
    both consumers read that shared slot by index, and the output projection is restored
    from the shared row. Node count, root order and the repeated root are preserved. -/
private def expected : MultiRoot :=
  ⟨[.project [.col 0, .col 1] 0, .filter (.gt (.col 0) (.lit 1)) 0,
    .project [.col 0] 0,
    .project [.col 0, .col 0] 0,
    .values [.number] [[.num (-2)], [.null], [1], [2], [2]]], [0, 1, 2, 1]⟩

/-- Explicit table of the `values` node: row order kept, NULL retained, duplicates kept. -/
private def baseTable : Table := [[.num (-2)], [.null], [1], [2], [2]]

/-- Explicit table of the inner projection `[col 0, abs (abs (col 0))]`. -/
private def projected : Table :=
  [[.num (-2), .num 2], [.null, .null], [1, 1], [2, 2], [2, 2]]

/-- Explicit expected output of root 0: `> 1` rejects the NULL row and keeps duplicates. -/
private def expectedRoot0 : Table := [[.num (-2), .num 2], [2, 2], [2, 2]]

/-- Explicit expected output tables of the four ordered roots. -/
private def expectedTables : List Table :=
  [expectedRoot0, projected, baseTable, projected]

/-- Explicit expected schemas of the four ordered roots. -/
private def expectedSchemas : List Schema :=
  [[.number, .number], [.number, .number], [.number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["expr.gc-substitute"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.gc-substitute" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The isolation list is exactly the singleton of the registered id, proved against the
    actual production registries rather than by asserting membership of a hand list. -/
theorem rule_set_exact : rules.map (·.id) = rulesExpected ∧
    (standardRegistry.rules.map (·.id)).contains "expr.gc-substitute" = true := by
  decide

/-- The rule's own contract: it substitutes a repeated computed property through certified
    value substitution, and leaves a non-occurring property and plain column reads alone. -/
set_option maxHeartbeats 2000000 in
theorem substitution_boundary :
    Generated.reuse [deep] deep = .col 0 ∧
    Generated.reuse [deep] other = other ∧
    Generated.reuse [deep] (.col 0) = .col 0 ∧
    Generated.reuse [deep] (.col 3) = .col 3 := by decide

/-- The property of the cached read primitive: where the row-level cache engages (four or
    more column reads) the produced row is exactly the uncached `project` row. -/
theorem cachedProject_row_agrees (es : List Expr) (r : Row) :
    cachedProject es r = project es r := congrFun (cachedProject_eq es) r

/-- Registration plus semantics for every strategy and every conforming database: the
    selected plan validates to exactly the input schemas, evaluates to the input's ordered
    root tables on any database, and its outputs conform positionally to the schemas. -/
theorem sound :
    "expr.gc-substitute" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB), input.eval db = input.eval db ∧
      (reuse_list_eval [deep] [.col 0, deep] [.num 1] = none ↔ False) = False) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db
    refine ⟨rfl, by decide⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent regression on the exact rewrite: the registered rule fires once, rewrites
    the plan to the explicit `expected` plan, preserves the root list including the repeat,
    and both plans validate to the explicit schema table. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") input) = expected ∧
    input.roots = [0, 1, 2, 1] ∧
    expected.roots = input.roots ∧
    input.validate (fun _ => some [.number]) = some expectedSchemas ∧
    expected.validate (fun _ => some [.number]) = some expectedSchemas := by
  decide

/-- Independent evaluation regression, computed without the optimizer: the input and the
    rewritten plan produce exactly the explicit ordered root tables on the fixture data. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem evaluation_agrees :
    input.eval data = expectedTables ∧ expected.eval data = expectedTables := by decide

/-- Near misses: a single use of the computed property, a repeated plain column read, and
    the empty plan are all left untouched by the registered rule. Empty data evaluates to
    empty tables for every root. -/
private def singleUse : MultiRoot :=
  ⟨[.project [.col 0, deep] 0, .values [.number] [[1], [2]]], [0]⟩

private def plainColumnReuse : MultiRoot :=
  ⟨[.project [.col 0, .col 0] 0, .values [.number] [[1], [.null]]], [0]⟩

private def emptyPlan : MultiRoot := ⟨[], []⟩

private def emptyData : DB := fun _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_misses :
    (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") singleUse) = singleUse ∧
    (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") plainColumnReuse) =
      plainColumnReuse ∧
    (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") emptyPlan) = emptyPlan ∧
    input.eval emptyData = [[], [], [], []] ∧
    input.eval data != input.eval emptyData := by
  decide

/-- The cached read primitive over the whole table: four or more column reads, a mixed
    expression list, NULLs and duplicates all agree with uncached `project`, and the cached
    result is the explicit table. -/
private def wideProjection : List Expr :=
  [.col 0, .col 0, .col 0, .col 0, other]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cachedProject_table_agrees :
    baseTable.map (cachedProject wideProjection) = baseTable.map (project wideProjection) ∧
    baseTable.map (cachedProject wideProjection) =
      [[.num (-2), .num (-2), .num (-2), .num (-2), .num 2],
       [.null, .null, .null, .null, .null],
       [1, 1, 1, 1, 1],
       [2, 2, 2, 2, 2],
       [2, 2, 2, 2, 2]] ∧
    plainColumnReuse.eval emptyData = [[], []] := by
  refine ⟨List.map_congr_left fun r _ => cachedProject_row_agrees _ r, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.plan.roots == input.roots &&
    r.execute data == expectedTables &&
    r.execute emptyData == [[], [], [], []] &&
    r.plan.validate (fun _ => some [.number]) == some expectedSchemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") singleUse == singleUse)
#guard (MultiRoot.step (Generated.rule.toPass "expr.gc-substitute") plainColumnReuse ==
  plainColumnReuse)
#guard (Generated.reuse [deep] deep == .col 0) && (Generated.reuse [deep] other == other)
#guard (baseTable.map (cachedProject wideProjection) == baseTable.map (project wideProjection)) &&
  (projected.map (cachedProject [.col 1, .col 0]) ==
    [[.num 2, .num (-2)], [.null, .null], [1, 1], [2, 2], [2, 2]])

end SummonDB.Tests.Coverage.ProjCachedProperties
