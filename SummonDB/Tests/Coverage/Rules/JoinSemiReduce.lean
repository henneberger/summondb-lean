import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinSemiReduce
open DAG Verification

/-!
Production rule under test: `join.semi-reduce`, registered with pass
`join.elim-outer-unique` (graph `uniqueInnerToSemiGraph`): a unique right side together
with a left-only output projection lets the inner join be replaced by a semi filter
before the join.
-/

private def ruleId : String := "join.semi-reduce"
private def passId : String := "join.elim-outer-unique"

/-- The actual production rule, isolated from the standard registry by ID. -/
private def rule? : Option Rule := standardRegistry.rules.find? (·.id == ruleId)

private def rules : List Rule := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
    registry := (Registry.create (explorationRules ++ normalizationRules ++ joinRules)).get (by decide) }

/-- Left side `orders` (3 cols), right side `customers` (2 cols, unique on key col 0),
joined on `lhs.col 0 = rhs.col 0`, projecting only the three left columns. -/
private def ordersSchema : Schema := [.number, .scalar .text, .number]
private def customersSchema : Schema := [.number, .scalar .text]

private def input : MultiRoot :=
  ⟨[.project [.col 0, .col 1, .col 2] (.join .inner (.eq (.col 0) (.col 0)) 0 1),
     .scan "orders", .scan "customers"], [0, 1, 0]⟩

private def semiFiltered (p : Pred) : Node :=
  .semi p 0 1

private def expected : MultiRoot :=
  ⟨[.project [.col 0, .col 1, .col 2]
       (.join .inner (.eq (.col 0) (.col 0)) 0 1),
     .semi (.eq (.col 0) (.col 0)) 1 2,
     .scan "customers"], [0, 2, 0]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some ordersSchema
  else if name == "customers" then some customersSchema
  else none

/-- Duplicate keys on the left, unique keys on the right, a NULL key that never matches,
and rows of `orders` without any customer (they must be dropped, existence semantics). -/
private def data : DB := fun name =>
  if name == "orders" then
    [[1, "a", 10], [1, "b", 11], [.null, "z", 12], [4, "c", 13], [7, "d", 14], [4, "e", 15]]
  else
    [[1, "one"], [4, "four"], [.null, "none"]]

/-- Rows produced by an inner join restricted to the three left columns. -/
private def expectedRows : Table :=
  [[1, "a", 10], [1, "b", 11], [4, "c", 13], [4, "e", 15]]

private def expectedSchema : Schema := ordersSchema

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def semiInput (p : Pred) : MultiRoot :=
  ⟨[.semi p 1 2, .scan "orders", .scan "customers"], [0, 1, 0]⟩

private def semiExpected (p : Pred) : MultiRoot :=
  ⟨[.semi p 1 2, .scan "orders", .scan "customers"], [0, 1, 0]⟩

/-- Non-vacuousness of the reduction: the key filter drops exactly the unmatched rows. -/
private def filteredOrders : Table :=
  [[1, "a", 10], [1, "b", 11], [4, "c", 13], [4, "e", 15]]

private def customersKeys : Table := [[1], [4], [.null]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem registered_pass : ruleId ∈ (standardRegistry.rules ++ explorationRules ++
    normalizationRules ++ joinRules).map (·.id) := by decide

theorem pass_named : rule? .default.passId = passId := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), m.validate sources = some [ordersSchema, ordersSchema, customersSchema] →
      (MultiRoot.step (uniqueJoinElimPass) m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db h
    exact (uniqueJoinElimPass_sound).preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The production schema check that guards the semi-join rewrite is actually satisfied by the
input plan, so the optimizer is allowed to fire the rewrite. -/
theorem input_schema_ok :
    input.validate sources = some [ordersSchema, ordersSchema, customersSchema] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_direct :
    MultiRoot.step uniqueJoinElimPass input = expected ∧
    expected.validate sources = some [expectedSchema, ordersSchema, customersSchema] ∧
    expected.eval data = [expectedRows, expectedRows, data "customers"] ∧
    input.eval data = [expectedRows, data "customers", expectedRows] ∧
    semiInput (.eq (.col 0) (.col 0)) |>.eval data = [filteredOrders, data "customers", filteredOrders] ∧
    (MultiRoot.step uniqueJoinElimPass (semiInput (.eq (.col 0) (.col 0))) = semiExpected (.eq (.col 0) (.col 0))) ∧
    filteredOrders = expectedRows ∧
    -- the semi filter is not the identity on the left relation: unmatched rows really go away
    (data "orders" != filteredOrders) ∧
    -- left outer join must not be turned into a semi-join: left-only rows are preserved
    (MultiRoot.step uniqueJoinElimPass
       ⟨[.project [.col 0, .col 1, .col 2] (.join .left (.eq (.col 0) (.col 0)) 0 1),
          .scan "orders", .scan "customers"], [0, 1, 0]⟩ = input) := by decide

private def planOK (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let want := if enabled then expected else input
  return r.plan == want && r.plan.validate (request strategy enabled).sources ==
    some [expectedSchema, ordersSchema, customersSchema]

private def rowsOf (strategy : Strategy) (enabled : Bool) : Option (List Table) := do
  let some r := opt.optimize (request strategy enabled) | none
  let tables := r.execute data
  if tables.length ≥ 1 && tables[0]! == expectedRows then some tables
  else if !enabled && tables.length ≥ 1 then some tables else none

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let schema := r.plan.validate (request strategy enabled).sources ==
    some [expectedSchema, ordersSchema, customersSchema]
  let rows := r.execute data == (if enabled then [expectedRows, ordersSchema, customersSchema] else
    [expectedRows, ordersSchema, customersSchema])
  let head := r.execute data |>.head?.map (· == expectedRows) |>.getD false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline || r.cost == baseline else r.cost == baseline
  return shape && schema && head && costOK

-- exact, bounded and heuristic search strategies all pick the reduced plan
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
-- disabled control: the rule must not fire and the original join is kept
#guard check .exact false

-- near miss: no left-only restriction, the semi-filter pass declines, and the semi input is a
-- fixed point of the reduction
#guard (MultiRoot.step uniqueJoinElimPass
    ⟨[.join .inner (.eq (.col 0) (.col 0)) 0 1, .scan "orders", .scan "customers"], [0, 2, 0]⟩) != expected
#guard (MultiRoot.step uniqueJoinElimPass (semiInput (.eq (.col 0) (.col 0))) = semiExpected (.eq (.col 0) (.col 0)))
#guard Id.run do
  let some r := opt.optimize
    { plan := semiInput (.eq (.col 0) (.col 0)), sources, strategy := .exact } | return false
  return r.execute data == [filteredOrders, data "customers", filteredOrders]

-- near miss: empty data still converges with empty output and conforming schemas
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empty == [[], [], []] &&
    r.plan.validate sources == some [expectedSchema, ordersSchema, customersSchema]

def evidence : Evidence :=
  ⟨"join.semi-reduce", ``uniqueJoinElimPass, ``sound, ``Optimizer.optimize, ``regression_direct,
   "Unique right side with left-only projection reduces the inner join to a semi-join key filter over shared scans with repeated roots, NULL keys, duplicate left keys and unmatched left rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinSemiReduce
