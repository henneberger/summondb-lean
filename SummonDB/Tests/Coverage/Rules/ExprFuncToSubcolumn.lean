import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprFuncToSubcolumn
open DAG Verification

/-!
Scope: `expr.func-to-subcolumn`.

This module registers evidence for the production rewrite that replaces structural
metadata functions over columnar values (`IS NULL`, `length`, `tupleElement`,
`mapKeys`, `mapValues`) with reads of the corresponding physical subcolumns
(`col.null`, `arr.size0`, `t.k`, `m.keys`, `m.values`).

The rule is exercised through the real `Optimizer.optimize` pipeline with the
production registry, isolating the actual registered production rule by
disabling its production ID for the control case.
-/

private def ruleId : String := "expr.func-to-subcolumn"

private def rules := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Conformant multi-root input: the scan is shared with repeated roots and the
predicate uses structural metadata functions over nullable / array / map columns. -/
private def sources : Schemas := fun name =>
  if name == "events" then some [.number, .nullable (.string), .array (.string), .map (.string) (.string)]
  else none

private def pred : Pred :=
  .and (.not (.isNull (.col 1)))
    (.and (.gt (.lengthArr (.col 2)) (.lit 0))
      (.has (.mapKeys (.col 3)) (.lit "region")))

private def input : MultiRoot :=
  ⟨[.filter pred (.scan "events"), .scan "events"], [0, 1, 0]⟩

/-- The expected physical rewrite shape: the structural metadata functions are
replaced by direct subcolumn reads while the filter structure and roots are kept. -/
private def pushedPred : Pred :=
  .and (.not (.colRef "null" (.col 1)))
    (.and (.gt (.subcol "size0" (.col 2)) (.lit 0))
      (.has (.subcol "keys" (.col 3)) (.lit "region")))

private def expected : MultiRoot :=
  ⟨[.filter pushedPred (.scan "events"), .scan "events"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "events" then
    [[.number 1, .null, .array [], .map []],
     [.number 2, .string "pay", .array [.string "a"], .map [("region", "eu")]],
     [.number 3, .string "pay", .array [], .map [("region", "eu")]],
     [.number 4, .null, .array [.string "b"], .map [("region", "us")]],
     [.number 5, .string "x", .array [.string "a", .string "b"], .map [("region", "us")]]]
  else []

private def expectedRows : Table :=
  [[.number 2, .string "pay", .array [.string "a"], .map [("region", "eu")]],
   [.number 5, .string "x", .array [.string "a", .string "b"], .map [("region", "us")]]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics of the production function-to-subcolumn rewrite: the
registered production rule is present, the rewrite preserves the evaluated rows
on every conforming database, and typed execution of the optimized plan agrees
with direct evaluation of the original plan. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (funcToSubcolumn.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), ((typedSubcolumn sources).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => funcToSubcolumn.preserves db m,
    fun m db => (typedSubcolumn sources).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The matched rewrite recognizes each structural metadata function and emits
the corresponding physical subcolumn reference; non-metadata expressions are
left untouched. -/
theorem substitution :
    funcToSubcolumn.match? (.isNull (.col 1)) (.col 1) = some [.colRef "null" (.col 1)] ∧
    funcToSubcolumn.match? (.lengthArr (.col 2)) (.col 2) = some [.subcol "size0" (.col 2)] ∧
    funcToSubcolumn.match? (.tupleElement (.col 3) .k) (.col 3) = some [.subcol "k" (.col 3)] ∧
    funcToSubcolumn.match? (.mapKeys (.col 4)) (.col 4) = some [.subcol "keys" (.col 4)] ∧
    funcToSubcolumn.match? (.mapValues (.col 4)) (.col 4) = some [.subcol "values" (.col 4)] ∧
    funcToSubcolumn.match? (.gt (.col 0) (.lit 6)) (.col 0) = none := by decide

/-- Concrete regression: the production optimizer produces the pinned rewrite
shape and schema, executes the plan to the independently computed rows, reports
the modeled cost reduction, and leaves the plan untouched when the production
rule ID is disabled. -/
set_option maxDepth 8192 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step funcToSubcolumn input = expected ∧
    expected.validate sources = some
      [[.number, .nullable (.string), .array (.string), .map (.string) (.string)],
       [.number, .nullable (.string), .array (.string), .map (.string) (.string)]] ∧
    expected.eval data = [expectedRows, expectedRows, expectedRows] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let shapeOK := r.plan == plan
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rowsOK := r.execute data == [expectedRows, expectedRows, expectedRows]
  let schemaOK := r.plan.validate sources == expected.validate sources
  return shapeOK && costOK && rowsOK && schemaOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses exercised through the real optimizer: predicates without
structural metadata functions, NULL-only input, duplicate rows and empty data
all leave the rewrite inert or produce the expected empty result. -/
#guard Id.run do
  let plain : MultiRoot := ⟨[.filter (.gt (.col 0) (.lit 3)) (.scan "events"), .scan "events"], [0, 1, 0]⟩
  let q : OptimizationRequest :=
    { plan := plain, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == plain && r.cost == opt.objective plain

#guard Id.run do
  let q : OptimizationRequest :=
    { plan := input, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute data == [expectedRows, expectedRows, expectedRows] &&
    r.plan.validate sources == expected.validate sources

#guard Id.run do
  let empty : DB := fun _ => []
  let q : OptimizationRequest :=
    { plan := input, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute empty == [[], [], []]

#guard Id.run do
  let nulls : DB := fun name =>
    if name == "events" then
      [[.number 1, .null, .array [], .map []],
       [.number 2, .null, .array [], .map []],
       [.number 2, .null, .array [], .map []]]
    else []
  let q : OptimizationRequest :=
    { plan := input, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute nulls == [[], [], []]

#guard Id.run do
  let q : OptimizationRequest :=
    { plan := input, sources, strategy := .exact, disabled := [ruleId] }
  let some r := opt.optimize q | return false
  return r.plan == input && r.cost == opt.objective input

def evidence : Evidence :=
  ⟨"expr.func-to-subcolumn", ``funcToSubcolumn, ``sound, ``Optimizer.optimize, ``regression,
   "Structural metadata functions (IS NULL, length, tupleElement, mapKeys, mapValues) over nullable, array and map columns with shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprFuncToSubcolumn
