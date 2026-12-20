import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `join.const-table` — single-row constant table inlining

`SummonDB/Rules/Join/Elimination.lean` section 4 is documented as
``join.single-row-values`` / ``join.const-table``: "inlining a single-row constant
`.values _ [row]` join operand into a `filter` + `project`, preserving exact row order
and schema."

-- GAP: the topic `join.const-table` has **no registered rule id of its own**. The only
-- production registration of that documented behaviour is `join.single-row-values`
-- (`SummonDB/Rules/Join/CandidateRegistry.lean`, backed by `singleRowValuesExpansion`).
-- There is no plan-time "constant substitution" that turns `t2.x` into a literal
-- reference; the production primitive inlines the constant operand into a projection
-- plus a residual filter. `join.const-table` is therefore treated here as the alias of
-- the real registered rule id `join.single-row-values`, and every assertion below is
-- made against the real `standardRegistry` entry.

The rule fires on an **inner** join whose *post-order image* (because `Expansion.apply`
works bottom-up on the already-rewritten prefix, see `prior`) of one operand is a
single-row `.values _ [c]`, and whose *other* operand has a certified row width.
It then emits two nodes, filter first, producing `filter (w): project(copy ++ c.lit)`
(from the left operand) or `filter (w): project(c.lit ++ copy)` (from the right
operand). The output row order, bag multiplicity and schema are preserved exactly.
-/

namespace SummonDB.Tests.Coverage.JoinConstTable
open DAG Verification

/-- The real registered rule id covering this topic. -/
private def ruleId : String := "join.single-row-values"

private def rules := joinRules.filter (·.id == ruleId)

private def reg : Registry := (Registry.create rules).get (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }, registry := reg }

/-! ## Plan shapes under test -/

/-- Constant table on the **right**: `lhs ⋈ C` where `C` is a single-row literal table.
`roots = [0, 2, 0]` exercises a repeated root and a shared consumer of the *unwritten*
right-hand constant table (which is still reachable from root `2`). -/
private def rightPlan : MultiRoot :=
  ⟨[.join .inner eqOnConst 0 1,
     .values [.number, .number] lhsRows,
     .values [.number, .number] [[9, 999]]],
   [0, 2, 0]⟩

/-- Constant table on the **left**: `C ⋈ rhs`. -/
private def leftPlan : MultiRoot :=
  ⟨[.join .inner eqOnConst 0 1,
     .values [.number, .number] [[9, 999]],
     .values [.number, .number] rhsRows],
   [0, 2, 0]⟩

private def eqOnConst : Pred := .eq (.col 0) (.col 2)

/-- Independent explicit expectation for `rightPlan`: the join over the single-row right
operand becomes a filter over a projection that positions the constant literals. -/
private def rightExpected : MultiRoot :=
  ⟨[.filter eqOnConst 0,
     .project [.col 0, .col 1, .lit (.num 9), .lit (.num 999)] 0,
     .values [.number, .number] lhsRows,
     .values [.number, .number] [[9, 999]]],
   [0, 3, 0]⟩

private def leftExpected : MultiRoot :=
  ⟨[.filter eqOnConst 0,
     .project [.lit (.num 9), .lit (.num 999), .col 0, .col 1] 0,
     .values [.number, .number] [[9, 999]],
     .values [.number, .number] rhsRows],
   [0, 3, 0]⟩

/-- Left operand rows: a NULL, duplicates, and a non-matching value. -/
private def lhsRows : Table := [[9, 1], [.null, 2], [7, 3], [9, 1]]

/-- Right operand rows for the left-constant shape. -/
private def rhsRows : Table := [[9, 1], [7, 3], [9, 1]]

private def sources : Schemas := fun _ => some [.number, .number]

/-- Two-column join output: `(left row) ++ (right row)`. -/
private def expectedTable : Table := [[9, 1, 9, 999], [9, 1, 9, 999]]

/-- The shared constant table is still materialised for root 2. -/
private def constTable : Table := [[9, 999]]

private def db : DB := fun _ => []

private def lhsDb : DB := fun _ => lhsRows

/-- Conforming database for `rightPlan`/`leftPlan` (both operands are `.values`). -/
private def localDb : DB := fun _ => []

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else [ruleId] }

/-! ## Registration and soundness against `standardRegistry` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (singleRowValuesPass.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => singleRowValuesPass.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## One-step shape: the rule really inlines the constant operand -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step singleRowValuesPass rightPlan = rightExpected ∧
    MultiRoot.step singleRowValuesPass leftPlan = leftExpected ∧
    rightExpected.validate sources = some [[.number, .number, .number, .number],
      [.number, .number], [.number, .number, .number, .number]] ∧
    leftExpected.validate sources = some [[.number, .number, .number, .number],
      [.number, .number, .number, .number], [.number, .number]] := by decide

/-! ## Negative boundaries: the rule must NOT fire -/

/-- The constant operand is *not* the result of any prior node in this graph position:
`prior` is applied to the *rewritten prefix*, so a bare last node still inlines, but a
constant **filtered** away to zero rows must not be inlined (it is not a `.values [c]`). -/
def zeroRowPlan : MultiRoot :=
  ⟨[.join .inner eqOnConst 0 1,
     .values [.number, .number] lhsRows,
     .values [.number, .number] []],
   [0]⟩

/-- A two-row constant operand: the inlining is only valid for a single row. -/
def twoRowPlan : MultiRoot :=
  ⟨[.join .inner eqOnConst 0 1,
     .values [.number, .number] lhsRows,
     .values [.number, .number] [[9, 999], [7, 3]]],
   [0]⟩

/-- A **semi** join is not an inner join; the identity rewrite is not applied. -/
def semiPlan : MultiRoot :=
  ⟨[.join .semi eqOnConst 0 1,
     .values [.number, .number] lhsRows,
     .values [.number, .number] [[9, 999]]],
   [0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nearMisses :
    MultiRoot.step singleRowValuesPass zeroRowPlan = zeroRowPlan ∧
    MultiRoot.step singleRowValuesPass twoRowPlan = twoRowPlan ∧
    MultiRoot.step singleRowValuesPass semiPlan = semiPlan := by decide

/-- With no constant operand the pass is the identity (schema and roots untouched). -/
def scanPlan : MultiRoot :=
  ⟨[.join .inner eqOnConst 0 1, .scan "lhs", .values [.number, .number] [[9, 999]]], [0, 2]⟩

theorem scanIdentity : MultiRoot.step singleRowValuesPass scanPlan = scanPlan := by decide

/-! ## Optimizer selection, expected cost, and execution across strategies -/

set_option maxHeartbeats 2000000 in
private theorem optimistic
    (strategy : Strategy) :
    ∀ (r : OptimizationResult opt (request rightExpected strategy true)),
      r.cost ≤ opt.objective rightExpected :=
  fun r => r.cost_le

private def check (strategy : Strategy) (enabled : Bool) (plan expectedOut : MultiRoot)
    (schema : Schema) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := if enabled then r.plan == expectedOut else r.plan == plan
  let cost := if enabled then r.cost < opt.objective plan
              else r.cost == opt.objective plan
  return shape && cost &&
    r.execute localDb == [expectedTable, constTable, expectedTable] &&
    r.plan.validate sources == some [schema, schema, schema] &&
    -- The optimizer result is sound for this concrete database.
    r.execute localDb == plan.eval localDb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem schemaOfRight : Schema := [.number, .number, .number, .number]

#guard check .exact true rightPlan rightExpected [.number, .number, .number, .number]
#guard check (.bounded 1) true rightPlan rightExpected [.number, .number, .number, .number]
#guard check (.hep 1) true rightPlan rightExpected [.number, .number, .number, .number]
#guard check .exact false rightPlan rightPlan [.number, .number, .number, .number]
#guard check .exact true leftPlan leftExpected [.number, .number, .number, .number]

/-! ## Explicit expected outputs, independent of the plan text -/

#guard rightPlan.eval localDb == [expectedTable, constTable, expectedTable]
#guard leftPlan.eval localDb == [expectedTable, constTable, expectedTable]
#guard (MultiRoot.step singleRowValuesPass rightPlan).eval localDb ==
    rightPlan.eval localDb
#guard (MultiRoot.step singleRowValuesPass leftPlan).eval localDb ==
    leftPlan.eval localDb
-- The shared constant table root is preserved exactly (duplicate root `0` repeated).
#guard (rightExpected.eval localDb).length == 3
#guard (rightExpected.eval localDb)[1]! == [[.num 9, .num 999]]
-- Root order and repetition are preserved by the pass.
#guard (MultiRoot.step singleRowValuesPass rightPlan).roots == [0, 3, 0]
#guard (MultiRoot.step singleRowValuesPass leftPlan).roots == [0, 3, 0]

/-! ## Near-miss plans keep their exact behaviour under the optimizer -/

#guard Id.run do
  let some r := opt.optimize (request twoRowPlan .exact true) | return false
  return r.plan == twoRowPlan &&
    r.execute localDb == twoRowPlan.eval localDb &&
    (r.execute localDb).length == 1

#guard Id.run do
  let some r := opt.optimize (request semiPlan .exact true) | return false
  return r.plan == semiPlan && r.execute localDb == semiPlan.eval localDb

#guard Id.run do
  let some r := opt.optimize (request zeroRowPlan .exact true) | return false
  return r.plan == zeroRowPlan && r.execute localDb == zeroRowPlan.eval localDb

/-- The empty-relation constant operand produces no output rows in either plan. -/
#guard zeroRowPlan.eval localDb == [[]]
#guard (MultiRoot.step singleRowValuesPass zeroRowPlan).eval localDb == [[]]

/-- Two-row constant operand: the un-inlined plan retains bag multiplicity. -/
#guard twoRowPlan.eval localDb == [[[9, 1, 9, 999], [9, 1, 9, 999], [9, 1, 9, 999],
                                    [9, 1, 7, 3], [9, 1, 9, 999], [9, 1, 9, 999],
                                    [9, 1, 9, 999], [9, 1, 9, 999]]]

/-- Semi join over a single-row constant restricts without duplicating left rows. -/
#guard semiPlan.eval localDb == [[[9, 1], [9, 1]]]

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"join.const-table", ``singleRowValuesExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Single-row constant .values operand of an inner join inlined into filter over
    projection for both operand sides, with repeated roots, a shared constant-table
    consumer, NULL and duplicate rows; near misses (two-row constant, zero-row
    constant, semi join) left unchanged by the same registered rule"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinConstTable
