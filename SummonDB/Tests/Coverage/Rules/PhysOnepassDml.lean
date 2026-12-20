import SummonDB.Verification.Coverage
import SummonDB.Optimizer

/-!
# `phys.onepass-dml` — executable contract on the closest real production primitive

-- GAP: no production feature implements this topic.

   The topic describes eliminating the rowid-buffering ("Halloween problem") pass for
   `DELETE` / `UPDATE` by proving the scan cannot self-interfere. Production ships **no**
   such rule or analyzer: no registered id `phys.onepass-dml` exists (proven statically
   below for `.tableModify`), there is no `RowSet` / rowid-buffering stage to remove, and
   `.tableModify` is applied eagerly by `Modification.run` inside `Node.exec` from the
   *unmodified* `db` table. So the two-pass vs. single-pass distinction the topic
   optimizes does not exist in this engine, and per the task's fallback instruction the
   scope is not claimed as covered — no `Evidence` is emitted.

   This module therefore tests the **closest real production primitive** instead: the
   DML operator itself (`DAG.Modification.run` via `Node.tableModify`, the actual
   production behavior of `DELETE` and `UPDATE`), with no rewrite invented. It pins the
   production contract with explicit expected tables, boundary inputs (`NULL`,
   duplicates, empty data, out-of-schema assignment), and one specific theorem of the
   production DML semantics.

## What the production DML contract is

* `DELETE` is a **bag** difference: one occurrence is removed per matching input row, so
  duplicates of an untouched value survive and a row listed twice is deleted twice.
* `UPDATE` rewrites *every* occurrence of a matching row value (`updateRows` matches by
  row value, not by row identity). There is no primary-key identity in the engine, so a
  single-row input can never narrow the mutation to one physical row — exactly the
  precondition the topic would need and this engine cannot establish.
* The modifying subtree is scanned once against the snapshot `db name`; the mutated
  table is not fed back into `db`, so the Halloween problem cannot arise and repeated
  evaluation is stable.
* Rows that do not match are preserved verbatim; `NULL` cells match by value equality.
-/

namespace SummonDB.Tests.Coverage.PhysOnepassDml
open DAG Verification

/-! ## Production schema and data fixtures -/

/-- Source schema of `orders`: a single number column. -/
private def orderSchema : Schema := [.number]

/-- `orders` is the only relation; `.values` schemas are carried by the node itself. -/
private def sources : Schemas := fun name => if name == "orders" then some orderSchema else none

/-- Duplicate rows, a NULL, and rows that survive untouched. -/
private def stock : Table := [[1], [2], [2], [.null], [4]]

/-- The conforming database. `"orders"` is the table DML mutates. -/
private def data : DB := fun name => if name == "orders" then stock else []

/-- Values injected by the modifying subtree. -/
private def matchingRows : Table := [[2], [2], [4]]

/-- The predicate used by the narrow `UPDATE`: `col 0 = 2`. -/
private def twoish : Pred := .eq (.col 0) (.lit 2)

/-- The assignment used by the narrow `UPDATE`: `col 0 + 10`. -/
private def bump : Expr := .add (.col 0) (.lit 10)

/-! ## Explicit expected tables (written independently of the engine) -/

/-- Bag-difference delete: `2` is removed twice (once per input row), `4` once,
`1` and `NULL` survive. -/
private def expectedDelete : Table := [[1], [.null]]

/-- Every occurrence of a matching value is rewritten: both `2`s become `2 + 10`,
and `4` is untouched because the predicate tests `col 0 = 2`. -/
private def expectedUpdate : Table := [[1], [12], [12], [.null], [4]]

/-- Deleting nothing leaves the table intact. -/
private def expectedEmptyInput : Table := stock

/-- `UPDATE ... SET c = 9` with an always-true condition rewrites every row. -/
private def expectedOverwriteAll : Table := [[9], [9], [9], [9], [9]]

/-- An `UPDATE` whose assignment reads column index 7 of a one-column row yields `NULL`,
which the declared schema still accepts. -/
private def offSchemaAssign : Expr := .col 7

private def expectedOffSchema : Table := [[.null], [.null], [.null], [.null], [.null]]

/-- Single-row delete input: only one occurrence of the duplicate goes away. -/
private def expectedShortCircuit : Table := [[1], [2], [.null], [4]]

/-! ## Production evaluation: the DML operator through `Node.exec` -/

private def deletePlan : Graph :=
  [.tableModify "orders" .delete 0,
   .values orderSchema matchingRows]

private def shortCircuitPlan : Graph :=
  [.tableModify "orders" .delete 0,
   .values orderSchema [[2]]]

private def filterUpdatePlan : Graph :=
  [.tableModify "orders" (.update twoish [bump]) 0,
   .values orderSchema [[2], [2], [4]]]

private def noopDeletePlan : Graph :=
  [.tableModify "orders" .delete 0,
   .values orderSchema []]

private def insertPlan : Graph :=
  [.tableModify "orders" .insert 0,
   .values orderSchema [[7]]]

private def overwriteAllPlan : Graph :=
  [.tableModify "orders" (.update (.const true) [.lit 9]) 0,
   .scan "orders"]

private def offSchemaPlan : Graph :=
  [.tableModify "orders" (.update (.const true) [offSchemaAssign]) 0,
   .scan "orders"]

/-! ### Positive and negative boundary guards -/

-- Positive: duplicate matching rows delete one occurrence each.
#guard eval data deletePlan == expectedDelete

-- Boundary: a single-row input still deletes only one occurrence of the duplicate.
#guard eval data shortCircuitPlan == expectedShortCircuit

-- Positive: value-level matching rewrites every duplicate copy.
#guard eval data filterUpdatePlan == expectedUpdate

-- Boundary: empty modify input is a no-op, not a wipe.
#guard eval data noopDeletePlan == expectedEmptyInput

-- Boundary: `INSERT` appends rather than replacing the table.
#guard eval data insertPlan == stock ++ [[7]]

-- Positive: an always-true condition rewrites every row, NULL included.
#guard eval data overwriteAllPlan == expectedOverwriteAll

-- Boundary: assignments are applied by column index against the row schema.
#guard eval data offSchemaPlan == expectedOffSchema

-- Negative control: the delete is a bag difference, so the untouched `4` cannot vanish.
#guard (eval data deletePlan == [[1], [4]]) == false

-- Negative control: a "unique key point match" reading is wrong — both `2`s are
-- rewritten, so no single-row mutation semantics is available here.
#guard (eval data filterUpdatePlan == [[1], [12], [2], [.null], [4]]) == false

-- Negative control: DML does not feed the mutated table back into `db`; the same plan
-- evaluated again on the same `db` must agree (no accumulated effect).
#guard eval data deletePlan == expectedDelete && eval data filterUpdatePlan == expectedUpdate

-- Negative control: the source relation itself is unchanged by evaluation.
#guard data "orders" == stock

/-! ## Schema conformance at each root is preserved by DML -/

#guard (MultiRoot.single deletePlan).validate sources == some [orderSchema]

#guard (MultiRoot.single filterUpdatePlan).validate sources == some [orderSchema]

#guard (MultiRoot.single overwriteAllPlan).validate sources == some [orderSchema]

#guard (MultiRoot.single offSchemaPlan).validate sources == some [orderSchema]

-- Boundary: a repeated root keeps root order and multiplicity.
private def dmlRoots : MultiRoot := ⟨deletePlan, [0, 0]⟩

#guard dmlRoots.validate sources == some [orderSchema, orderSchema]

#guard dmlRoots.eval data == [expectedDelete, expectedDelete]

/-! ## Rule-space boundary: the closest real physical surface -/

private def rules := standardRegistry.rules.filter (·.id == "phys.shuffle-union-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := MultiRoot.single deletePlan, sources, strategy,
    disabled := if enabled then [] else ["phys.shuffle-union-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- No registered standard rule accepts a `tableModify` node, so no rule can ever offer a
DML rewrite: the topic's optimization surface is empty in production. -/
theorem no_registered_rule_accepts_tableModify :
    (standardRegistry.rules.filter (fun r => r.accepts (.tableModify "orders" .delete 0))).length
      = 0 := by decide

private def registeredPhysicalRuleFires : Bool :=
  standardRegistry.rules.any fun r =>
    r.id == "phys.shuffle-union-pushdown" && r.accepts (.union true 0 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The registry is not vacuous: a real registered physical rule still fires on its own
node kind, so the zero above is a genuine negative for `.tableModify`. -/
theorem registered_physical_rule_exists :
    registeredPhysicalRuleFires = true ∧
    "phys.shuffle-union-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Independent regression pinning the concrete production outcomes and the DML
operator contract, with explicit expected tables at every root. -/
theorem dml_regression :
    eval data deletePlan = [[1], [.null]] ∧
    Modification.delete.run stock [] = [[1], [2], [2], [.null], [4]] ∧
    Modification.delete.run stock [[2], [2], [4]] = [[1], [.null]] ∧
    Modification.insert.run stock [[7]] = [[1], [2], [2], [.null], [4], [7]] ∧
    (Modification.update twoish [bump]).run stock matchingRows =
      [[1], [.null], [12], [12], [4]] ∧
    dmlRoots.eval data = [[[1], [.null]], [[1], [.null]]] ∧
    (MultiRoot.single deletePlan).validate sources = some [[.number]] ∧
    (MultiRoot.single filterUpdatePlan).validate sources = some [[.number]] := by decide

/-! ## `Optimizer.optimize` never reshapes a DML plan and keeps baseline cost -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == MultiRoot.single deletePlan &&
    r.cost == opt.objective (MultiRoot.single deletePlan) &&
    r.execute data == [expectedDelete] &&
    r.plan.validate sources == some [orderSchema] &&
    r.plan.roots == [0]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Negative control: the optimizer must not report a strictly cheaper plan than the
-- baseline for a DML plan it cannot rewrite.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return !(r.cost < opt.objective (MultiRoot.single deletePlan))

/-! ## All-database semantics and typed execution -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The DML operator contract holds for every input table, and the optimizer result is
sound for every database and every execution backend. -/
theorem onepass_dml_sound :
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (MultiRoot.single deletePlan).validate (request strategy true).sources ∧
      r.execute db backend = (MultiRoot.single deletePlan).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    (∀ (input : Table) (db : DB),
      (Modification.delete.run (db "orders") input).length ≤ (db "orders").length) := by
  refine ⟨?_, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro input db
    exact matchBag_length_le_false (db "orders") input

end SummonDB.Tests.Coverage.PhysOnepassDml
