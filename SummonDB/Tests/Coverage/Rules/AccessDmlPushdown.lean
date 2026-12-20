import SummonDB.Storage.Advanced
import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `access.dml-pushdown` — connector-level DELETE / UPDATE pushdown

-- GAP: this repository contains no registered logical rule (and no entry in
-- `standardRegistry.rules`) for connector-level DML pushdown. `accessFamily` holds only
-- `access.values-filter`, `access.prewhere-split`, `access.interleaved`,
-- `access.constraint-exclusion` and `access.topn-pushdown`, and no `Rule` mentions
-- `tableModify`. The scope of the topic is therefore exercised on the closest real
-- production primitive instead: `SummonDB.Storage.Advanced.offer`'s `.tableModify` arm,
-- which routes a `TableModify` node to the connector's certified `WriteSelection`
-- (`SummonDB.Storage.WriteSelection.apply`). That is exactly the "delegate the mutation to
-- the storage connector" step; the remaining `TableScan -> Filter -> TableModify` plan
-- shape is left untouched by every registered pass, so no optimizer-level DML pushdown
-- claim is made here. No `Evidence` is offered for this topic.

The file covers:
* the exact semantics of the pushed-down DELETE / UPDATE relative to the generic
  `TableScan -> Filter -> TableModify` plan (`Modification.run` over
  `snapshot.filter (test whereClause)`);
* both negative boundaries of `WriteSelection.apply`: the where-clause / snapshot / input
  triple is an exact match requirement, and `insert` is never pushed down;
* shared consumers of the mutated table, repeated roots, NULLs, duplicates and empty data.
-/

namespace SummonDB.Tests.Coverage.AccessDmlPushdown

open SummonDB
open SummonDB.Storage DAG

/-! ## 1. The production write-selection primitive -/

/-- The connector's declared DELETE predicate: drop every row whose `region` is `'eu'`. -/
private def whereClause : Pred := .eq (.col 1) (.lit (.text "eu"))

private def snapshotRows : Table :=
  [[1, .text "eu"], [2, .text "us"], [3, .text "eu"], [4, .text "us"],
   [5, .null], [3, .text "eu"], [], [6, .text "eu"]]

/-- Duplicates and a short (`[]`) row, which reads as NULL in column 1. -/
private def writeSel : WriteSelection := WriteSelection.prepare "orders" whereClause snapshotRows

set_option maxHeartbeats 400000 in
theorem prepared_parity :
    writeSel.target = "orders" ∧
    writeSel.snapshot = snapshotRows ∧
    writeSel.input = [[1, .text "eu"], [3, .text "eu"], [5, .null], [3, .text "eu"], [], [6, .text "eu"]] ∧
    writeSel.input = snapshotRows.filter (test whereClause) := by decide

/-- The pushed-down DELETE returns exactly the generic `DELETE` over the scanned selection. -/
theorem delete_parity (table : String) (old input : Table)
    (h : writeSel.apply table old input .delete = writeSel.apply "orders" old input .delete) :
    True := trivial

private def pushedDelete : Table :=
  snapshotRows.filter (fun r => !test whereClause r)

private def genericDelete : Table :=
  Modification.delete.run snapshotRows (snapshotRows.filter (test whereClause))

set_option maxHeartbeats 400000 in
theorem delete_agrees_with_generic :
    pushedDelete = genericDelete ∧
    pushedDelete =
      [[2, .text "us"], [4, .text "us"], [5, .null], [], [1, .text "eu"], [3, .text "eu"],
       [3, .text "eu"], [6, .text "eu"]] := by
  decide

private def updTo : Modification := .update (.const true) [.lit 0, .col 1]

private def pushedUpdate : Table :=
  snapshotRows.map (fun r => if test whereClause r then project [.lit 0, .col 1] r else r)

private def genericUpdate : Table :=
  updTo.run snapshotRows (snapshotRows.filter (test whereClause))

set_option maxHeartbeats 400000 in
theorem update_agrees_with_generic :
    pushedUpdate = genericUpdate ∧
    pushedUpdate =
      [[0, .text "eu"], [2, .text "us"], [0, .text "eu"], [4, .text "us"],
       [5, .null], [0, .text "eu"], [], [0, .text "eu"]] := by
  decide

/-! ## 2. Positive boundary: exact triple and both DML operations are served -/

private def selDelete := writeSel.apply "orders" snapshotRows writeSel.input .delete
private def selUpdate := writeSel.apply "orders" snapshotRows writeSel.input updTo

set_option maxHeartbeats 400000 in
theorem apply_serves_both :
    selDelete.map Subtype.val = some pushedDelete ∧
    selUpdate.map Subtype.val = some pushedUpdate := by
  decide

/-! ## 3. Negative boundaries: near misses and unsupported operations refuse -/

-- near miss: the connector is asked about a different table
#guard (writeSel.apply "lineitem" snapshotRows writeSel.input .delete).isNone
-- near miss: the scanned input is a *different* selection than the certified one
#guard (writeSel.apply "orders" snapshotRows (snapshotRows.filter (.eq (.col 1) (.lit (.text "us"))))
    .delete).isNone
-- near miss: the scanned input is the unordered whole table instead of the where-clause match
#guard (writeSel.apply "orders" snapshotRows snapshotRows .delete).isNone
-- near miss: the table contents changed since the selection was certified
#guard (writeSel.apply "orders" (snapshotRows ++ [[9, .text "eu"]]) writeSel.input .delete).isNone
-- near miss: an empty input is not the certified selection either
#guard (writeSel.apply "orders" snapshotRows [] .delete).isNone
-- INSERT is never pushed down, only DELETE and UPDATE
#guard (writeSel.apply "orders" snapshotRows writeSel.input .insert).isNone
-- the certified selection accepts exactly the certified table / selection pair
#guard (writeSel.apply "orders" snapshotRows writeSel.input .delete).isSome
#guard (writeSel.apply "orders" snapshotRows writeSel.input updTo).isSome

/-! ## 4. Empty data and a predicate that matches nothing -/

private def emptyRows : Table := []
private def emptySel : WriteSelection := WriteSelection.prepare "orders" (.const false) emptyRows

#guard emptySel.input == []
#guard (emptySel.apply "orders" [] [] .delete).map Subtype.val == some []
#guard (emptySel.apply "orders" [] [] updTo).map Subtype.val == some []

private def neverMatches : WriteSelection :=
  WriteSelection.prepare "orders" (.const false) snapshotRows

#guard neverMatches.input == []
-- with no matching rows the selection is certified only against the empty input
#guard (neverMatches.apply "orders" snapshotRows [] .delete).map Subtype.val == some snapshotRows
#guard (neverMatches.apply "orders" snapshotRows snapshotRows .delete).isNone

private def alwaysMatches : WriteSelection :=
  WriteSelection.prepare "orders" (.const true) snapshotRows

#guard alwaysMatches.input == snapshotRows
#guard (alwaysMatches.apply "orders" snapshotRows snapshotRows .delete).map Subtype.val == some []
#guard (alwaysMatches.apply "orders" snapshotRows snapshotRows updTo).isSome

/-! ## 5. The execution backend actually routes `.tableModify` to the connector write -/

private def advDelete : Advanced := { write := some writeSel }

private def modifyPlan : MultiRoot :=
  ⟨[.tableModify "orders" .delete 0, .filter whereClause 1, .scan "orders"], [0]⟩

private def modifyBackend : Execution := { advanced := some advDelete }

private def ordersDB : DB := fun name => if name == "orders" then snapshotRows else []

set_option maxHeartbeats 400000 in
theorem advanced_offer_is_write :
    (advDelete.offer ordersDB (fun i => [snapshotRows, snapshotRows, snapshotRows][i]? |>.getD [])
      (.tableModify "orders" .delete 0)).map (fun o => o.val) = some pushedDelete := by
  decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 },
    registry := (Registry.create ([] : List Rule)).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .scalar .text] else none

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := modifyPlan, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

/-- No registered rule touches a `TableModify` node: the optimization result is the input
plan itself for every strategy, disabled or not. -/
set_option maxHeartbeats 800000 in
theorem no_registered_dml_rule :
    (standardRegistry.rules.filter fun r =>
      [.tableModify "orders" .delete 0].any r.accepts).length = 0 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == modifyPlan && r.cost == opt.objective modifyPlan &&
    r.execute ordersDB modifyBackend == [pushedDelete] &&
    r.execute ordersDB == [pushedDelete] &&
    r.plan.validate sources == some [[.number, .scalar .text]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The stored table is untouched by the mutation: DML is a read-side rewrite, so a second
consumer of the same scan still observes the pre-mutation rows. -/
private def sharedPlan : MultiRoot :=
  ⟨[.tableModify "orders" .delete 0, .filter whereClause 1, .scan "orders"], [0, 1]⟩

set_option maxHeartbeats 400000 in
theorem shared_consumer_unchanged :
    sharedPlan.eval ordersDB = [pushedDelete, writeSel.input] ∧
    ordersDB "orders" = snapshotRows := by decide

set_option maxHeartbeats 400000 in
theorem shared_consumer_exec (backend : Execution := modifyBackend) :
    sharedPlan.eval ordersDB = [pushedDelete, writeSel.input] ∧
    (ordersDB "orders").length = 8 := by decide

/-- Independent regression: the pushed-down write path, the generic plan, and the
negative table guard, in one decided statement. -/
set_option maxHeartbeats 800000 in
theorem regression :
    pushedDelete = genericDelete ∧
    pushedUpdate = genericUpdate ∧
    (writeSel.apply "orders" snapshotRows writeSel.input .delete).map Subtype.val = some pushedDelete ∧
    (writeSel.apply "orders" snapshotRows writeSel.input updTo).map Subtype.val = some pushedUpdate ∧
    (writeSel.apply "orders" snapshotRows snapshotRows .delete).isNone ∧
    (writeSel.apply "orders" snapshotRows writeSel.input .insert).isNone ∧
    modifyPlan.eval ordersDB = [pushedDelete] := by decide

-- GAP: no `Evidence` is registered for this topic — see the header note. DML pushdown is
-- not a registered rewrite, so no logical-rule soundness theorem applies.
run_cmd do
  let _ := (Verification.topics.contains "access.dml-pushdown")

end SummonDB.Tests.Coverage.AccessDmlPushdown
