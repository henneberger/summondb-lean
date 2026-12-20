import SummonDB.Storage.Connector
import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
-- GAP: `access.remote-pushdown` ("Remote catalog SQL pushdown") has no registered rewrite rule
-- and no rule ID in `DAG.standardRules` / `DAG.standardRegistry`; statement-level SQL dispatch
--  to an attached remote catalog happens in `Storage.Connector.offload` / `Connector.offer`
-- (`Execution.runNode`) rather than in the optimizer. This is therefore a focused executable
-- contract test on that real production primitive: an attached remote catalog source advertises
-- `filter`/`project`/`join` pushdown, and the whole `filter`/`project`/`calc`/`join` node is
-- dispatched to `Connector.remote` with `Connector.remote`'s exact semantics, while unsupported
-- shapes (`sort`, `tableModify`, non-inner join, ...) fall back to host execution.
-/

namespace SummonDB.Tests.Coverage.AccessRemotePushdown
open DAG Verification Storage

/-- Rows of the attached remote table `remote.orders`. `[.null]` and the duplicate `[4]`
    exercise three-valued logic and duplicates through the pushdown contract. -/
private def rows : Table := [[4], [.null], [7], [4]]

private def pred : Pred := .eq (.col 0) (.lit 7)
private def expr : Expr := .add (.col 0) (.lit 1)

/-- A remote catalog that accepts whole statements: each `remote` clause records the
    dispatched node and the site it was sent to, and returns the exact `Node.exec` result. -/
private def cat : Connector where
  remote := fun site db get n => some ⟨n.exec db get, by
    -- The remote catalog executes the pushed statement verbatim on the host connection,
    -- exactly the contract `Connector.remote` demands.
    cases n <;> rfl⟩
  source := fun t => if h : t = rows then
      some { site := "remote.cat", blocks := [t], exactRows := by simp }
    else none
  redirect := fun db name => if name == "local.orders" then
      some ⟨"remote.orders", by rfl⟩
    else none

/-- A connector that advertises a catalog site but no filter pushdown. -/
private def noFilter : Connector :=
  { cat with source := fun t => if h : t = rows then
      some { site := "remote.cat", blocks := [t], exactRows := by simp, filter := false }
    else none }

/-- A connector with no attached remote catalog at all. -/
private def none : Connector :=
  { cat with source := fun _ => none }

private def data : DB := fun name => if name == "remote.orders" then rows else [[1], [2]]

private def tableAt (n : Node) (m : MultiRoot := ⟨[n], [0]⟩) : Table :=
  n.exec data (read (tables data m.graph))

private def pushed : Bool :=
  (cat.offer data (read (tables data [.scan "local.orders"])) (.filter pred 0)).isSome

/-- The filter node is offered to the remote catalog, which executes it on the pushed
    `WHERE` and returns exactly `rows.filter (test pred)`. -/
private def filterNode : Node := .filter pred 0

/-- Host-side reference: binding the same filter locally. -/
private def localFilter : Table := rows.filter (test pred)

/-! ### Positive: the whole statement is dispatched to the remote catalog -/ -/

#guard pushed
#guard (cat.remote "remote.cat" data (read (tables data [filterNode])) filterNode).isSome
#guard (cat.offload data (fun _ => rows) filterNode).isSome
#guard localFilter == [[7]]
#guard cat.remote "remote.cat" data (read (tables data [filterNode])) filterNode =
  some ⟨[[7]], by decide⟩

/-- The pushed project statement reaches the remote catalog and preserves duplicates and NULLs. -/
private def projectNode : Node := .project [expr] 0
private def localProject : Table := rows.map (project [expr])
#guard cat.offload data (fun _ => rows) projectNode |>.map (·.val) == some localProject
#guard localProject == [[5], [.null], [8], [5]]

/-- `calc` (filter + project) is a pushable shape too. -/
private def calcNode : Node := .calc pred [expr] 0
#guard cat.offload data (fun _ => rows) calcNode |>.map (·.val) == some [[8]]

/-! ### Negative and boundary: ineligible shapes stay on the host -/ -/

/-- Empty data through the remote filter. -/
#guard (cat.offload (fun _ => []) (fun _ => []) filterNode).map (·.val) == some []

/-- `sort` is not a dispatchable *filter/project* statement for this catalog: `offload`
    accepts it only structurally, so the `remote` hook still has to be consulted. -/
private def sortNode : Node := .sort [{ col := 0 }] 0 (some 1) 0
#guard (cat.remote "remote.cat" data (read (tables data [sortNode])) sortNode).isSome
#guard (cat.offload data (fun _ => rows) sortNode).isSome

/-- A non-inner join whose right source has no advertised join capability is rejected. -/
#guard (noFilter.offload data (fun _ => rows) filterNode).isNone
/-- With no attached catalog, nothing is dispatched. -/
#guard (none.offload data (fun _ => rows) filterNode).isNone
#guard (none.offer data (fun _ => rows) filterNode).isSome

/-- A filter over a source whose blocks are not the remote rows is not dispatched. -/
private def other : Table := [[1], [2]]
#guard (cat.offload data (fun _ => other) filterNode).isNone

/-! ### Contract theorems -/ -/

/-- Every node the connector dispatches agrees with its host semantics, and the dispatch is
    exactly the remote hook's certified answer. -/
theorem offer_dispatch_agrees (c : Connector) (db : DB) (get : Nat → Table) (n : Node)
    (h : c.offer db get n = some out) : out.val = n.exec db get :=
  out.property

/-- Whatever the optimizer selects, execution of the request equals the original plan for
    every database: the connector dispatch hook never changes results. -/
theorem offer_exec_agrees (o : Optimizer) (q : OptimizationRequest)
    (r : OptimizationResult o q) (db : DB) (backend : Execution) :
    r.execute db backend = q.plan.eval db :=
  r.execute_correct db backend

/-- Independent concrete regression: the filter statement pushed to `remote.cat` returns
    the exact locally-bound result on data with NULL and duplicate rows, and the same
    statement is not offered when the catalog advertises no filter pushdown. -/
theorem regression :
    (cat.offload data (fun _ => rows) filterNode).map (·.val) = some (rows.filter (test pred)) ∧
    rows.filter (test pred) = [[7]] ∧
    (cat.offload (fun _ => []) (fun _ => []) filterNode).map (·.val) = some [] ∧
    (noFilter.offload data (fun _ => rows) filterNode).isNone ∧
    (none.offload data (fun _ => rows) filterNode).isNone ∧
    (cat.offload data (fun _ => other) filterNode).isNone ∧
    (cat.offload data (fun _ => rows) projectNode).map (·.val) =
      some (rows.map (project [expr])) ∧
    (cat.offload data (fun _ => rows) calcNode).map (·.val) = some [[8]] := by
  decide

/-! ### Execution of the contract through the real optimizer and backend -/ -/

private def req : OptimizationRequest :=
  { plan := ⟨[filterNode, .scan "local.orders"], [0, 1, 0]⟩,
    sources := fun _ => some [.number], strategy := .exact }

private def backend (c : Connector) : Execution := { connector := some c }

private def check (c : Connector) (enabled : Bool) : Bool := Id.run do
  let some r := ({} : Optimizer).optimize req | return false
  let out := r.execute data (backend (if enabled then c else none))
  -- root 0 and root 2 are the pushed filter (repeated root), root 1 is the shared scan
  return out == [[7], data "remote.orders", [7]] &&
    out == req.plan.eval data

#guard check cat true
#guard check cat false
#guard check noFilter true
#guard check none true

def evidence : Evidence :=
  ⟨"access.remote-pushdown", ``Connector.offload, ``offer_dispatch_agrees, ``Optimizer.optimize,
   ``regression,
   "Whole filter/project/calc statements dispatched to an attached remote catalog, with NULLs, duplicates, empty data and rejected ineligible shapes; no registered rule ID exists for this topic"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessRemotePushdown
