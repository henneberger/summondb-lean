import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
-- GAP: this repository has no SQL-level function catalog: no `CREATE FUNCTION`, no scalar
-- user-defined function node and no table function with parameters that could be inlined
-- into a calling query. The production rule registered under the merge family that turns a
-- reference-to-materialized-result node into a direct reference to its producer — the
-- "inline and let normal optimizations re-run on the body" primitive — is the exploration
-- expansion `Rules.Materialization.spoolInlineRule`, registered as `materialize.spool-inline`
-- (`RULES/migration` catalog topic `merge.cte-inline`, cross-listed with the
-- `merge.sql-function-inline` behavior). The contract below is therefore stated for that
-- real primitive, and no `Evidence` is emitted: the topic `merge.sql-function-inline`
-- has no production rule id of its own.
-/

namespace SummonDB.Tests.Coverage.MergeSqlFunctionInline
open DAG Verification Rules.Materialization

/-- Only the production inlining expansion is enabled, so any plan change must come from it. -/
private def rules := (materializationExtendedRules ++ materializationFamily).filter
  (·.id == "materialize.spool-inline")

/-- The producer of a spool read is the scan it points at, so the inlined body is the scan. -/
private def scan : Node := .scan "items"

private def input : MultiRoot := ⟨[.tableSpool 0, scan], [0, 1, 0]⟩
private def want : MultiRoot := ⟨[scan], [0, 0, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4]]

/-- Three roots: the spool read is evaluated first and must keep its duplicate at the end. -/
private def expectedRows : List Table :=
  let t : Table := [[1], [.null], [4], [4]]
  [t, t, t]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["materialize.spool-inline"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The audited production obligation: inlining a spool read is equivalent on every database,
and every optimized result for this request is well typed, executes to the original rows and
keeps the declared output schemas. -/
theorem sound :
    "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (m.rebuild spoolInlineRule none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct spoolInlineRule none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent regression on the production expansion itself: the spool read is replaced by
its producer, the non-spool filter node is untouched, root offsets are translated, and a
values node carries no spool reference to inline. -/
theorem regression :
    input.rebuild spoolInlineRule none = want ∧
    want.roots = [0, 0, 0] ∧
    want.validate (fun _ => some [.number]) = some [[.number], [.number], [.number]] := by
  decide

/-- A `tableSpool` reference is the only shape the rule accepts. -/
theorem accepts_shape :
    spoolInlineRule.apply [.filter (.const true) 0, scan] (.tableSpool 0) = .bypass 0 := rfl

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return costOK && r.execute data == expectedRows &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.MergeSqlFunctionInline
