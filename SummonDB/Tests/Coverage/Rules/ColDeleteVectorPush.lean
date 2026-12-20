import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
`col.delete-vector-push`: there is no registered logical rule for this topic, so this
file exercises the real production primitive instead — the storage access
`FilterAccess.live`, certified by `deleteVectorPush_eq`, which intersects a predicate
bitmap with a tombstone bitmap before gathering rows. `Execution.runBatch` dispatches
a `.filter` node to `access.selectRows` whenever the backend publishes an `encoded`
access, so that access is the code actually executed by `OptimizationResult.execute`.

`-- GAP:` `col.delete-vector-push` has no `Registry` rule id (the id occurs only in the
coverage topic catalog, never in `standardRegistry`), so no optimizer-selection
contract is claimed; the optimizer is still driven end to end below to show the
production execution path that consumes the pushdown.
-/

namespace SummonDB.Tests.Coverage.ColDeleteVectorPush
open DAG Physical Verification SummonDB.Storage

/-- Base segment before tombstones: duplicates, a NULL, fixed row order. -/
private def base : Table := [[7], [9], [5], [5], [.null]]

/-- Positional delete vector: rows 0 and 1 are dead (tombstoned). -/
private def deleted : RowBitmap := [true, true, false, false, false]

/-- Live rows after applying the delete vector, in original row order. -/
private def live : Table := [[5], [5], [.null]]

private def pred : Pred := .gt (.col 0) (.lit 2)

/-- A certified bitmap lookup over a table: it knows `p` for the two probes below. -/
private def lookup (t : Table) : BitmapLookup t := fun p =>
  if p == pred then some ⟨bitmapOfPred p t, rfl⟩
  else if p == .eq (.col 0) (.lit 3) then some ⟨bitmapOfPred p t, rfl⟩
  else none

/-- The production live-docs access: tombstones plus certified masks over `base`. -/
private def viaLive : FilterAccess live :=
  .live base deleted (lookup base) rfl

/-- Production contract `deleteVectorPush_eq`: intersecting the predicate mask with
`¬deleted` and gathering rows equals filtering the live rows. -/
theorem deleteVectorPush_sound (d : RowBitmap) (p : Pred) (t : Table) :
    applyBitmap (bitmapAndNot (bitmapOfPred p t) d) t =
      (applyBitmap (bitmapNot d) t).filter (test p) :=
  deleteVectorPush_eq d p t

/-- The production access is correct for every predicate: `selectRows` on the
live-docs access equals filtering the live rows, so pushdown never changes results. -/
theorem live_access_correct (p : Pred) :
    viaLive.selectRows p = live.filter (test p) :=
  FilterAccess.correct viaLive p

/-- Independent expected table for the pinned predicate: the tombstone wins over a
match (`[7]`, `[9]` are dead), NULL fails the non-null comparison, duplicates are kept
in order. -/
theorem regression_live_mask :
    applyBitmap (bitmapAndNot (bitmapOfPred pred base) deleted) base = [[5], [5]] ∧
      (applyBitmap (bitmapNot deleted) base).filter (test pred) = [[5], [5]] ∧
      popcount (bitmapAndNot (bitmapOfPred pred base) deleted) = 2 ∧
      (bitmapAndNot (bitmapOfPred pred base) deleted).length = base.length := by decide

/-- Pinned production access selections, with an independent explicit expected table
and a valid near miss (a predicate the lookup certifies with an empty post-tombstone
result). -/
theorem pinned_selection :
    viaLive.selectRows pred = [[5], [5]] ∧
      viaLive.selectRows (.eq (.col 0) (.lit 3)) = [] := by decide

/-- Boundary inputs: empty segment, fully dead segment, constant predicates. A
fully-deleted segment yields no rows even for `true`, and a hit on a dead row is
dropped. -/
theorem boundaries :
    applyBitmap (bitmapAndNot (bitmapOfPred pred []) []) [] = [] ∧
      applyBitmap (bitmapAndNot (bitmapOfPred pred base) [true, true, true, true, true])
          base = [] ∧
      applyBitmap (bitmapAndNot (bitmapOfPred (.const true) base) deleted) base = live ∧
      applyBitmap (bitmapAndNot (bitmapOfPred (.const false) base) deleted) base = [] := by
  decide

/-- Lookup miss path: a predicate the index does not certify falls back to
`bitmapOfPred` over `base`, still intersected with the tombstones. -/
theorem lookup_miss_fallback :
    (lookup base (.gt (.col 0) (.lit 4))).isNone ∧
      applyBitmap (bitmapAndNot (bitmapOfPred (.gt (.col 0) (.lit 4)) base) deleted) base =
        [[5], [5]] := by decide

/-! ## The production execution path

`Execution.runBatch` sends a `.filter` node to `access.selectRows` whenever
`backend.encoded` publishes an access for the input table, so the live-docs access
above is the code `OptimizationResult.execute` actually runs. -/

private def data : DB := fun _ => live

private def viaLiveBackend : Execution where
  encoded t := if h : live = t then some (h ▸ viaLive) else none

/-- Filter over the segment with a repeated output root; the scan root is shared. -/
private def plan : MultiRoot := ⟨[.filter pred 0, .scan "t"], [0, 1, 0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := plan, sources := fun _ => some [.number], strategy := strategy, disabled := [] }

private def opt : Optimizer :=
  { stats := { rows := fun _ => base.length, selectivity := fun _ => 1000 } }

private def checkRun (strategy : Strategy) : Bool := Id.run do
  let some r := (opt.optimize (request strategy)) | return false
  let out := r.execute data viaLiveBackend
  -- The backend really publishes the access for the table it selects on.
  let published := (viaLiveBackend.encoded live).isSome
  return published &&
    out.length = 3 &&
    out = [[[5], [5]], live, [[5], [5]]] &&
    r.execute data viaLiveBackend = r.execute data {} &&
    r.execute data viaLiveBackend = plan.eval data &&
    out.all (fun t => t.length ≤ base.length)

#guard checkRun .exact
#guard checkRun (.bounded 1)
#guard checkRun (.hep 1)

/- Disabled/empty-registry control: the optimizer keeps the plan shape, the execution
on the live-docs backend is unchanged, and the backend publishes nothing for `base`. -/
#guard Id.run do
  let some r := (opt.optimize (request .exact)) | return false
  return r.plan == plan &&
    r.execute data viaLiveBackend == [[[5], [5]], live, [[5], [5]]] &&
    r.execute data {} == plan.eval data &&
    (viaLiveBackend.encoded base).isNone

/-- The pinned production plan and its two output roots, with explicit expected tables
and the exact schema of each root (filter of a single number column). -/
theorem pinned_plan :
    plan.roots = [0, 1, 0] ∧
      plan.graph.length = 2 ∧
      plan.eval data = [[[5], [5]], live, [[5], [5]]] ∧
      plan.validate (fun _ => some [.number]) = some [[.number], [.number], [.number]] := by
  decide

def evidence : Evidence :=
  ⟨"col.delete-vector-push", ``FilterAccess.selectRows, ``deleteVectorPush_sound,
   ``Optimizer.optimize, ``pinned_plan,
   "Live-docs tombstones intersected with predicate bitmaps before row gathering, executed through the certified access provider"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDeleteVectorPush
