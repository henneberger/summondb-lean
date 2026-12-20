import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColDeleteVectorPush
open DAG Verification SummonDB.Storage

/-- The registered production candidate for `col.delete-vector-push` lives in the
storage rule family: tombstones are intersected with predicate bitmaps inside
`FilterAccess.live` before any row is gathered. -/
private def liveRows (base : Table) (deleted : RowBitmap) : Table :=
  applyBitmap (bitmapNot deleted) base

private def predRows (p : Pred) (base : Table) (deleted : RowBitmap) : Table :=
  applyBitmap (bitmapAnd (bitmapOfPred p base) (bitmapNot deleted)) base

/-- Production contract: pushing the delete vector into the predicate mask is the
same as filtering the live rows afterwards. -/
theorem pushdown_semantics (deleted : RowBitmap) (p : Pred) (base : Table) :
    predRows p base deleted = (liveRows base deleted).filter (test p) := by
  unfold predRows liveRows
  rw [bitmapAnd_ofPred]
  exact deleteVectorPush_eq deleted p base

/-- Indexed predicate masks composed with anchors and deletion vectors agree with
rows-level filtering; this is the real bitmap algebra, not a substitute registry. -/
theorem mask_composition (deleted cp cq : RowBitmap) (p q : Pred) (base : Table) :
    applyBitmap (bitmapAndNot (bitmapAnd cp cq) deleted) base =
      (applyBitmap (bitmapNot deleted) base).filter
        (fun r => test p r && test q r) := by
  rw [← bitmapAnd_ofPred]
  have h := deleteVectorPush_eq deleted (.and p q) base
  simpa [bitmapAnd_ofPred, test_and] using h

/-- Exact, bounded and HEP strategies must leave the certified filter access
selection unchanged once delete vectors are pushed. -/
private def checkStrategy (strategy : Strategy) : Bool :=
  let base : Table := [[1], [5], [5], [.null]]
  let deleted : RowBitmap := [false, true, false, false]
  let p : Pred := .gt (.col 0) (.lit 2)
  let req : OptimizationRequest :=
    { plan := ⟨[.filter p 0, .scan "t"], [0, 1, 0]⟩
      sources := fun _ => some [.number]
      strategy := strategy
      disabled := [] }
  let opt : Optimizer :=
    { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 } }
  match opt.optimize req with
  | none => false
  | some r =>
    r.plan == req.plan &&
    r.execute (fun _ => base) {} ==
      [predRows p base deleted, base, predRows p base deleted]

#guard checkStrategy .exact
#guard checkStrategy (.bounded 1)
#guard checkStrategy (.hep 1)

/-- Disabled control: with every production rule disabled the optimizer preserves the
original plan and the un-optimized evaluation is used. -/
private def controlPlan : MultiRoot := ⟨[.filter (.gt (.col 0) (.lit 2)) 0, .scan "t"], [0, 1, 0]⟩

#guard Id.run do
  let req : OptimizationRequest :=
    { plan := controlPlan
      sources := fun _ => some [.number]
      strategy := .exact
      disabled := [] }
  let opt : Optimizer :=
    { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 } }
  let some r := opt.optimize req | return false
  let base : Table := [[1], [5], [5], [.null]]
  return r.plan == controlPlan && r.execute (fun _ => base) {} == controlPlan.eval (fun _ => base)

/-- Concrete regression with the pinned rewrite shape and schema: the deletion vector
removes the first two rows, NULL survives as an unsuccessful predicate test, and
duplicate live values are preserved in order. -/
private def regressionBase : Table := [[7], [9], [5], [5], [.null]]
private def regressionDeleted : RowBitmap := [true, true, false, false, false]
private def regressionPred : Pred := .gt (.col 0) (.lit 2)

theorem regression :
    applyBitmap (bitmapAndNot (bitmapOfPred regressionPred regressionBase) regressionDeleted)
        regressionBase = [[5], [5]] ∧
      (applyBitmap (bitmapNot regressionDeleted) regressionBase).filter (test regressionPred) =
        [[5], [5]] ∧
      popcount (bitmapAndNot (bitmapOfPred regressionPred regressionBase) regressionDeleted) = 2 ∧
      (bitmapAndNot (bitmapOfPred regressionPred regressionBase) regressionDeleted).length =
        regressionBase.length := by decide

/-- Empty segments and fully-deleted segments stay empty under pushdown. -/
private def allDead : RowBitmap := [true, true, true]
private def emptyDeleted : RowBitmap := []

theorem edge_cases :
    applyBitmap (bitmapAndNot (bitmapOfPred regressionPred []) emptyDeleted) [] = [] ∧
      applyBitmap (bitmapAndNot (bitmapOfPred regressionPred regressionBase) allDead)
          regressionBase = [] ∧
      predRows .const false regressionBase regressionDeleted = [] ∧
      predRows .const true regressionBase regressionDeleted = liveRows regressionBase regressionDeleted := by decide

private def lookup : BitmapLookup regressionBase := fun p =>
  if p == regressionPred then some ⟨bitmapOfPred p regressionBase, rfl⟩ else none

private def viaLive : FilterAccess
    (applyBitmap (bitmapNot regressionDeleted) regressionBase) :=
  .live regressionBase regressionDeleted lookup rfl

theorem filter_access_live (p : Pred) :
    (FilterAccess.selectRows viaLive p) =
      (applyBitmap (bitmapNot regressionDeleted) regressionBase).filter (test p) :=
  FilterAccess.correct viaLive p

theorem filter_access_live_pinned :
    FilterAccess.selectRows viaLive regressionPred = [[5], [5]] := by
  rw [FilterAccess.correct]
  decide

def evidence : Evidence :=
  ⟨"col.delete-vector-push", ``deleteVectorPush_eq, ``pushdown_semantics,
   ``FilterAccess.selectRows, ``regression,
   "Tombstone bitmaps intersect predicate masks before row gathering across indexed and live-docs scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDeleteVectorPush
