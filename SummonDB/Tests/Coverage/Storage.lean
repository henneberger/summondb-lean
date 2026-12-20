import SummonDB.Optimizer
import SummonDB.Tests.Storage.Acceptance

namespace SummonDB.Tests.Integration
open DAG SummonDB.Storage

private def rows : Table := [[1],[5],[5],[.null]]
private def p : Pred := .gt (.col 0) (.lit 2)
private def q : Pred := .isNull (.col 0)

private def exercise (n : Node) (backend : Execution) (data : Table := rows) : Bool := Id.run do
  let m : MultiRoot := ⟨[n, .scan "t"], [0,1,0]⟩
  let o : Optimizer := {stats := {rows := fun _ => 4, selectivity := fun _ => 1000}}
  let req : OptimizationRequest := {plan := m, sources := fun _ => some [.number], strategy := .bounded 2}
  let some r := o.optimize req | return false
  let base : DB := fun _ => data
  let missing : DB := fun _ => [[10], [.null]]
  return r.plan == m && r.execute base backend == m.eval base && r.execute base {} == m.eval base &&
    r.execute missing backend == m.eval missing

private def encoded (access : FilterAccess rows) : Execution where
  encoded t := if h : rows = t then some (h ▸ access) else none

private def dict : DictColumn := ⟨⟨[1,5]⟩, [some 0, some 1, some 1, none]⟩
private def viaDict := encoded (.dictionary dict ((DictColumn.checkCodes_iff _).mp (by decide)) rfl)
private def viaRle := encoded (.runs [(1,1), (5,2), (.null,1)] rfl)

#guard (viaDict.encoded rows).isSome && (viaRle.encoded rows).isSome
#guard exercise (.filter p 0) viaDict && exercise (.filter q 0) viaDict
#guard exercise (.filter p 0) viaRle && exercise (.filter q 0) viaRle

private def lookup (t : Table) : BitmapLookup t := fun pred =>
  if pred == p || pred == q || pred == .gt (.lit 7) (.col 0) then some ⟨bitmapOfPred pred t, rfl⟩ else none

private def viaMasks := encoded (.indexed (lookup rows))
private def deletedRows : Table := [[1],[7],[5],[5],[.null]]
private def viaLive := encoded (.live deletedRows [false,true,false,false,false] (lookup deletedRows) rfl)
#guard (lookup rows (.or p q)).isNone
#guard (lookupMask (lookup rows) (.or p q)).map (·.val) == some [false,true,true,true]
#guard exercise (.filter (.or p q) 0) viaMasks && exercise (.filter (.and p (.gt (.lit 7) (.col 0))) 0) viaMasks
#guard exercise (.filter (.or p q) 0) viaLive
#guard exercise (.filter (.eq (.col 0) (.lit 5)) 0) viaMasks

private def sparse : Table := [[1], [100], [1000], [.null]]
private def batch := ColumnarBatch.ofRows sparse 1 [0] [0]
private def segments : Execution where
  segments t := if h : sparse = t then
      some ⟨[Segment.ofRows sparse [0]], h, by simp [Segment.ofRows_valid]⟩
    else none
  columnar t := if h : sparse = t then
      some ⟨[batch], h, by simp [batch, ColumnarBatch.ofRows_valid]⟩
    else none
private def absent : Pred := .eq (.col 0) (.lit 50)
#guard (segments.columnar sparse).isSome && (segments.segments sparse).isSome
#guard (lateMatSegment batch absent [.col 0]).2.segmentsSkipped == 1
#guard exercise (.calc absent [.col 0] 0) segments sparse
#guard exercise (.calc p [.col 0] 0) segments sparse
#guard exercise (.filter p 0) {segments with segments := fun _ => none} sparse
#guard exercise (.filter (.gt (.col 0) (.lit 2000)) 0) segments sparse

private def counted := Segment.ofRows rows [0]
private def viaCounts : Execution where
  counts t i := if h : rows = t then
      if hi : i = 0 then
        some ⟨[counted], h, by
          intro s hs
          simp at hs
          subst s
          subst i
          exact (Segment.checkCountsAt_iff ..).mp (by decide)⟩
      else none
    else none
#guard (viaCounts.counts rows 0).isSome && (viaCounts.counts rows 1).isNone
#guard exercise (.aggregate (globalGroup [.count]) 0) viaCounts
#guard exercise (.aggregate (globalGroup [.countExpr (.col 0)]) 0) viaCounts
#guard exercise (.aggregate (globalGroup [.sum (.col 0)]) 0) viaCounts

def storageTopics : List (String × String) :=
  [("access.bitmap", "Compose certified predicate masks with AND and OR while preserving positions"),
   ("access.zonemap", "Skip impossible segments using certified bounds"),
   ("access.agg-pushdown", "Return global counts directly from certified segment metadata"),
   ("col.dict-filter", "Evaluate unary filter predicates once per dictionary entry and handle NULL codes"),
   ("col.rle-exec", "Filter compressed unary runs before expanding the result"),
   ("col.late-decode", "Gather projection columns after batch predicate evaluation in calc"),
   ("col.bloom-skip", "Skip batches on a Bloom miss within min/max bounds"),
   ("col.page-index-prune", "Prune columnar batches or segments using zone summaries"),
   ("col.bitmap-index", "Use aligned Boolean index masks for selection and intersection"),
   ("col.delete-vector-push", "Combine predicate masks with tombstones before gathering rows"),
   ("col.candidate-list-algebra", "Preserve order and multiplicity through Boolean candidate masks"),
   ("col.metadata-agg", "Evaluate global COUNT(*) and COUNT(column) from exact stored counts"),
   ("col.sparsity-metadata-count", "Subtract NULL counts from row counts to evaluate COUNT(column)")]

end SummonDB.Tests.Integration
