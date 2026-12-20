import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Storage.Acceptance

namespace SummonDB.Tests.Integration
open DAG SummonDB.Storage

private def rows : Table := [[1],[5],[5],[.null]]
private def p : Pred := .gt (.col 0) (.lit 2)
private def q : Pred := .isNull (.col 0)

private def exercise (n : Node) (backend : Execution) (data : Table := rows)
    (disabled : List String := []) (schema : Schema := [.number]) : Bool := Id.run do
  let m : MultiRoot := ⟨[n, .scan "t"], [0,1,0]⟩
  let o : Optimizer := {stats := {rows := fun _ => 4, selectivity := fun _ => 1000}}
  let req : OptimizationRequest := {plan := m, disabled, sources := fun _ => some schema, strategy := .bounded 2}
  let some r := o.optimize req | return false
  let base : DB := fun _ => data
  let missing : DB := fun _ => [List.replicate schema.length .null]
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

private def filteredCount : Grouping := {calls := [{fn := .count, filter := .or p q}]}
#guard (countFromIndex viaMasks.encoded filteredCount rows).map (·.val) == some [[3]]
#guard (countFromIndex viaDict.encoded filteredCount rows).map (·.val) == some [[3]]
#guard (countFromIndex viaRle.encoded filteredCount rows).map (·.val) == some [[3]]
#guard exercise (.aggregate filteredCount 0) viaMasks rows ["agg.filter-extract"]
#guard exercise (.aggregate filteredCount 0) viaDict rows ["agg.filter-extract"]
#guard exercise (.aggregate filteredCount 0) viaRle rows ["agg.filter-extract"]

private def five : Pred := .eq (.col 0) (.lit 5)
private def coldPage : PostingPage where
  rows := [[1]]
  index := ⟨#[[1]], rfl⟩
  hits pred :=
    if h : pred = five then some ⟨[], by rw [h]; rfl⟩ else none

private def hotPage : PostingPage where
  rows := [[5],[5],[.null]]
  index := ⟨#[[5],[5],[.null]], rfl⟩
  hits pred :=
    if h : pred = five then some ⟨[0,1], by rw [h]; rfl⟩ else none

private def noIndex : PostingPage :=
  {hotPage with
   hits := fun _ => none
   columnar := fun t =>
     if h : hotPage.rows = t then
       some ⟨[ColumnarBatch.ofRows hotPage.rows 1], h, by simp [ColumnarBatch.ofRows_valid]⟩
     else none}
#guard (noIndex.columnar hotPage.rows).isSome
private def viaPages := encoded (.postings [coldPage, hotPage] rfl)
private def viaMixed := encoded (.postings [coldPage, noIndex] rfl)
private def pointCount : Grouping := {calls := [{fn := .count, filter := five}]}
private def residual : Pred := .gt (.mul (.col 0) (.col 0)) (.lit 10)

#guard (coldPage.hits five).map (·.val) == some []
#guard (hotPage.hits five).map (·.val) == some [0,1]
#guard (noIndex.hits five).isNone && (hotPage.hits residual).isNone
#guard exercise (.filter five 0) viaPages && exercise (.filter five 0) viaMixed
#guard exercise (.filter (.and five residual) 0) viaPages rows ["scalar.normalize", "access.prewhere-split", "storage.prewhere-order"]
#guard exercise (.filter (.and residual five) 0) viaPages rows ["scalar.normalize", "access.prewhere-split", "storage.prewhere-order"]
#guard (countFromIndex viaPages.encoded pointCount rows).map (·.val) == some [[2]]
#guard exercise (.aggregate pointCount 0) viaPages rows ["agg.filter-extract"]
#guard exercise (.aggregate pointCount 0) viaMixed rows ["agg.filter-extract"]

private def keys : List SortKey := [{col := 0}]
private def sortedData : Table := [[1],[3],[3],[5]]
private def shuffledData : Table := [[3],[5],[1],[3]]
private def byOrder : Execution where
  ordered t ks :=
    if h : orderRows ks t = t then some (.clustered h)
    else
      let idx : RowIndex t := ⟨t.toArray, by simp⟩
      if h : idx.gather [2,0,3,1] = orderRows ks t then some (.secondary idx _ h)
      else none

#guard (byOrder.ordered sortedData keys).isSome
#guard (byOrder.ordered shuffledData keys).isSome
#guard (byOrder.ordered shuffledData [{col := 0, descending := true}]).isNone
#guard exercise (.sort keys 1 (some 2) 0) byOrder sortedData
#guard exercise (.sort keys 1 (some 2) 0) byOrder shuffledData
#guard exercise (.sort keys 0 none 0) byOrder shuffledData
#guard exercise (.sort [{col := 0, descending := true}] 1 (some 2) 0) byOrder shuffledData

#guard exercise (.calc (.gt (.mul (.col 0) (.col 0)) (.lit 10)) [.add (.col 0) (.lit 2)] 0)
    segments sparse
#guard exercise (.filter (.and (.isNull (.col 0)) p) 0)
    {segments with segments := fun _ => none} sparse ["scalar.normalize", "predicate.empty", "access.prewhere-split"]

open SummonDB.Tests.Storage.Columnar in
#guard checkWitness {id := "storage.prewhere-order", graph := prewhereWitness.graph,
                     roots := prewhereWitness.roots, sources := storageSources, db := storageDB}

private def pointBackend (t : Table) (cols : List Nat) : Execution where
  index data := if h : t = data then
    some ⟨Physical.EquiIndex.build cols t, by rw [← h]; exact Physical.EquiIndex.build_matches cols t⟩
    else none

private def pairData : Table := [[1,3],[5,3],[5,3],[.null,3],[5,1]]
private def pairPred : Pred := .and five (.eq (.col 1) (.lit 3))

#guard (pointProbe _ (Physical.EquiIndex.build_matches [0,1] pairData) pairPred).map (·.val) ==
    some [[5,3],[5,3]]
#guard (pointProbe _ (Physical.EquiIndex.build_matches [1,0] pairData) pairPred).isNone
#guard exercise (.filter five 0) (pointBackend rows [0])
#guard exercise (.filter pairPred 0) (pointBackend pairData [0,1]) pairData
  ["access.prewhere-split", "graph.anchor"] [.number, .number]
#guard exercise (.filter pairPred 0) (pointBackend pairData [1,0]) pairData
  ["access.prewhere-split", "graph.anchor"] [.number, .number]

private def partialIdx : PartialIndex rows :=
  ⟨residual, _, Physical.EquiIndex.build_matches [0] (rows.filter (test residual))⟩
#guard (partialIdx.probe (.and residual five)).map (·.val) == some [[5],[5]]
#guard (partialIdx.probe five).isNone
#guard exercise (.filter (.and residual five) 0) (encoded (.partialKey partialIdx)) rows
  ["scalar.normalize", "access.prewhere-split", "storage.prewhere-order"]
#guard exercise (.filter five 0) (encoded (.partialKey partialIdx))

private def partA : Partition :=
  ⟨Segment.ofRows [[1]] [0], Segment.ofRows_valid _ _,
   [Segment.ofRows [[1]] [0]], rfl, by simp [Segment.ofRows_valid], none⟩
private def partB : Partition :=
  ⟨Segment.ofRows [[5],[5],[.null]] [0], Segment.ofRows_valid _ _,
   [Segment.ofRows [[5],[5]] [0], Segment.ofRows [[.null]] [0]], rfl,
   by simp [Segment.ofRows_valid], none⟩
#guard decideSegment partA.summary p == .skip
#guard partB.groups.map (fun s => decideSegment s p) == [.acceptAll,.skip]
#guard exercise (.filter p 0) (encoded (.partitions [partA,partB] rfl))

private def sharedCond : Pred := .notDistinct (.col 0) (.col 1)
#guard (sharedJoin viaDict.encoded rows rows).map (·.val) ==
    some [[1,1],[5,5],[5,5],[5,5],[5,5],[.null,.null]]
#guard (sharedJoin viaRle.encoded rows rows).isNone
#guard exercise (.join .inner sharedCond 0 0) viaDict
#guard (dictGroup viaDict.encoded (byCode true) rows).map (·.val) == some [[1,1],[5,2],[.null,1]]
#guard (dictGroup viaDict.encoded (byCode false) rows).map (·.val) == some [[1],[5],[.null]]
#guard exercise (.aggregate (byCode true) 0) viaDict
#guard exercise (.aggregate (byCode false) 0) viaDict

private def prefixPart (a : Nat) : Partition :=
  let entries : Table := [[.num a,2],[.num a,3],[.num a,3]]
  {summary := Segment.ofRows entries [0]
   valid := Segment.ofRows_valid _ _
   groups := [Segment.ofRows entries [1]]
   grouped := rfl
   certified := by simp [Segment.ofRows_valid]
   suffixIndex := some ⟨_, Physical.EquiIndex.build_matches [1] entries⟩}

private def prefixes := [prefixPart 1, prefixPart 5]
private def prefixRows := prefixes.flatMap (·.summary.rows)
private def viaPrefix : Execution where
  encoded t := if h : prefixRows = t then some (.partitions prefixes h) else none
private def suffixEq : Pred := .eq (.col 1) (.lit 3)
private def composite : Pred :=
  .or (.and (.eq (.col 0) (.lit 1)) suffixEq)
      (.and five (.eq (.col 1) (.lit 2)))
#guard (prefixPart 1).probe suffixEq |>.isSome
#guard (prefixPart 1).scan composite == [[1,3],[1,3]]
#guard (prefixPart 5).scan composite == [[5,2]]
#guard decideSegment (prefixPart 1).summary pairPred == .skip
#guard exercise (.filter suffixEq 0) viaPrefix prefixRows [] [.number,.number]
#guard exercise (.filter composite 0) viaPrefix prefixRows ["scalar.normalize"] [.number,.number]
#guard exercise (.filter pairPred 0) viaPrefix prefixRows ["access.prewhere-split", "graph.anchor"] [.number,.number]

private def textRows : Table := [[.text "uk"], [.text "us"], [.text "uk"], [.null]]
private def textCodes : DictColumn :=
  ⟨⟨[.text "us", .text "uk"]⟩, [some 1, some 0, some 1, none]⟩
private def viaText : Execution where
  encoded t := if h : textRows = t then
    some (.dictionary textCodes ((DictColumn.checkCodes_iff _).mp (by decide)) h)
    else none
#guard exercise (.join .inner sharedCond 0 0) viaText textRows [] [.scalar .text]
#guard exercise (.aggregate (byCode true) 0) viaText textRows [] [.scalar .text]
#guard (dictGroup viaText.encoded (byCode true) textRows).map (·.val) ==
    some [[.text "uk",2],[.text "us",1],[.null,1]]
#guard (projectCodes viaDict.encoded [.add (.col 0) (.lit 1)] rows).map (·.val) ==
    some [[2],[6],[6],[.null]]
#guard exercise (.project [.add (.col 0) (.lit 1)] 0) viaDict

private def checkSharedCodec (rightCodes : DictColumn) (hv : rightCodes.ValidCodes)
    (expectHit : Bool) : Bool := Id.run do
  let right := unaryRows rightCodes.decodeAll
  let backend : Execution :=
    {encoded := fun t => if h : right = t then some (.dictionary rightCodes hv h)
      else viaText.encoded t}
  let m : MultiRoot := ⟨[.join .inner sharedCond 0 1, .scan "l", .scan "r"], [0,1,0,2]⟩
  let data : DB := fun name => if name == "l" then textRows else right
  let opt : Optimizer := {stats := {rows := fun _ => 4, selectivity := fun _ => 1000}}
  let req : OptimizationRequest := {plan := m, sources := fun _ => some [.scalar .text], strategy := .bounded 2}
  let some r := opt.optimize req | return false
  return r.plan == m && (sharedJoin backend.encoded textRows right).isSome == expectHit &&
    r.execute data backend == m.eval data && r.execute data {} == m.eval data

#guard checkSharedCodec ⟨textCodes.codec, [none, some 1, some 0]⟩
  ((DictColumn.checkCodes_iff _).mp (by decide)) true
#guard checkSharedCodec ⟨⟨[.text "uk", .text "us"]⟩, [none, some 0, some 1]⟩
  ((DictColumn.checkCodes_iff _).mp (by decide)) false

def storageTopics : List (String × String) :=
  [("access.bitmap", "Compose certified predicate masks with AND and OR while preserving positions"),
   ("access.index-scan", "Select verified point lookups for matching index keys and scan on mismatches"),
   ("access.index-only", "Return ordered covering buckets directly for residual-free equality probes"),
   ("access.partial-index", "Probe a filtered index when its condition matches the leading query conjunct"),
   ("access.partition-prune", "Skip partitions using certified whole-partition bounds before subgroup evaluation"),
   ("access.composite-literal-probes", "Probe disjoint composite literal pairs by resolving the leading key per partition"),
   ("access.skip-scan", "Probe the non-leading suffix in each indexed prefix partition"),
   ("col.shard-segment-prune", "Apply shard summaries before touching subordinate segment groups"),
   ("col.cluster-group-prune", "Prune groups and accept all matches under residual partition predicates"),
   ("col.sort-key-prefix", "Restrict prefix-clustered partitions by leading equality before suffix lookup"),
   ("col.global-dict", "Share a verified unary dictionary across two scans and reject mismatched codebooks"),
   ("col.dict-join", "Join on integer codes for null-safe unary equality and decode matched pairs"),
   ("col.virtual-column-pushdown", "Compute unary projected arithmetic expressions once per dictionary entry"),
   ("col.inverted-index-distinct", "Deduplicate dictionary codes in encounter order and decode only distinct keys"),
   ("col.array-dict-grouper", "Accumulate group counts in a direct-address array with a separate NULL slot"),
   ("col.term-dict-facet-pushdown", "Compute text term counts on dictionary codes while preserving first occurrence"),
   ("access.icp", "Evaluate arithmetic predicates in columnar batches before gathering projected values"),
   ("access.tid-scan", "Gather exact predicate matches by stable physical row positions in page arrays"),
   ("access.topn-pushdown", "Apply OFFSET and FETCH in a certified storage order before gathering rows"),
   ("col.prewhere-stage", "Move cheap single-column tests before expensive comparisons by static I/O rank"),
   ("col.order-index", "Read sorted results through a secondary row-ID permutation with exact tie order"),
   ("col.index-sort-early-term", "Take only the requested prefix when stored order matches sort keys"),
   ("col.inverted-skip", "Route equality predicates to certified per-page posting lists"),
   ("col.filter-decompose-expr", "Expose either indexed conjunct and retain a residual expression"),
   ("col.and-restriction-pushdown", "Restrict arithmetic predicate evaluation to posting candidates"),
   ("col.index-or-docvalues-choice", "Choose postings per page, falling back to columnar evaluation on misses"),
   ("col.short-circuit-agg", "Count equality matches directly from posting lengths"),
   ("col.query-condition-cache", "Reuse certified per-page predicate hits tied to exact page contents"),
   ("col.part-filter-miss-cache", "Reuse certified empty posting lists for per-page predicate misses"),
   ("col.synthetic-source", "Reconstruct passing rows from column chunks after evaluating batch filters"),
   ("col.blockloader-expr-pushdown", "Evaluate arithmetic filters and projections against batch columns"),
   ("access.zonemap", "Skip impossible segments using certified bounds"),
   ("access.agg-pushdown", "Return global counts directly from certified segment metadata"),
   ("col.count-inclusion-exclusion", "Count OR matches with mask population counts minus overlap"),
   ("col.dict-agg", "Count filtered matches using dictionary-code masks without decoding rows"),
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
