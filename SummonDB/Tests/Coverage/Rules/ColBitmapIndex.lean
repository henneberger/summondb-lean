import SummonDB.DAG.MultiRoot
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColBitmapIndex

open SummonDB SummonDB.DAG SummonDB.Storage SummonDB.Verification

/-!
# `col.bitmap-index`: compressed bitmap index evaluation

-- GAP: there is no registered rewrite rule with ID `col.bitmap-index`
-- (`standardRegistry` carries no bitmap rule; the `col.bitmap-index` mention in the
-- header of `SummonDB/Storage/Summaries/Bitmap.lean` is documentation only).  The
-- real production primitive for this topic is the bitmap *access path*:
-- `SummonDB.Storage.FilterAccess.indexed` / `.live` over a `BitmapLookup`, the
-- certified boolean algebra `bitmapAnd` / `bitmapOr` / `bitmapNot` / `bitmapAndNot`,
-- and the index-only cardinality `countIndexed`.  It is exercised directly here with
-- explicit expected bitmaps, row IDs, filtered rows and counts.  No optimizer wrapper
-- or rule registry is invented.
-/

/-! ## The concrete table under test: NULL, duplicates and repeated values -/

private def country : List Cell :=
  [.text "US", .text "CA", .null, .text "US", .text "CA", .text "US", .text "DE", .text "US"]

private def device : List Cell :=
  [.text "mobile", .text "mobile", .text "mobile", .text "desktop", .text "mobile",
   .text "desktop", .text "mobile", .text "mobile"]

/-- 8 rows: `country` then `device`. -/
private def rows : Table :=
  (List.range 8).map fun i => [country[i]!, device[i]!]

private def sources : Schemas := fun _ => some [.scalar .text, .scalar .text]

private def data : DB := fun _ => rows

private def isUS : Pred := .eq (.col 0) (.lit (.text "US"))
private def isCA : Pred := .eq (.col 0) (.lit (.text "CA"))
private def isMobile : Pred := .eq (.col 1) (.lit (.text "mobile"))
private def isDesktop : Pred := .eq (.col 1) (.lit (.text "desktop"))

/-! ## Hand-written expected bitmaps and row IDs (independent of the index code) -/

private def usMask : RowBitmap := [true, false, false, true, false, true, false, true]
private def caMask : RowBitmap := [false, true, false, false, true, false, false, false]
private def mobileMask : RowBitmap := [true, true, true, false, true, false, true, true]
private def desktopMask : RowBitmap := [false, false, false, true, false, true, false, false]

/-- `country = 'US' AND device = 'mobile'`: rows 0, 3, 5, 7 survive, 3 is a desktop. -/
private def usMobileMask : RowBitmap := [true, false, false, false, false, false, false, true]

/-- `country = 'US' OR device = 'desktop'`. -/
private def usOrDesktopMask : RowBitmap := [true, false, false, true, false, true, false, true]

/-- The index: atomic answers only, each certified to be exactly `bitmapOfPred p rows`. -/
private def lookup (p : Pred) : Option { mask : RowBitmap // mask = bitmapOfPred p rows } :=
  if h : p == isUS then some ⟨usMask, by rw [eq_of_beq h]; decide⟩
  else if h : p == isCA then some ⟨caMask, by rw [eq_of_beq h]; decide⟩
  else if h : p == isMobile then some ⟨mobileMask, by rw [eq_of_beq h]; decide⟩
  else if h : p == isDesktop then some ⟨desktopMask, by rw [eq_of_beq h]; decide⟩
  else none

private def index : BitmapLookup rows := lookup

private def access : FilterAccess rows := .indexed index

/-! ## Bitmap algebra: `AND`, `OR`, `NOT` and `AND NOT` on aligned words -/

private def predAnd : Pred := .and isUS isMobile
private def predOr : Pred := .or isUS isDesktop

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem bitmap_algebra_words :
    bitmapAnd usMask mobileMask = usMobileMask ∧
    bitmapOr usMask desktopMask = usOrDesktopMask ∧
    bitmapNot usMask = [false, true, true, false, true, false, true, false] ∧
    bitmapAndNot usMask caMask = usMask ∧
    bitmapRowIds usMobileMask = [0, 7] ∧
    bitmapRowIds usOrDesktopMask = [0, 3, 5, 7] ∧
    popcount usMask = 4 ∧
    popcount usMobileMask = 2 ∧
    popcount usOrDesktopMask = 4 := by decide +kernel

#guard bitmapAnd usMask mobileMask == usMobileMask
#guard bitmapOr usMask desktopMask == usOrDesktopMask
#guard bitmapRowIds usMobileMask == [0, 7]
#guard bitmapRowIds usOrDesktopMask == [0, 3, 5, 7]
#guard popcount usMask == 4

/-! ## The indexed path selects exactly the scanning path's rows -/

private def expectedAnd : Table :=
  [[.text "US", .text "mobile"], [.text "US", .text "mobile"]]

private def expectedOr : Table :=
  [[.text "US", .text "mobile"], [.text "US", .text "desktop"],
   [.text "US", .text "desktop"], [.text "US", .text "mobile"]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem index_selects :

    access.selectRows predAnd = expectedAnd ∧
    access.selectRows predOr = expectedOr ∧
    access.selectRows isUS = rows.filter (test isUS) ∧
    applyBitmap usMask rows = rows.filter (test isUS) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, applyBitmap_ofPred isUS rows⟩

#guard access.selectRows predAnd == expectedAnd
#guard access.selectRows predOr == expectedOr
#guard access.selectRows predAnd == rows.filter (test predAnd)

/-- The general contract of the bitmap access path: for *every* predicate the indexed
access path is row-for-row identical to relational filtering. -/
theorem indexed_correct (p : Pred) :
    access.selectRows p = rows.filter (test p) :=
  FilterAccess.correct access p

/-- The lookup is certified: the mask it returns is exactly the row-aligned bitmap. -/
theorem lookup_certified :
    (lookup isUS).map (·.val) = some usMask ∧
    (lookup isUS).map (·.val) = some (bitmapOfPred isUS rows) ∧
    (lookup (.eq (.col 1) (.lit (.text "desktop")))).map (·.val) = some desktopMask := by
  decide +kernel

#guard (lookup isUS).map (·.val) == some usMask
#guard (lookup isMobile).map (·.val) == some mobileMask

/-! ## `COUNT(*)` straight from the bitmap: cardinality without touching the column -/

/-- `count(*) WHERE country IN ('US','CA')` = 6, `count(*) WHERE device = 'desktop'` = 2. -/
private def countUSorCA : Option Nat := (countIndexed index (.or isUS isCA)).map (·.val)
private def countDesktop : Option Nat := (countIndexed index isDesktop).map (·.val)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem index_counts :
    countUSorCA = some 6 ∧
    countDesktop = some 2 ∧
    (rows.filter (test (.or isUS isCA))).length = 6 := by decide +kernel

#guard countUSorCA == some 6
#guard countDesktop == some 2

/-- The count the index reports equals the cardinality of the filtered table. -/
theorem index_counts_exact :
    (countIndexed index (.or isUS isCA)).map (·.val) =
      some ((rows.filter (test (.or isUS isCA))).length) := by
  cases h : countIndexed index (.or isUS isCA) with
  | none => exact absurd h (by decide +kernel)
  | some c => exact congrArg some c.property

/-! ## Inclusion-exclusion on the index counts -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem inclusion_exclusion_counts :
    popcount caMask = 2 ∧
    popcount (bitmapAnd usMask caMask) = 0 ∧
    popcount (bitmapOr usMask caMask) = 6 ∧
    popcount (bitmapOr usMask caMask) + popcount (bitmapAnd usMask caMask) =
      popcount usMask + popcount caMask := by decide +kernel

#guard popcount (bitmapOr usMask caMask) + popcount (bitmapAnd usMask caMask) ==
  popcount usMask + popcount caMask

/-- The same law, stated for arbitrary aligned bitmaps. -/
theorem inclusion_exclusion_general (a b : RowBitmap) (h : a.length = b.length) :
    popcount (bitmapOr a b) + popcount (bitmapAnd a b) = popcount a + popcount b :=
  popcount_inclusion_exclusion a b h

/-! ## NULL, cross-column and near-miss boundaries -/

/-- A NULL country matches neither `= 'US'` nor `= 'CA'`, so row 2 is unset in both,
and it stays unset when the two bitmaps are unioned. -/
private def crossColumn : RowBitmap := bitmapAnd (bitmapOr usMask caMask) mobileMask

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem boundaries :
    usMask[2]! = false ∧
    caMask[2]! = false ∧
    (bitmapOr usMask caMask)[2]! = false ∧
    -- 'DE' at row 6 is in no bitmap: a near miss for the IN list
    usMask[6]! = false ∧ caMask[6]! = false ∧
    crossColumn = [true, true, false, false, true, false, false, true] ∧
    crossColumn.length = rows.length := by decide +kernel

#guard usMask[2]! == false
#guard (bitmapOr usMask caMask)[6]! == false
#guard crossColumn == [true, true, false, false, true, false, false, true]

/-- An unindexed predicate is never silently answered by the bitmap path: the lookup
misses and the access path falls back to the row filter. -/
private def unindexed : Pred := .eq (.col 1) (.lit (.text "tablet"))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem unindexed_lookup_misses :
    lookup unindexed = none ∧
    access.selectRows unindexed = rows.filter (test unindexed) ∧
    access.selectRows unindexed = [] := by decide +kernel

#guard lookup unindexed == none
#guard access.selectRows unindexed == []

/-- The empty table: every bitmap is empty, lookup and count still answer. -/
private def emptyRows : Table := []

private def emptyLookup (p : Pred) :
    Option { mask : RowBitmap // mask = bitmapOfPred p emptyRows } :=
  some ⟨[], by simp [bitmapOfPred, emptyRows]⟩

private def emptyAccess : FilterAccess emptyRows := .indexed emptyLookup

set_option maxHeartbeats 400000 in
theorem empty_table :
    emptyAccess.selectRows isUS = [] ∧
    (countIndexed emptyLookup isUS).map (·.val) = some 0 ∧
    bitmapAnd (bitmapOfPred isUS emptyRows) (bitmapOfPred isMobile emptyRows) = [] := by
  decide +kernel

#guard emptyAccess.selectRows isUS == []
#guard (countIndexed emptyLookup isUS).map (·.val) == some 0

/-! ## The live (delete-vector) index: tombstones removed by bitmap subtraction -/

/-- Row 3 (`US`/`desktop`) and row 7 (`US`/`mobile`) are deleted by the delete vector. -/
private def deleted : RowBitmap := [false, false, false, true, false, false, false, true]

private def liveRows : Table := applyBitmap (bitmapNot deleted) rows

/-- `US AND mobile ∧ ¬deleted` keeps only row 0 (row 7 is deleted). -/
private def liveAnd : RowBitmap := bitmapAndNot (bitmapAnd usMask mobileMask) deleted

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem live_delete_vector :
    bitmapRowIds (bitmapNot deleted) = [0, 1, 2, 4, 5, 6] ∧
    bitmapRowIds liveAnd = [0] ∧
    applyBitmap liveAnd rows = expectedAnd.take 1 ∧
    applyBitmap liveAnd rows = [[.text "US", .text "mobile"]] := by
  decide +kernel

#guard bitmapRowIds (bitmapNot deleted) == [0, 1, 2, 4, 5, 6]
#guard bitmapRowIds liveAnd == [0]
#guard applyBitmap liveAnd rows == [[.text "US", .text "mobile"]]

/-- The live access path is likewise exactly relational filtering of the live rows. -/
theorem live_correct (p : Pred) :
    (FilterAccess.live rows deleted lookup (rfl : applyBitmap (bitmapNot deleted) rows = liveRows)).selectRows p =
      liveRows.filter (test p) :=
  FilterAccess.correct _ p

/-! ## Regression: explicit expected rows, roots and schema at the root -/

private def graph : Graph := [.filter predAnd 0, .scan "events"]

private def input : MultiRoot := ⟨graph, [0, 0]⟩

/-- Root 0 twice: a repeated, shared root whose filter is supplied by the bitmap
index.  The expected output is `US AND mobile` over `rows`: three rows (0, 3, 5, 7 of
which 3 is desktop) — `[0, 5, 7]`. -/
private def expected : Table :=
  [[.text "US", .text "mobile"], [.text "US", .text "mobile"]]

private def scanEval : Table := rows.filter (test predAnd)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.graph = graph ∧
    input.roots = [0, 0] ∧
    input.valid = true ∧
    scanEval = [[.text "US", .text "mobile"], [.text "US", .text "mobile"]] ∧
    (MultiRoot.eval data input).length = 2 ∧
    (MultiRoot.eval data input)[0]! = access.selectRows predAnd ∧
    (MultiRoot.eval data input)[1]! = access.selectRows predAnd := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · simp [MultiRoot.eval, evalRoots, input, graph]
  · simp [MultiRoot.eval, evalRoots, input, graph, indexed_correct predAnd, tables, DAG.read, tabulate, Node.exec, data]
  · simp [MultiRoot.eval, evalRoots, input, graph, indexed_correct predAnd, tables, DAG.read, tabulate, Node.exec, data]

#guard scanEval == [[.text "US", .text "mobile"], [.text "US", .text "mobile"]]
#guard (MultiRoot.eval data input).length == 2

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide +kernel) }
private def checkE2E (strategy : Strategy) : Bool := Id.run do
  let req : OptimizationRequest :=
    { plan := input, sources := fun _ => some [.scalar .text, .scalar .text], strategy }
  let some r := opt.optimize req | return false
  let backend : Execution :=
    { encoded := fun t => if h : t = rows then some (h ▸ access) else none }
  return r.execute data backend == [expected, expected] &&
    r.plan.validate req.sources == input.validate req.sources &&
    r.cost <= opt.objective input

#guard checkE2E .exact
#guard checkE2E (.bounded 1)
#guard checkE2E (.hep 1)

def evidence : Evidence :=
  ⟨"col.bitmap-index", ``SummonDB.Storage.FilterAccess.selectRows,
   ``SummonDB.Tests.Coverage.ColBitmapIndex.indexed_correct,
   ``Optimizer.optimize, ``SummonDB.Tests.Coverage.ColBitmapIndex.regression,
   "Compressed bitmap index access path over a two-column table with NULL, duplicate and " ++
   "repeated values run end-to-end through Optimizer.optimize and execute with Execution.encoded"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColBitmapIndex
