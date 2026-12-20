import SummonDB.Storage.AdvancedIndex
import SummonDB.Storage.RowIds
import SummonDB.Verification.Coverage

/-!
# `col.part-filter-miss-cache` — per-part learned filter miss, latest-time & sparse row-ID cache

GAP: `col.part-filter-miss-cache` has no registration in `DAG.standardRegistry`
(`standardRegistry.rules.map (·.id)` does not contain it), so there is no
logical optimisation rule to drive through `Optimizer.optimize` for this topic.
The closest real production primitives that carry exactly the three cached
artifacts described by the topic are:

* certified posting lists per page (`Posting`, `Posting.check`,
  `Posting.register`, `Posting.scan`, `PostingPage.hits`) — the *block miss*
  (certified empty id list) and the *sparse row-ID* cache;
* the ordering-key machinery (`RowIndex`, `orderRows`, `orderedSlice`) — the
  *latest-time* side, i.e. newest-first reads over stored row positions.

The contract exercised below: a cached `Posting` reproduces
`rows.filter (test p)` exactly (an empty id list is a certified miss; a sparse
id list gathers only the exact matching rows), a cached hit never leaks across
a different page content or a different canonical filter, and the newest-first
row order of a page is the descending-timestamp `orderRows` order. Everything
runs on real production declarations; nothing here is a logical rewrite.
-/

namespace SummonDB.Tests.Coverage.ColPartFilterMissCache
open DAG SummonDB.Storage SummonDB.Storage.AdvancedIndex SummonDB.Verification

/-! ## Two immutable storage "parts" of the same logical log table

Column 0 is the service/token key, column 1 is a monotonically increasing
`ts` stamp (stored latest-time). -/

private def partRows (a : Rat) : Table :=
  [[.num a, 1], [.num (a + 1), 2], [.num (a + 2), 3], [.num (a + 3), 4]]

private def partA : Table := [[.num 0, .num 1], [.num 1, .num 2], [.num 2, .num 3], [.num 3, .num 4]]
private def partB : Table := [[.num 10, .num 1], [.num 11, .num 2], [.num 12, .num 3], [.num 13, .num 4]]

private def parts : List Table := [partA, partB]
private def fullTable : Table := partA ++ partB

/-- The canonical learned filter: `service = v` (a token equality). -/
private def learned (v : Rat) : Pred := .eq (.col 0) (.lit (.num v))

/-- A filter that matches neither part (the learned *miss*). -/
private def absent : Pred := learned 999

/-! ## Certified per-part cache entries

Every (part, canonical filter) entry is a production `Posting` certified by
`Posting.check` from the exact matching row-IDs (the learned summary). A page
without an entry for a filter falls back to the full exact scan. -/

private def partAIndex : RowIndex partA := ⟨partA.toArray, by simp⟩
private def partBIndex : RowIndex partB := ⟨partB.toArray, by simp⟩

/-- Certified empty posting list ("block miss") for `partA × absent`. -/
private def missA : Posting :=
  (Posting.check partA absent []).get (by decide +kernel)

/-- Certified sparse row-ID list for `partA × learned 1`: only row 1 matches. -/
private def sparseA : Posting :=
  (Posting.check partA (learned 1) [1]).get (by decide +kernel)

/-- Certified row-ID list for `partB × learned 11`: only row 1 of that part. -/
private def hitB : Posting :=
  (Posting.check partB (learned 11) [1]).get (by decide +kernel)

/-- The learned cache: at most one certified entry per (page, canonical filter). -/
private def cache : List Posting := [missA, sparseA, hitB]

/-- Serve a (page, filter) request from the learned cache when a certified
entry exists, otherwise fall back to a full exact page scan. -/
private def learnedScan (page : Table) (p : Pred) : Table :=
  let hit := cache.find? fun e => e.source == page && e.pattern == p
  match hit.bind (fun e => e.scan p page) with
  | some out => out.val
  | none => page.filter (test p)

/-! ## The same graph driven through the real optimizer

The measured plan has one root that repeats (`[2, 0, 2]`), preserving root
count and order, and the repeated root shares the cached filtered scan. -/

private def graph : Graph :=
  [.filter (learned 11) 1, .filter (learned 1) 0, .scan "logs"]

private def plan : MultiRoot := ⟨graph, [1, 0, 1]⟩
private def sources : Schemas := fun _ => some [.number, .number]
private def db : DB := fun _ => fullTable

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  { plan := plan, sources := sources, strategy, disabled }

/-! ## Independent explicit expected tables

Kept separate from `eval`/`filter`-derived values: these arethe literal rows the
topic's three artifacts must produce. -/

private def expectedRoots : List Table :=
  [[[.num 1, 2]], [[.num 11, 2]], [[.num 1, 2]]]

private def expectedSparse : Table := [[.num 1, 2]]
private def expectedHit : Table := [[.num 11, 2]]

private def expectedSchema : Schema := [.number, .number]

/-! ## 1. Learned *miss* (certified empty posting list) -/

theorem miss_is_certified_empty :
    missA.ids = [] ∧
    partA.filter (test absent) = [] ∧
    (missA.scan absent partA).map (·.val) = some [] ∧
    missA.data.gather missA.ids = partA.filter (test absent) := by
  decide +kernel

/-- The learned miss agrees with the exact logical filter on both pages. -/
theorem learned_miss_matches_filter :
    (match (Posting.check partA absent []).bind (fun e => e.scan absent partA) with
      | some out => out.val
      | none => []) = partA.filter (test absent) ∧
    partA.filter (test absent) = [] ∧
    partB.filter (test absent) = [] ∧
    fullTable.filter (test absent) = [] := by
  decide +kernel

/-! ## 2. Sparse matching row-IDs -/

/-- A sparse id list gathers exactly the matching rows, in order, and strictly
fewer than all rows. -/
theorem sparse_ids_gather_exactly_matches :
    sparseA.ids = [1] ∧
    sparseA.ids.length < partA.length ∧
    partAIndex.gather sparseA.ids = expectedSparse ∧
    partAIndex.gather sparseA.ids = partA.filter (test (learned 1)) ∧
    (sparseA.scan (learned 1) partA).map (·.val) = some expectedSparse := by
  decide +kernel

/-- The other part's cached entry gathers its own exact row, not the first
part's. -/
theorem hit_entry_gathers_own_rows :
    hitB.ids = [1] ∧
    partBIndex.gather hitB.ids = expectedHit ∧
    partBIndex.gather hitB.ids = partB.filter (test (learned 11)) ∧
    partBIndex.gather hitB.ids ≠ expectedSparse := by
  decide +kernel

/-! ## 3. Latest-time order on stored row positions -/

private def tsKey : SortKey := {col := 1, descending := true}

/-- Newest-first by `ts`: the descending `orderRows` timestamps of the two
parts are the literal reversed stamps. -/
private theorem orderRows_partA :
    orderRows [tsKey] partA =
      [[.num 3, .num 4], [.num 2, .num 3], [.num 1, .num 2], [.num 0, .num 1]] := by
  have h1 : (4 : Rat) < 3 ↔ False := by decide +kernel
  have h2 : (3 : Rat) < 4 ↔ True := by decide +kernel
  have h3 : (2 : Rat) < 1 ↔ False := by decide +kernel
  have h4 : (1 : Rat) < 2 ↔ True := by decide +kernel
  have h5 : (4 : Rat) < 2 ↔ False := by decide +kernel
  have h6 : (2 : Rat) < 4 ↔ True := by decide +kernel
  have h7 : (3 : Rat) < 2 ↔ False := by decide +kernel
  have h8 : (2 : Rat) < 3 ↔ True := by decide +kernel
  have h9 : (4 : Rat) < 1 ↔ False := by decide +kernel
  have h10 : (3 : Rat) < 1 ↔ False := by decide +kernel
  simp [orderRows, tsKey, partA, List.mergeSort, List.merge, compareRows, SortKey.compareRows, Row.atCol, Cell.compare?, Cell.num, Cell.null, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem orderRows_partB :
    orderRows [tsKey] partB =
      [[.num 13, .num 4], [.num 12, .num 3], [.num 11, .num 2], [.num 10, .num 1]] := by
  have h1 : (4 : Rat) < 3 ↔ False := by decide +kernel
  have h2 : (3 : Rat) < 4 ↔ True := by decide +kernel
  have h3 : (2 : Rat) < 1 ↔ False := by decide +kernel
  have h4 : (1 : Rat) < 2 ↔ True := by decide +kernel
  have h5 : (4 : Rat) < 2 ↔ False := by decide +kernel
  have h6 : (2 : Rat) < 4 ↔ True := by decide +kernel
  have h7 : (3 : Rat) < 2 ↔ False := by decide +kernel
  have h8 : (2 : Rat) < 3 ↔ True := by decide +kernel
  have h9 : (4 : Rat) < 1 ↔ False := by decide +kernel
  have h10 : (3 : Rat) < 1 ↔ False := by decide +kernel
  simp [orderRows, tsKey, partB, List.mergeSort, List.merge, compareRows, SortKey.compareRows, Row.atCol, Cell.compare?, Cell.num, Cell.null, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem latest_time_order :
    (orderRows [tsKey] partA).map (fun r => match r with
      | [_, .num t] => t
      | _ => 0) = [4, 3, 2, 1] ∧
    (orderRows [tsKey] partB).map (fun r => match r with
      | [_, .num t] => t
      | _ => 0) = [4, 3, 2, 1] ∧
    (orderRows [tsKey] fullTable).length = fullTable.length := by
  rw [orderRows_partA, orderRows_partB]
  exact ⟨by decide +kernel, by decide +kernel, by simp [orderRows, tsKey, List.length_mergeSort]⟩

/-- A tightened latest-match timestamp prunes a time window: only the rows at
or after the cutoff survive, and a cutoff above every stored stamp yields the
empty table. -/
private def newestFirst (rows : Table) (cutoff : Nat) : Table :=
  (orderRows [tsKey] rows).filter fun r => match r with
    | [_, .num t] => cutoff ≤ t
    | _ => false

theorem latest_match_prunes_window :
    newestFirst partA 3 = [[.num 3, 4], [.num 2, 3]] ∧
    newestFirst partA 5 = [] ∧
    newestFirst partA 0 = orderRows [tsKey] partA ∧
    (newestFirst partA 3).length < partA.length := by
  simp only [newestFirst, orderRows_partA]
  decide +kernel

/-! ## 4. The cache as a whole is observationally equal to the exact filter -/

private def cachePairs : List (Table × Pred) :=
  [(partA, absent), (partA, learned 1), (partA, learned 0),
   (partB, learned 11), (partB, learned 12), (partB, learned 999),
   (partA, learned 3), (partB, learned 13)]

theorem cache_service_is_exact :
    cachePairs.map (fun (page, p) => learnedScan page p) =
      cachePairs.map (fun (page, p) => page.filter (test p)) := by
  decide +kernel

/-- Explicit literal expectations for the cached path. -/
theorem cache_literal_outputs :
    learnedScan partA absent = [] ∧
    learnedScan partA (learned 1) = expectedSparse ∧
    learnedScan partB (learned 11) = expectedHit ∧
    learnedScan partA (learned 3) = [[.num 3, 4]] ∧
    learnedScan partB (learned 13) = [[.num 13, 4]] := by
  decide +kernel

/-- A page with no cached entry for a filter falls back to the exact scan. -/
theorem cache_miss_falls_back_to_scan :
    learnedScan partB (learned 1) = partB.filter (test (learned 1)) ∧
    learnedScan partB (learned 1) = [] ∧
    (cache.find? (fun e => e.source == partB && e.pattern == learned 1)).isNone := by
  decide +kernel

/-- A cached entry never leaks across page contents or across canonical
filters: the sparse `partA` entry is not served for `partB`, nor for a
different filter. -/
theorem cache_entries_are_keyed :
    (cache.find? fun e => e.source == partB && e.pattern == learned 1).isNone ∧
    (cache.find? fun e => e.source == partA && e.pattern == learned 2).isNone ∧
    (sparseA.scan (learned 1) partB).isNone ∧
    (sparseA.scan (learned 2) partA).isNone ∧
    (missA.scan (learned 1) partA).isNone ∧
    (hitB.scan (learned 1) partB).isNone := by
  decide +kernel

/-- A freshly registered posting built through the production
`Posting.register` (candidate rows re-checked against the canonical filter)
agrees with the exact filter too, so an unseen filter enters the cache
safely. -/
theorem register_produces_exact_cache_entry :
    (Posting.register partA (learned 2) (fun r => test (learned 2) r)).map Posting.ids =
      some [2] ∧
    (Posting.register partA absent (fun _ => false)).map Posting.ids = some [] ∧
    (Posting.register partA (learned 2) (fun _ => false)).map Posting.ids = none ∧
    ((Posting.register partA (learned 2) (fun r => test (learned 2) r)).map
      (fun e => e.scan (learned 2) partA)).bind (fun x => x.map (·.val)) =
      some [[.num 2, 3]] := by
  decide +kernel

/-! ## 5. The certified page interface (`PostingPage.hits`) -/

private def pageA : PostingPage where
  rows := partA
  index := partAIndex
  hits := fun p =>
    let ids := match p with
      | .eq (.col 0) (.lit (.num 1)) => [1]
      | .eq (.col 0) (.lit (.num 2)) => [2]
      | _ => []
    if h : partAIndex.gather ids = partA.filter (test p) then some ⟨ids, h⟩ else none

private def pageB : PostingPage where
  rows := partB
  index := partBIndex
  hits := fun p =>
    let ids := match p with
      | .eq (.col 0) (.lit (.num 11)) => [1]
      | _ => []
    if h : partBIndex.gather ids = partB.filter (test p) then some ⟨ids, h⟩ else none

private def viaPages : List PostingPage := [pageA, pageB]

/-- The certified page interface reproduces the flat logical filter for every
exercised filter, including the miss filter that yields an empty id list on
both pages. -/
theorem postings_pages_match_filter :
    viaPages.flatMap (·.scan (learned 1)) = fullTable.filter (test (learned 1)) ∧
    viaPages.flatMap (·.scan (learned 11)) = fullTable.filter (test (learned 11)) ∧
    viaPages.flatMap (·.scan absent) = [] ∧
    viaPages.flatMap (·.scan (learned 1)) = expectedSparse ∧
    viaPages.flatMap (·.scan (learned 11)) = expectedHit := by
  decide +kernel

/-- Counts derived from the certified page postings agree with the exact
filtered counts; the miss counts 0 on both pages. -/
theorem postings_counts_match_filter :
    viaPages.map (·.count absent) = [0, 0] ∧
    viaPages.map (·.count (learned 1)) = [1, 0] ∧
    viaPages.map (·.count (learned 11)) = [0, 1] ∧
    (viaPages.map (·.count absent)).sum = (fullTable.filter (test absent)).length ∧
    viaPages.map (·.count (learned 1)) = viaPages.map (fun pg => (pg.rows.filter (test (learned 1))).length) := by
  decide +kernel

/-! ## 6. The actual optimizer over the same graph -/

private def allIds : List String := standardRegistry.rules.map (·.id)

/-- With the whole real registry enabled the optimizer must stay sound: every
root equals the seeded logical evaluation, the repeated root is repeated in the
output, and the schema is the two-column log schema at each root. With every
rule of the real registry disabled the optimizer must keep the user plan
verbatim and charge exactly the baseline objective. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let ids := if enabled then [] else allIds
  let some r := opt.optimize (request strategy ids) | return false
  let out := r.execute db {}
  let shape := if enabled then r.plan.graph.length == plan.graph.length
    else r.plan == plan
  let costOK := if enabled then r.cost ≤ opt.objective plan
    else r.cost == opt.objective plan
  return shape && costOK && out == expectedRoots &&
    out == plan.eval db && out.length == 3 &&
    r.plan.validate sources == plan.validate sources &&
    r.plan.validate sources ==
      some [expectedSchema, expectedSchema, expectedSchema] &&
    ((out.zip r.input.schemas).all fun (t, s) => t.all (fun row => row.length == s.length))

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

/-- The learned cache on the same repeated roots yields exactly the optimizer's
executed output. -/
theorem learned_equals_logical_plan :
    [learnedScan partA (learned 1), learnedScan partB (learned 11),
      learnedScan partA (learned 1)] = expectedRoots ∧
    expectedRoots = [[[.num 1, 2]], [[.num 11, 2]], [[.num 1, 2]]] ∧
    plan.eval db = expectedRoots ∧
    [learnedScan partA absent, learnedScan partB absent, learnedScan partA absent] =
      [[], [], []] := by
  decide +kernel

/-- Independent regression, explicit at each artifact: the miss prunes both
pages, the sparse id list fetches exactly one row, the newest-first timestamp
order is the descending stamp order, and the window cut keeps only late rows. -/
theorem regression :
    partA.filter (test absent) = [] ∧
    partB.filter (test absent) = [] ∧
    partAIndex.gather sparseA.ids = expectedSparse ∧
    sparseA.ids = [1] ∧
    (orderRows [tsKey] partA).map (fun r => match r with
      | [_, .num t] => t
      | _ => 0) = [4, 3, 2, 1] ∧
    newestFirst partA 3 = [[.num 3, 4], [.num 2, 3]] ∧
    newestFirst partA 5 = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · exact latest_time_order.1
  · exact latest_match_prunes_window.1
  · exact latest_match_prunes_window.2.1

/-! ## Production bridges -/

/-- Partitioned scan equals the whole-table filter. -/
theorem cache_matches_partition_scan (part : Partition) (p : Pred) :
    part.scan p = part.summary.rows.filter (test p) :=
  Partition.scan_correct part p

/-- Certified posting pages reproduce the exact flat filter for any table. -/
theorem cache_matches_posting_pages (pages : List PostingPage) (p : Pred) :
    pages.flatMap (·.scan p) =
      (pages.flatMap PostingPage.rows).filter (test p) := by
  induction pages with
  | nil => rfl
  | cons page rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, PostingPage.scan_correct page p, ih]

/-- An empty certified id list is a genuine learned miss: no row of the page
satisfies the filter. -/
theorem certified_empty_is_miss {rows : Table} {p : Pred} {idx : RowIndex rows}
    (h : idx.gather [] = rows.filter (test p)) :
    rows.filter (test p) = [] := by
  rw [← h]; simp [RowIndex.gather]

def evidence : Evidence :=
  ⟨"col.part-filter-miss-cache", ``Posting.scan, ``cache_service_is_exact, ``Optimizer.optimize,
   ``regression,
   "Certified empty posting list (block miss), sparse matching row-IDs and newest-first timestamp order over two immutable parts with a repeated optimizer root"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPartFilterMissCache
