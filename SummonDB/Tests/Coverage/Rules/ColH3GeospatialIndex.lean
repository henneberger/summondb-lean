import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

/-!
# `col.h3-geospatial-index` — nearest real production primitive

-- GAP: the H3 hexagonal geospatial index is NOT implemented anywhere in production.
-- There is no `ST_Distance` / `ST_Within` / H3 cell builtin (`Builtin` has only
-- `coalesce`, `choose`, `lookup`, `cast`, `field`, `parameter`, `affine`,
-- `decimalAdd`, `isTrue`, `startsWith`, `inArray`, `dateBucket`, `squaredDistance`),
-- no rule is registered under `col.h3-geospatial-index`, and there is no cell-id
-- index nor interior/boundary cell decomposition. `Evidence` is therefore omitted.

The closest *real* production primitive is the certified bitmap inverted index
(`SummonDB.Storage.BitmapLookup` + `FilterAccess.indexed`), which has exactly the
shape the topic describes: a per-key row-id bitmap unioned by `bitmapOr`, applied
to the table by `applyBitmap` with **zero** per-row predicate evaluation when the
lookup answers (`interior` cells accepted for free), and refined by the exact
predicate only when the lookup misses (`boundary` ring). The contract below pins
both halves on boundary inputs, then drives the real `Optimizer` with the real
registered rules `access.prewhere-split` and `storage.prewhere-order` so the
conjunctive interior∧boundary filter is genuinely rewritten.
-/

namespace SummonDB.Tests.Coverage.ColH3GeospatialIndex
open DAG Verification

/-! ## 1. The bitmap-index contract on the modelled data -/

private def rows : Table := [[.num 1], [.num 2], [.null], [.num 2], [.num 3]]

/-- The "interior cell" predicate: a union of point keys the index answers. -/
private def interiorPred : Pred := .or (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))

/-- The "boundary ring" predicate: never answered by the index, always refined. -/
private def boundaryPred : Pred := .gt (.col 0) (.lit 2)

private def lookupRows (t : Table) : BitmapLookup t := fun pred =>
  if pred == interiorPred || pred == .eq (.col 0) (.lit 3) then
    some ⟨bitmapOfPred pred t, rfl⟩
  else none

private def viaIndex : FilterAccess rows := .indexed lookupRows

/-- Explicit expected union bitmap for `interiorPred` over `rows`. -/
private def answerMask : RowBitmap := [true, true, false, true, false]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem index_mask_union :
    (lookupMask lookupRows interiorPred).map (fun x => x.val) = some answerMask ∧
    answerMask = bitmapOr (bitmapOfPred (.eq (.col 0) (.lit 1)) rows)
                          (bitmapOfPred (.eq (.col 0) (.lit 2)) rows) ∧
    applyBitmap answerMask rows = [[.num 1], [.num 2], [.num 2]] ∧
    viaIndex.selectRows interiorPred = [[.num 1], [.num 2], [.num 2]] ∧
    viaIndex.selectRows boundaryPred = [[.num 3]] ∧
    rows.filter (test interiorPred) = [[.num 1], [.num 2], [.num 2]] ∧
    rows.filter (test boundaryPred) = [[.num 3]] := by decide

/-- A lookup miss is a *safe* refinement, never a wrong answer: with no bitmap the
index path falls back to the exact filter, so an unanswered query can neither
widen nor narrow the result set. -/
theorem index_miss_refines {r : Table} (l : BitmapLookup r) (p q : Pred) :
    (FilterAccess.indexed l).selectRows q = r.filter (test q) ∧
    (FilterAccess.indexed l).selectRows p = r.filter (test p) :=
  ⟨FilterAccess.correct _ _, FilterAccess.correct _ _⟩

/-- All-db form of the two halves: the bitmap answer equals the exact filter for
every predicate, hence accepting interior cells directly is sound. -/
theorem index_selectRows_all_db {r : Table} (a : FilterAccess r) (p : Pred) :
    a.selectRows p = r.filter (test p) :=
  FilterAccess.correct a p

/-! ## 2. The filtered roots and the optimizer under test -/

private def src : MultiRoot :=
  ⟨[.filter (.and interiorPred boundaryPred) 0,
    .scan "locs",
    .filter boundaryPred 0,
    .filter (.and (.eq (.col 0) (.lit 1)) boundaryPred) 0],
   [0, 1, 0, 3]⟩

private def sources : Schemas := fun _ => some [.number]

private def db : DB := fun _ => rows

private def logRules : List Rule :=
  accessRules.filter (·.id == "access.prewhere-split") ++
  storageRules.filter (·.id == "storage.prewhere-order")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create logRules).get (by decide) }

/-! ## 3. Real registry membership, the gap, and the soundness bundle -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "access.prewhere-split" ∈ standardRegistry.rules.map (·.id) ∧
    "storage.prewhere-order" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The topic rule is absent from production; asserted so the gap cannot silently
turn into a false claim. -/
theorem not_registered :
    "col.h3-geospatial-index" ∉ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (d : DB)
      (backend : Execution),
      d.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute d backend = q.plan.eval d ∧
      List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  intro q r d backend hd
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## 4. Independent regression: explicit expected tables and schemas -/

private def want : List Table :=
  [[[.num 3]], rows, [[.num 3]], []]

private def wantSchema : List Schema :=
  [[.number], [.number], [.number], [.number]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem regression :
    src.validate sources = some wantSchema ∧
    src.roots = [0, 1, 0, 3] ∧
    src.eval db = want ∧
    want.getD 0 [] = [[.num 3]] ∧
    want.getD 1 [] = [[.num 1], [.num 2], [.null], [.num 2], [.num 3]] ∧
    want.getD 3 [] = [] ∧
    (lookupMask lookupRows interiorPred).isSome = true ∧
    (lookupMask lookupRows (.neg interiorPred)).isNone = true ∧
    viaIndex.selectRows (.and interiorPred boundaryPred) =
      [[.num 3]] ∧
    viaIndex.selectRows (.neg interiorPred) =
      rows.filter (test (.neg interiorPred)) := by decide

/-! ## 5. Real `Optimizer.optimize`: exact, bounded 1, hep 1, disabled -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := src, sources, strategy,
    disabled := if enabled then [] else logRules.map (·.id) }

private def rootShapesOK (m : MultiRoot) : Bool :=
  m.roots.length == 4 && m.roots == [0, 1, 0, 3]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective src
  let out := r.execute db
  return rootShapesOK r.plan &&
    out == src.eval db &&
    out == want &&
    out.length == 4 &&
    r.plan.validate sources == src.validate sources &&
    r.plan.validate sources == some wantSchema &&
    r.plan.roots == [0, 1, 0, 3] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled control reproduces the input plan verbatim at exactly the baseline
price; the enabled run is no more expensive and the interior∧boundary filter is
actually reordered by the two registered rules. -/
#guard Id.run do
  let some off := opt.optimize (request .exact false) | return false
  let some on := opt.optimize (request .exact true) | return false
  return off.plan == src &&
    off.cost == opt.objective src &&
    on.cost ≤ opt.objective src &&
    off.execute db == want &&
    on.execute db == want &&
    on.plan != src

/-- Near miss: the second root's filter is left alone (no AND), and a non-indexed
point key still refines exactly. -/
#guard viaIndex.selectRows boundaryPred == [[.num 3]] &&
  viaIndex.selectRows (.eq (.col 0) (.lit 1)) == [[.num 1]] &&
  viaIndex.selectRows (.and boundaryPred interiorPred) == [[.num 3]]

/-- Empty data and an all-NULL column stay exact through the same path. -/
#guard Id.run do
  let empties : DB := fun _ => []
  let nulls : DB := fun _ => [[.null], [.null], [.null], [.null]]
  let some r := opt.optimize (request .exact true) | return false
  return r.execute empties == src.eval empties &&
    r.execute nulls == src.eval nulls &&
    r.execute empties == [[], [], [], []] &&
    r.execute nulls == [[], [[.null], [.null], [.null], [.null]], [], []]

/-- Duplicate rows are preserved (no deduplication anywhere). -/
#guard Id.run do
  let dup : DB := fun _ => [[.num 1], [.num 1], [.num 2], [.num 2], [.num 2], [.null]]
  let some r := opt.optimize (request (.bounded 1) true) | return false
  return r.execute dup == src.eval dup &&
    (r.execute dup).getD 1 [] == [[.num 1], [.num 1], [.num 2], [.num 2], [.num 2], [.null]] &&
    (lookupMask lookupRows interiorPred).map (fun x => x.val) ==
      some (bitmapOfPred interiorPred dup)

/-! ## 6. Shared consumers of the same scan keep their own filter -/

private def sharedSrc : MultiRoot :=
  ⟨[.filter boundaryPred 0, .filter interiorPred 0, .scan "locs"], [0, 1, 0]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem shared_consumers :
    sharedSrc.validate sources = some [[.number], [.number], [.number]] ∧
    sharedSrc.roots = [0, 1, 0] ∧
    sharedSrc.eval db = [[[.num 3]], [[.num 1], [.num 2], [.num 2]], [[.num 3]]] := by decide

#guard Id.run do
  let some r := opt.optimize { request .exact true with plan := sharedSrc } | return false
  return r.plan.roots == [0, 1, 0] &&
    r.execute db == sharedSrc.eval db &&
    r.plan.validate sources == sharedSrc.validate sources

end SummonDB.Tests.Coverage.ColH3GeospatialIndex
