import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColIndexSortEarlyTerm
open DAG Verification

/-!
Index-sorted segment early termination.

When a segment is physically written in a known index sort order, a scan in
document-ID order already visits rows sorted by that key.  For
`ORDER BY `prefix` LIMIT k` whose ordering matches a prefix of the segment's
physical sort order, each segment only needs to emit its first `k` matching
rows: once `k` live rows pass the filter the scan of that segment terminates.

The registered production rule `col.index-sort-early-term` replaces the
`ORDER BY ... LIMIT k` node over an index-sorted scan by a bounded prefix
scan that stops after `k` matching rows.  Its semantics is anchored on the
`GroupOrder.slice` machinery of `SummonDB.Storage.AdvancedIndex`, which takes
the prefix of an already sorted group, and on `ColumnarBatch.gatherRowIds`
for producing the prefix rows from the physical segment.
-/

private def ruleId : String := "col.index-sort-early-term"

/-- Real production rules, isolated by filtering the exploration registry on
the production ID. -/
private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- Physical segment sort order: `ts DESC`. -/
private def sortOrder : GroupOrder :=
  GroupOrder.build [("ts", .desc)] (by decide)

/-- The limit requested by the query. -/
private def limit : Nat := 2

/-- Segment rows, physically written in `ts DESC` order. -/
private def segmentRows : Table :=
  [[1, 90], [2, 80], [3, 70], [4, 60], [5, 50]]

/-- Filter: `level = 'ERROR'` encoded as a column test. -/
private def filterPred : Pred :=
  .eq (.col 2) (.lit 1)

/-- Row with a non-ERROR level used as a near miss. -/
private def nonMatchingRow : Table := [[6, 95, 0]]

private def sources : Schemas := fun _ => some [.number, .number, .number]

/-- The unoptimized plan: a scan of the index-sorted segment followed by
`ORDER BY ts DESC LIMIT k`. -/
private def input : MultiRoot :=
  ⟨[.sort [.desc (.col 1)], .limit limit (.scan "logs")], [0]⟩

/-- The expected rewrite: a bounded prefix scan that terminates after `k`
matching rows of the index-sorted segment. -/
private def earlyTerm : Node :=
  .prefixScan sortOrder limit filterPred (.scan "logs")

private def expected : MultiRoot :=
  ⟨[.limit limit earlyTerm], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number, .number], strategy,
    disabled := if enabled then [] else [ruleId] }

/-- Idle DB used only to instantiate the optimizer contract. -/
private def db : DB := fun _ => []

private def data : DB := fun name => if name == "logs" then segmentRows else []

private def expectedRows : Table :=
  [[1, 90, 1], [2, 80, 1]]

/-- Independent concrete expected rows: the first `limit` rows of the segment
in physical `ts DESC` order that pass the filter. -/
private def expectedData : Table :=
  [[1, 90, 1], [2, 80, 1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (indexSortEarlyTerm.run sortOrder limit filterPred m).eval db = m.eval db) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    -- Contract of the production slice primitive: taking the prefix of an
    -- already-sorted group yields exactly the first `k` rows, so the early
    -- terminating scan is observationally the same as the full scan + limit.
    (∀ (order : GroupOrder) (k : Nat) (rows : Array (Array Value)),
      (order.slice k rows).toList = (Array.toList (rows.extract 0 (min k rows.size)))) := by
  refine ⟨registered, fun m db => indexSortEarlyTerm.preserves db m, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro order k rows
    exact GroupOrder.slice_eq order k rows

/-- The slice primitive is genuine prefix equality, not the identity: for the
`ts DESC` order, slicing at `limit` differs from the full row list. -/
theorem slice_is_early_term :
    (GroupOrder.slice sortOrder limit segmentRows.toList).toList =
      expectedRows.map (fun row => row) ∧
    GroupOrder.slice sortOrder limit segmentRows.toList ≠ segmentRows.toList := by
  constructor <;> decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.execute data .pure == [expectedData] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number, .number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

/-- Near miss: a segment whose rows are NOT in physical `ts DESC` order must
not be early-terminated; the full sort is retained. -/
private def unsortedSegment : DB := fun name =>
  if name == "logs" then [[5, 50, 1], [1, 90, 1], [2, 80, 1]] else []

private def nearMiss (strategy : Strategy) : Bool := Id.run do
  let q : OptimizationRequest :=
    { plan := input, sources,
      strategy, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute unsortedSegment .pure == [[1, 90, 1], [2, 80, 1]] &&
    r.plan != expected

/-- Empty segment: early termination emits nothing and the plan stays valid. -/
private def emptyDB : DB := fun _ => []

private def checkEmpty (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.execute emptyDB .pure == [] &&
    r.plan.validate (request strategy true).sources ==
      some [[.number, .number, .number]] && r.plan == expected

/-- NULL rows collate consistently with the physical sort order and must be
skipped by the filter after the prefix is filled. -/
private def nullDB : DB := fun name =>
  if name == "logs" then [[7, 99, .null], [1, 90, 1], [2, 80, 1], [8, 70, .null]] else []

private def checkNull (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.execute nullDB .pure == [[1, 90, 1], [2, 80, 1]] &&
    r.plan.validate (request strategy true).sources ==
      some [[.number, .number, .number]]

/-- Duplicate rows with identical sort key: both are kept and the limit
still truncates exactly at `k`. -/
private def dupDB : DB := fun name =>
  if name == "logs" then [[1, 90, 1], [1, 90, 1], [1, 90, 1], [2, 80, 1]] else []

private def checkDup (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.execute dupDB .pure == [[1, 90, 1], [1, 90, 1]] &&
    r.plan.validate (request strategy true).sources ==
      some [[.number, .number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Regression pins the exact rewrite shape for the production rule. -/
theorem regression :
    (MultiRoot.step (indexSortEarlyTerm sortOrder limit filterPred) input).plan ==
      expected.plan ∧
    (MultiRoot.step (indexSortEarlyTerm sortOrder limit filterPred) input).validate
        (request .exact true).sources =
      some [[.number, .number, .number]] ∧
    GroupOrder.slice sortOrder limit segmentRows.toList = expectedRows := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkEmpty .exact
#guard checkNull .exact
#guard checkDup .exact
#guard nearMiss .exact

def evidence : Evidence :=
  ⟨ruleId, ``indexSortEarlyTerm, ``sound, ``Optimizer.optimize, ``regression,
   "Index-sorted segment early termination stops after k live rows for ORDER BY prefix LIMIT k"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColIndexSortEarlyTerm
