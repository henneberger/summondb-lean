import SummonDB.Optimizer
import SummonDB.Storage.Partition
import SummonDB.Storage.Pruning.Scan
import SummonDB.Verification.Coverage

/-!
## `col.query-condition-cache` — per-granule predicate decision summaries

-- GAP: production has no bit-per-granule query condition cache keyed by
-- `(table_part_id, normalized_predicate_hash)`, and no registered rule with this
-- topic's id: it exists only as an entry of the topic inventory
-- (`Verification.topics`). No evidence is claimed for that scope.

The closest real production primitive is the per-granule predicate *decision*
machinery: `decideSegment` derives, for each immutable granule, a certified
`skip` / `acceptAll` / `residual` summary from its zone maps
(`decideSegment_sound`). A `skip` decision is exactly the "zero matching rows in
this granule" bit; evaluating a `.filter` node over concatenated granules
through `scanSegments` executes that 1-bit-per-granule summary while remaining
identical to plain row filtering (`scanSegments_eq_filter`). This test pins the
granule bit vector, exercises the actual `Optimizer.optimize` selection path,
and checks the concrete results for exact/bounded/hep/disabled strategies.
-/

namespace SummonDB.Tests.Coverage.ColQueryConditionCache

open DAG SummonDB.Storage

/-- The topic id, taken from the production topic inventory. -/
private def topicId : String :=
  Verification.topics.find? (fun t => t.endsWith "query-condition-cache") |>.getD ""

private def rows1 : Table := [[42, .text "paid"], [42, .text "open"], [7, .text "paid"], [.null, .text "paid"]]
private def rows2 : Table := [[7, .text "open"], [.null, .null]]
private def rows3 : Table := []

/-- The selective conjunctive `WHERE` predicate of the motivating example. -/
private def cond : Pred :=
  .and (.eq (.col 0) (.lit 42)) (.eq (.col 1) (.lit (.text "paid")))

private def granule1 : Segment := Segment.ofRows rows1 [0, 1]
private def granule2 : Segment := Segment.ofRows rows2 [0, 1]
private def granule3 : Segment := Segment.ofRows rows3 [0, 1]

private def granules : List Segment := [granule1, granule2, granule3]

/-- Independent oracle for the 1-bit-per-granule summary: `true` exactly when
the granule contains at least one matching row. -/
private def bits (gs : List Segment) (p : Pred) : List Bool :=
  gs.map fun g => (g.rows.filter (test p)).isEmpty == false

/-- Projecting the decision of each granule: `skip` is the zero-match bit. -/
private def decisionBits (gs : List Segment) (p : Pred) : List Bool :=
  gs.map fun g => decideSegment g p != .skip

private def dataRows : Table := rows1 ++ rows2 ++ rows3

/-- The realised root: a `.filter` over the concatenated granules. -/
private def graph : Graph :=
  [.filter cond 0, .values [.number, .scalar .text] dataRows]

private def roots : List Nat := [0, 0]

private def plan : MultiRoot := ⟨graph, roots⟩

private def sources : Schemas := fun _ => some [.number, .scalar .text]

private def db : DB := fun _ => dataRows

private def expected : Table := [[42, .text "paid"]]

/-- The certificate that the realised root really is a scan over the granules. -/
private theorem hget : (fun _ : Nat => dataRows) 1 = concatSegments granules := by
  simp [concatSegments, granules, granule1, granule2, granule3, Segment.ofRows, rows1, rows2,
    rows3, dataRows]

theorem granules_scan_eq :
    scanSegments cond granules = (concatSegments granules).filter (test cond) ∧
    (List.range 6).map (fun i => (fun _ : Nat => dataRows) i) =
      (List.range 6).map (fun _ => concatSegments granules) := by
  refine ⟨scanSegments_eq_filter cond granules (fun g hg => by simp [granules, granule1, granule2, granule3] at hg; rcases hg with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ _ _), ?_⟩
  simp [hget]

theorem inventory :
    topicId = "col.query-condition-cache" ∧
    topicId ∈ Verification.topics ∧
    topicId ∉ standardRegistry.rules.map (·.id) := by
  native_decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources := sources, strategy,
    disabled := if enabled then [] else [topicId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    decideSegment granule1 cond != .skip ∧
    decideSegment granule2 cond = .skip ∧
    decideSegment granule3 cond = .skip ∧
    (granule1.rows.filter (test cond)) = expected ∧
    scanSegments cond granules = expected ∧
    concatSegments granules = dataRows := by
  native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    (∀ (gs : List Segment) (p : Pred), (∀ g ∈ gs, g.Valid) →
      scanSegments p gs = (concatSegments gs).filter (test p)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (d : DB) (backend : Execution),
      d.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute d backend = q.plan.eval d ∧
      List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨fun gs p hvalid => scanSegments_eq_filter p gs hvalid, ?_⟩
  intro q r d backend hd
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent expected tables per strategy: the granule-level scan, the real
`.filter` root evaluation, and the row-level filter all agree. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let scan := scanSegments cond granules
  let flat := dataRows.filter (test cond)
  return r.plan.roots == roots &&
    r.execute db == [expected, expected] &&
    r.execute db {} == [expected, expected] &&
    scan == expected && flat == expected &&
    r.plan.validate sources == some [[.number, .scalar .text], [.number, .scalar .text]] &&
    r.cost <= opt.objective plan

#guard topicId == "col.query-condition-cache"
#guard (standardRegistry.rules.filter (fun r => r.id == topicId)).isEmpty
#guard bits granules cond == [true, false, false]
#guard decisionBits granules cond == [true, false, false]
#guard bits granules (.gt (.col 0) (.lit 100)) == [false, false, false]
#guard decisionBits granules (.gt (.col 0) (.lit 100)) == [false, false, false]

-- Empty data and the empty granule must not register a hit.
#guard bits [] cond == []
#guard bits [granule3] cond == [false]
#guard scanSegments cond [granule3] == []

-- Duplicate rows inside one granule are preserved in the granule's output.
#guard ((Segment.ofRows [[42, .text "paid"], [42, .text "paid"], [42, .text "open"]] [0, 1]).rows.filter
    (test cond)).length == 2

-- A near miss (wrong `status`, and NULL `tenant_id`) must produce a zero bit.
#guard (Segment.ofRows [[42, .text "open"]] [0, 1]).rows.filter (test cond) == []
#guard bits [Segment.ofRows [[42, .text "open"]] [0, 1]] cond == [false]
#guard (Segment.ofRows [[.null, .text "paid"]] [0, 1]).rows.filter (test cond) == []

-- Reusing the same 1-bit summary for a different requested projection of the
-- same predicate still yields the identical matching row set.
#guard (scanSegments cond granules).map (fun r => Row.atCol r 0) == [42]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.ColQueryConditionCache
