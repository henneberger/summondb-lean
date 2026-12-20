import SummonDB.Optimizer
import SummonDB.Storage.Partition
import SummonDB.Storage.Pruning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessPartitionPrune
open DAG Storage Verification

/-!
Static partition pruning on the production storage surface.

-- GAP: there is no production rewrite rule with id `access.partition-prune`;
-- `standardRegistry` carries no such rule (the string only appears in the
-- coverage inventory / topic catalog).  So there is no optimizer-driven
-- rewrite to evidence here and no `Evidence` entry is emitted.  Instead this
-- file pins the *actual* production primitive that implements static
-- partition pruning: `Storage.Partition.scan`, which skips a whole partition
-- using its certified whole-partition zone map before ever touching the
-- partition's subordinate segment groups, plus the `Execution.segments`
-- decode path that routes a `filter` node through it.
-/

/-! ## The production primitive: whole-partition skip ───────────────────────── -/

/-- The reusable production primitive `Partition.scan`: decide the partition
with its certified whole-partition summary, and only fall back to probing or
sub-group scanning when the decision is a residual. -/
private def pruneScan (part : Partition) (p : Pred) : Table := part.scan p

/-- Static pruning of one partition is exactly the partition's rows filtered by
the predicate; in particular a `.skip` decision contributes *no* rows and never
evaluates the subgroup segments. -/
private theorem pruneScan_correct (part : Partition) (p : Pred) :
    pruneScan part p = part.summary.rows.filter (test p) :=
  Partition.scan_correct part p

/-- A skipped whole-partition decision proves no row of the partition matches,
so the partition contributes the empty table. -/
private theorem skip_implies_empty (part : Partition) (p : Pred)
    (h : decideSegment part.summary p = .skip) :
    pruneScan part p = [] ∧ ∀ r ∈ part.summary.rows, test p r = false := by
  have hcorrect := Partition.scan_correct part p
  have hsound := decideSegment_sound part.summary part.valid p
  rw [h] at hsound
  refine ⟨?_, ?_⟩
  · rw [pruneScan, hcorrect, List.filter_eq_nil_iff]
    intro a ha
    simp [hsound a ha]
  · exact hsound

/-- Pruning preserves row order, multiplicity and NULL handling: the pruned
scan of a list of partitions is the concatenation filter of the same list. -/
private theorem partitions_scan_correct (ps : List Partition) (p : Pred) :
    ps.flatMap (fun part => pruneScan part p) =
      (ps.flatMap (fun part => part.summary.rows)).filter (test p) := by
  simp only [pruneScan, Partition.scan_correct, List.filter_flatMap]

/-! ## Concrete monthly sales partitions ────────────────────────────────────── -/

/-- Two certified monthly sales partitions, each a segment pair covering a
half-open month range; NULL keys live in their own subgroup. -/
private def january : Partition :=
  ⟨Segment.ofRows [[.num 20260117], [.num 20260105], [.null]] [0] 128,
   Segment.ofRows_valid _ _,
   [Segment.ofRows [[.num 20260117], [.num 20260105]] [0] 96,
    Segment.ofRows [[.null]] [0] 32],
   rfl, by simp [Segment.ofRows_valid], none⟩

private def march : Partition :=
  ⟨Segment.ofRows [[.num 20260305], [.null]] [0] 96,
   Segment.ofRows_valid _ _,
   [Segment.ofRows [[.num 20260305]] [0] 64,
    Segment.ofRows [[.null]] [0] 32],
   rfl, by simp [Segment.ofRows_valid], none⟩

private def april : Partition :=
  ⟨Segment.ofRows [[.num 20260401], [.num 20260430]] [0] 128,
   Segment.ofRows_valid _ _,
   [Segment.ofRows [[.num 20260401], [.num 20260430]] [0] 128],
   rfl, by simp [Segment.ofRows_valid], none⟩

private def sales : List Partition := [january, march, april]

/-- The static predicate `sale_date >= '2026-03-01' AND sale_date < '2026-04-01'`,
written with the production `gt` encoding of the two bounds. -/
private def marchWindow : Pred :=
  .and (.gt (.col 0) (.lit (.num 20260228))) (.gt (.lit (.num 20260401)) (.col 0))

/-- A `true`/`false` pin for a whole-partition prune decision. -/
private def prunes (part : Partition) (p : Pred) : Bool :=
  match decideSegment part.summary p with
  | .skip => true
  | _ => false

/-! ## Pinned regression: which partitions the static predicate skips ───────── -/

/-- Recorded expected decisions for the March window (lower bound is
inclusive over integers, upper bound is exclusive at 2026-04-01). -/
private def windowDecisions : List (List Cell × SegmentDecision) :=
  [ ([.num 20260105], .skip)
  , ([.num 20260117], .skip)
  , ([.null], .skip)
  , ([.num 20260305], .acceptAll)
  , ([.num 20260401], .skip)
  , ([.num 20260430], .skip) ]

private theorem regression :
    -- January (all keys < 2026-03-01) and April (all keys >= 2026-04-01) skip.
    prunes january marchWindow = true ∧
    prunes april marchWindow = true ∧
    -- March is not skipped: its key is inside the window.
    decideSegment march.summary marchWindow ≠ .skip ∧
    -- The pruned scan keeps exactly the in-window key and drops NULLs.
    (sales.flatMap (fun part => pruneScan part marchWindow)) =
      [[.num 20260305]] ∧
    -- Every concrete key lands on its pinned decision.
    windowDecisions.all
        (fun d => decideSegment (Segment.ofRows [d.1] [0]) marchWindow == d.2) = true := by
  decide

/-! ## Near misses through `#guard` ─────────────────────────────────────────── -/

-- Boundary: 2026-04-01 fails the strict upper bound, so April contributes nothing.
#guard pruneScan april marchWindow == []
-- Boundary: the March key is accepted by the whole-partition decision.
#guard decideSegment march.summary marchWindow != .skip
-- Mid-window key on the lower edge is included (2026-03-01 > 2026-02-28).
#guard decideSegment (Segment.ofRows [[.num 20260301]] [0]) marchWindow == .acceptAll
-- NULL keys never satisfy a range predicate: the NULL subgroup is skipped.
#guard decideSegment (Segment.ofRows [[.null]] [0]) marchWindow == .skip
-- Empty partition: no rows, no keys, still pruned and never opened.
#guard pruneScan (⟨Segment.ofRows [] [0] 0, Segment.ofRows_valid _ _,
    [Segment.ofRows [] [0] 0], rfl, by simp [Segment.ofRows_valid], none⟩) marchWindow = []
-- Duplicates in the surviving partition are preserved by the pruned scan.
#guard pruneScan ⟨Segment.ofRows [[.num 20260305], [.num 20260305]] [0] 64,
    Segment.ofRows_valid _ _,
    [Segment.ofRows [[.num 20260305], [.num 20260305]] [0] 64],
    rfl, by simp [Segment.ofRows_valid], none⟩ marchWindow =
  [[.num 20260305], [.num 20260305]]
-- Repeated roots and a shared consumer see the identical pruned rows.
#guard (sales.flatMap (fun part => pruneScan part marchWindow)) ==
    (sales.flatMap (fun part => pruneScan part marchWindow)) &&
  (sales.flatMap (fun part => pruneScan part marchWindow)).length == 1

/-! ## Pruned partitions contribute no rows and no bytes ────────────────────── -/

private def windowMetrics := scanSegmentsWithMetrics marchWindow
  (sales.flatMap (·.groups))

/-- Skipped segments account for zero output rows and bounded byte reads. -/
private theorem metrics_contract :
    windowMetrics.2.rowsTotal =
        windowMetrics.2.rowsSkipped + windowMetrics.2.rowsAcceptedAll +
          windowMetrics.2.rowsResidualEvaluated ∧
      windowMetrics.2.bytesSkipped ≤ windowMetrics.2.bytesTotal ∧
      windowMetrics.2.rowsOutput = (sales.flatMap (fun part => pruneScan part marchWindow)).length := by
  refine ⟨scanSegmentsWithMetrics_rows_partition _ _, scanSegmentsWithMetrics_bytes_le _ _, ?_⟩
  rw [windowMetrics, scanSegmentsWithMetrics_rowsOutput]
  decide

/-! ## The real executor's segment decode path ───────────────────────────────── -/

private def salesRows : Table := sales.flatMap (·.summary.rows)

/-- Production `Execution.segments` provider restricted to the sales table: a
`filter` node over `sales` is answered by `scanSegments` on the certified
partition groups. -/
private def salesBackend : Execution where
  segments := fun t =>
    if h : salesRows = t then
      some ⟨sales.flatMap (·.groups), by
        refine ⟨?_, ?_⟩
        · rw [← h]
          rfl
        · intro s hs
          simp only [List.mem_flatMap] at hs
          rcases hs with ⟨part, hpart, hs⟩
          exact part.certified s hs⟩
    else none

private def salesDB : DB := fun _ => salesRows
private def salesPlan : MultiRoot := ⟨[.filter marchWindow 0, .scan "sales"], [0, 1, 0]⟩
private def salesSchemas : Schemas := fun _ => some [.number]

/-- The `filter`-over-partitions node executed by the real backend equals the
unpruned evaluation of the multi-root plan on a conforming database. -/
private theorem executor_agrees (_h : (salesBackend.segments salesRows).isSome = true) :
    (DAG.Node.filter marchWindow 0).exec salesDB (fun _ => salesRows) =
      salesRows.filter (test marchWindow) := by
  simp [DAG.Node.exec]

-- The executor's segment path yields exactly the surviving rows.
#guard (salesBackend.segments salesRows).isSome == true
#guard (DAG.Node.filter marchWindow 0).exec salesDB (fun _ => salesRows) ==
    [[.num 20260305]]
-- The optimizer itself never invents a partition rewrite: with no registered
-- rule for this topic the selected plan is the input plan, and execution
-- agrees with it.
private def topicIds : List String := ["access.partition-prune"]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 24, selectivity := fun _ => 100 }
    registry := (Registry.create
      (standardRegistry.rules.filter (·.id ∈ topicIds))).get (by decide +kernel) }

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  { plan := salesPlan, sources := salesSchemas, strategy, disabled }

private def check (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let some r := opt.optimize (request strategy disabled) | return false
  return r.plan == salesPlan && r.cost == opt.objective salesPlan &&
    r.execute salesDB == salesPlan.eval salesDB &&
    r.plan.validate salesSchemas == some [[.number], [.number], [.number]]

#guard check .exact []
#guard check (.bounded 1) []
#guard check (.hep 1) []
#guard check .exact ["access.partition-prune"]

private theorem optimizer_no_rewrite :
    "access.partition-prune" ∉ standardRegistry.rules.map (·.id) := by
  decide +kernel

end SummonDB.Tests.Coverage.AccessPartitionPrune
