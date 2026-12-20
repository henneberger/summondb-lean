import SummonDB.Storage.Packed
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
Columnar I/O range coalescing (topic `col.io-coalesce`).

-- GAP: no registered optimizer rule, production or family, plans columnar I/O
   range coalescing: the storage family is exactly the two PREWHERE-ordering
   rules built on the `prewhereRank` column-priority model, so the optimizer
   cannot plan or price coalescing and no cheaper plan is claimed here. The
   closest REAL production primitive is the certified payload-range planner of
   the packed columnar access path (`SummonDB.Storage.PackedIndex`): `ranges`
   coalesces the selected payload positions of a projected column into byte
   spans under a hole budget, and `gatherParts` performs those coalesced reads —
   one `Task` per span when parallel — while preserving source order. This module
   pins that contract and therefore registers no `Evidence`.
-/

namespace SummonDB.Tests.Coverage.ColIoCoalesce
open DAG Storage Verification

/-- Coalescing hole budget of the fixture: two discarded byte positions. -/
private def gap : Nat := 2

/-- Independent expectation for the fixture positions `0, 2, 3, 5`: a two-position
    hole budget merges all of them into one range, discarding the unselected
    positions `1` and `4` in memory. -/
private def expectedSpans : List PackedIndex.Span := [⟨0, 5, [5, 3, 2, 0]⟩]

/-- One position short of the budget: `5` lies two bytes past `3`, so it splits
    off into its own request. -/
private def expectedSplit : List PackedIndex.Span := [⟨0, 3, [3, 2, 0]⟩, ⟨5, 5, [5]⟩]

/-- A zero hole budget never merges: one request per selected position. -/
private def expectedNoMerge : List PackedIndex.Span :=
  [⟨0, 0, [0]⟩, ⟨2, 2, [2]⟩, ⟨3, 3, [3]⟩, ⟨5, 5, [5]⟩]

/-- Surviving row groups with their projected column pages: one shared scan is
    supplied twice, one part is empty, one part carries a NULL payload cell, and
    one part's whole payload coalesces into a single range. -/
private def sharedTable : Table := [[1], [.null], [4], [4], [5]]

private def parts : List Table :=
  [sharedTable, [], [[9], [9], [.null]], [[1], [2], [3], [4], [5], [6]]]

private def allRows : Table := parts.flatten

private def p : Pred := .gt (.col 0) (.lit 2)

private def proj : List Expr := [.col 0]

/-- Positions of each part that survive `p`, written out by hand. -/
private def survivors : List (List Nat) := [[2, 3, 4], [], [0, 1], [2, 3, 4, 5]]

/-- Independent expectation of the ranges planned per part under this budget;
    the empty part plans no request at all. -/
private def expectedSpansPerPart : List (List PackedIndex.Span) :=
  [[⟨2, 4, [4, 3, 2]⟩], [], [⟨0, 1, [1, 0]⟩], [⟨2, 5, [5, 4, 3, 2]⟩]]

/-- Independent expectation of the rows the coalesced reads must deliver. -/
private def expectedRows : Table :=
  [[4], [4], [5], [9], [9], [3], [4], [5], [6]]

/-- The ordinary logical answer for the same plan, computed without spans. -/
private def logicalRows : Table :=
  (parts.map (fun t => (t.filter (test p)).map (project proj))).flatten

/-- Positions surviving `p` inside a part, computed by the plain filter. -/
private def selectedOf (t : Table) : List Nat :=
  t.zipIdx.filterMap fun e => if test p e.1 then some e.2 else none

/-- Every planned range stays inside the payload it was planned for and is never
    inverted. -/
private def spansFit : List Table → Bool
  | [] => true
  | t :: ts => (PackedIndex.ranges gap (selectedOf t)).all
        (fun s => decide (s.first ≤ s.last) && decide (s.last < t.length)) &&
      spansFit ts

/-- Span identity is the selected position vector, independent of the range
    shape, so hole bytes inside a range are never part of the identity. -/
private def idsOf (spans : List PackedIndex.Span) : List (List Nat) :=
  spans.map (fun s => s.idsRev.reverse)

/-- A range list is a faithful coalescing of `ids` when it reproduces exactly the
    selected positions in order, each framed inside its own range. -/
private def coverCheck (spans : List PackedIndex.Span) (ids : List Nat) : Bool :=
  (idsOf spans).flatten == ids &&
  (spans.zip (idsOf spans)).all (fun e =>
    e.1.first ≤ e.1.last && e.2.all fun i => e.1.first ≤ i && i ≤ e.1.last)

/-- The fixture's own per-part planning agrees with the independent expectation. -/
private def planCheck : Bool :=
  (parts.zip (survivors.zip expectedSpansPerPart)).all (fun e =>
    PackedIndex.ranges gap e.2.1 == e.2.2 && coverCheck e.2.2 e.2.1)

/-- Near misses that must be rejected: a claim including a position the predicate
    never selected, one dropping a selected position, and one reordering them. -/
private def nearMisses : Bool :=
  coverCheck (PackedIndex.ranges gap [0, 2, 3, 5]) [0, 2, 3, 4] ||
  coverCheck (PackedIndex.ranges gap [0, 2, 3, 5]) [0, 2, 3] ||
  coverCheck (PackedIndex.ranges gap [0, 2, 3, 5]) [0, 2, 5, 3]

set_option maxHeartbeats 1000000 in
theorem ranges_shape :
    PackedIndex.ranges gap [0, 2, 3, 5] = expectedSpans ∧
    PackedIndex.ranges 1 [0, 2, 3, 5] = expectedSplit ∧
    PackedIndex.ranges 0 [0, 2, 3, 5] = expectedNoMerge ∧
    PackedIndex.ranges gap [] = [] ∧
    PackedIndex.ranges gap [3] = [⟨3, 3, [3]⟩] ∧
    planCheck = true ∧
    nearMisses = false := by decide

/-- A larger hole budget can only merge ranges of a fixed position list, never
    split one, so coalescing never increases the number of reads. -/
theorem ranges_budget_monotone :
    ∀ (ids : List Nat),
      (PackedIndex.ranges 0 ids).length ≥ (PackedIndex.ranges 1 ids).length ∧
      (PackedIndex.ranges 1 ids).length ≥ (PackedIndex.ranges gap ids).length := by
  decide

/-- Read count: with a budget of two the nine selected positions of the fixture
    need three requests in total, while a zero budget needs one per position and a
    budget of one needs four; the standalone list goes from four requests down to
    one. -/
theorem coalescing_read_count :
    (survivors.map (fun ids => (PackedIndex.ranges gap ids).length)).sum = 3 ∧
    (survivors.map (fun ids => (PackedIndex.ranges 0 ids).length)).sum =
      (survivors.map List.length).sum ∧
    (survivors.map (fun ids => (PackedIndex.ranges 1 ids).length)).sum = 4 ∧
    (PackedIndex.ranges gap [0, 2, 3, 5]).length + 3 = [0, 2, 3, 5].length := by decide

/-- The coalesced read path returns exactly the logical filter/project result:
    discarded hole bytes are never exposed, and source order, multiplicities,
    NULLs and independently empty parts all survive. One task per range when
    parallel, sequential otherwise. -/
theorem gather_exact :
    PackedIndex.gatherParts true gap parts p proj = expectedRows ∧
    PackedIndex.gatherParts false gap parts p proj = expectedRows ∧
    expectedRows = logicalRows ∧
    ((parts.map selectedOf) == survivors) ∧
    spansFit parts = true ∧
    spansFit (parts ++ [[1], [2]]) = false ∧
    expectedRows ≠ allRows := by decide

/-- All-database statement for the production gather: it is exactly the logical
    filter/project applied part by part, for every predicate and every projection
    expression list, and the parallel schedule is observationally identical to
    the sequential one. -/
theorem gather_all_db :
    PackedIndex.gatherParts true gap parts p proj = logicalRows ∧
    ∀ (p' : Pred) (es : List Expr),
      PackedIndex.gatherParts true gap parts p' es =
        (parts.map (fun t => (t.filter (test p')).map (project es))).flatten := by
  refine ⟨by decide, ?_⟩
  intro p' es
  rw [PackedIndex.gatherParts_eq (parallel := true) gap parts p' es,
    PackedIndex.gatherParts_eq (parallel := false) gap parts p' es]

/-- Boundary predicates over the same coalesced plan: with an always-false
    predicate no payload position is read at all, with an always-true predicate
    every position of every part is read. -/
theorem gather_boundary_predicates :
    PackedIndex.gatherParts true gap parts (.const false) proj = [] ∧
    PackedIndex.gatherParts true gap parts (.const true) proj =
      allRows.map (project proj) ∧
    PackedIndex.gatherParts true gap parts (.const true) proj ≠
      PackedIndex.gatherParts true gap parts p proj := by decide

/-- Shared consumers: the same columnar scan feeding two projected roots and a
    plain root keeps its rows, duplicate roots included, and each root is
    positionally typed. -/
private def consumerNodes : Graph :=
  [.calc p proj 0, .calc (.gt (.col 0) (.lit 4)) proj 0, .scan "t"]

private def consumerPlan : MultiRoot := ⟨consumerNodes, [0, 1, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def consumerDB : DB := fun _ => sharedTable

private def expectedOutputs : List Table :=
  [[.num 4], [.num 4], [.num 5], [.num 5], [.num 5], [.num 5],
   sharedTable, [.num 4], [.num 4], [.num 5], [.num 5], [.num 5], [.num 5]]

/-- Exact optimizer over `storageRules` only: the storage family plans no
    coalescing, so the selected plan is the input plan. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 5 },
    registry := (Registry.create storageRules).get (by decide) }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := consumerPlan, sources, strategy }

theorem consumer_exec_eq :
    consumerPlan.validate sources = some [[.number], [.number], [.number]] ∧
    consumerPlan.eval consumerDB = expectedOutputs ∧
    expectedOutputs ≠ consumerPlan.graph.map (fun _ => []) ∧
    consumerPlan.roots.length = 4 ∧
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy))
      (backend : Execution),
      r.plan.validate (request strategy).sources =
          consumerPlan.validate (request strategy).sources ∧
      r.execute consumerDB backend = expectedOutputs ∧
      List.Forall₂ Table.Conforms (r.execute consumerDB backend) r.input.schemas) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro strategy r backend
  refine ⟨r.typed, ?_, r.execute_typed (by decide) backend⟩
  rw [r.execute_correct consumerDB backend]
  exact (by decide : consumerPlan.eval consumerDB = expectedOutputs)

/-- The registered storage family is exactly the two PREWHERE-ordering rules, so
    nothing in it plans this coalescing: the modeled cost stays at the unpriced
    baseline of the input plan for every search strategy. -/
theorem storage_family_has_no_coalescing_rule :
    storageRules.map (·.id) = ["storage.prewhere-order", "storage.calc-prewhere-order"] ∧
    storageRules.length = 2 ∧
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy)),
      r.input.schemas = [[.number], [.number], [.number]] ∧
      r.cost = opt.objective consumerPlan r.policy) := by
  refine ⟨by decide, by decide, ?_⟩
  intro strategy r
  exact ⟨by decide, r.priced⟩

/-- End-to-end optimizer check over the four search strategies on the shared-scan
    plan: the input plan is retained, all four roots evaluate to the expected
    tables, the modeled cost stays at the input baseline, and the multi-root
    schema list is unchanged in length and order. -/
private def runPlan (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan == consumerPlan &&
    r.execute consumerDB {} == expectedOutputs &&
    r.cost == opt.objective consumerPlan &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard runPlan .exact
#guard runPlan (.bounded 1)
#guard runPlan (.hep 1)
#guard runPlan (.bounded 0)

#guard PackedIndex.ranges gap [0, 2, 3, 5] == expectedSpans
#guard PackedIndex.ranges 1 [0, 2, 3, 5] == expectedSplit
#guard PackedIndex.ranges 0 [0, 2, 3, 5] == expectedNoMerge
#guard PackedIndex.ranges gap [] == []
#guard planCheck
#guard !nearMisses
#guard spansFit parts
#guard !spansFit (parts ++ [[1], [2]])
#guard (parts.map selectedOf) == survivors
#guard PackedIndex.gatherParts true gap parts p proj == expectedRows
#guard PackedIndex.gatherParts false gap parts p proj == expectedRows
#guard PackedIndex.gatherParts true gap parts (.const false) proj == []
#guard PackedIndex.gatherParts true gap parts (.const true) proj ==
  allRows.map (project proj)
#guard consumerPlan.eval consumerDB == expectedOutputs
#guard consumerPlan.validate sources == some [[.number], [.number], [.number]]

end SummonDB.Tests.Coverage.ColIoCoalesce
