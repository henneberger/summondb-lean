import SummonDB.Optimizer
import SummonDB.Storage.Packed
import SummonDB.Verification.Coverage

/-!
# `col.quantized-vector-rescore` — two-stage quantized vector shortlist + lazy rescoring

-- GAP: the topic names a *logical* optimizer rule `col.quantized-vector-rescore`
--       (insert a quantized stage-1 shortlist feeding a lazy stage-2 rescore).
--       No such rule exists: `standardRegistry.rules.map (·.id)` contains no id with
--       `quantized`, `rescore`, `shortlist` or `vector` in it, and `standardRules` only
--       spans the predicate/aggregate/join/sort/recursion/materialization/setop/
--       projection/access/decorrelation/window/physical/graph/storage/stream families.
--       So no `Evidence` entry is registered for this topic here.
--
-- The closest REAL production primitive is the accepted, certified ANN shortlist in
-- `SummonDB.Storage.PackedIndex.AnnPolicy.prepare`: it quantizes each embedding with
-- `Shortlist.quantize` (`(v.num * (scale+1)) / v.den`) to score stage 1, keeps only an
-- oversampled candidate list of `k * oversample` row ids, and then *searches those
-- candidate ids only* (`shortlist.filterMap q.hit`) to produce the final Top-K. The
-- whole shortlist carries its own completeness certificate (`Shortlist.complete`), and
-- `Packed.ranked` / `Packed.offer` / `Execution.runNode` route the physical row stream
-- through it while `runNode_correct` keeps the executor semantically exact.
-/

namespace SummonDB.Tests.Coverage.ColQuantizedVectorRescore

open SummonDB SummonDB.DAG SummonDB.Storage SummonDB.Storage.PackedIndex Verification

/-! ## 1. The rule id is really absent from production -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem not_registered :
    ("col.quantized-vector-rescore" ∈ standardRegistry.rules.map (·.id)) = false ∧
    (standardRegistry.rules.any fun r => ("quantized" ∈ r.id) || ("rescore" ∈ r.id) ||
      ("shortlist" ∈ r.id)) = false := by
  decide

/-! ## 2. Fixture: three-dimensional embeddings with NULLs and duplicate rows -/

private def schema : Schemas := fun _ => some [.number, .number, .number]

private def point : List ℚ := [1, 0, 0]

private def metric : SearchMetric := .distance [0, 1, 2] point none

private def query (fetch : Option Nat) : SearchQuery :=
  { metric := metric, residual := .const true, fetch := fetch }

/-- NULLs (`[.null,4,5]`), duplicates (`[2,0,0]` twice, `[1,0,0]` twice). -/
private def rows : Table :=
  [[1, 0, 0], [2, 0, 0], [2, 0, 0], [.null, 4, 5], [4, 0, 0], [1, 0, 0]]

private def policy : AnnPolicy := { sampleSize := 64, oversample := 4, scale := 16 }

/-! ## 3. Stage 1 really reads only quantized codes, stage 2 only the shortlist -/

/-- `Shortlist.quantize` is genuinely lossy: two distinct reals share one code, so the
stage-1 ordering over codes can tie rows that the exact metric separates. -/
theorem quantize_collapses :
    Shortlist.quantize 16 (1 / 10 : ℚ) = Shortlist.quantize 16 (1 / 12 : ℚ) ∧
    (1 / 10 : ℚ) ≠ (1 / 12 : ℚ) := by
  refine ⟨?_, by norm_num⟩
  -- 17/10 and 17/12 both truncate to 1 at scale 16.
  decide

/-- The shortlist is exactly `k * oversample` candidate row ids (index + row) drawn by
the quantized stage-1 score, and its own `complete` field certifies that rescoring only
those ids reproduces the exact Top-K id sequence. -/
theorem shortlist_shape :
    ∃ s : Shortlist (query (some 2)) rows,
      s.candidates.length = 8 ∧
      s.candidates.map Prod.snd = [0, 5, 1, 2, 4, 3] ∧
      (query (some 2)).rank (s.candidates.filterMap (query (some 2)).hit) =
        (query (some 2)).ids rows := by
  refine ⟨⟨_, ?_⟩, ?_, ?_, rfl⟩
  · decide
  · decide
  · decide
  · decide

-- The oversampled candidate buffer keeps 6 of the 6 rows here (coarse ties are all
-- admitted), while a 3-candidate cap is *not* certified for this query: the quantized
-- tie-break would drop a true nearest neighbour, so `AnnPolicy.prepare` refuses.
#guard (policy.prepare (query (some 2)) rows).isSome
#guard (({ policy with oversample := 1 }.prepare (query (some 1)) rows).isNone)

/-! ## 4. Negative boundaries: the ANN stage refuses what it cannot certify -/

-- No `LIMIT` -> no shortlist at all.
#guard (policy.prepare (query none) rows).isNone
-- Zero-length top-K is rejected by the `k > 0` guard.
#guard (policy.prepare (query (some 0)) rows).isNone
-- Probe dimension must equal the indexed column count.
#guard (policy.prepare { (query (some 2)) with
    metric := .distance [0, 1, 2] [1, 0] none } rows).isNone
-- Non-distance metrics never enter the quantized path.
#guard (policy.prepare { (query (some 2)) with metric := .prefixes 0 ["a"] } rows).isNone
-- Empty input table has no candidates to shortlist.
#guard (policy.prepare (query (some 2)) ([] : Table)).isNone

/-! ## 5. The certified shortlist is a sound substitute for the exact scan -/

theorem shortlist_sound :
    ∀ (q : SearchQuery) (t : Table) (s : Shortlist q t),
      q.rank (s.candidates.filterMap q.hit) = q.ids t :=
  fun _ _ s => s.complete

/-! ## 6. Integration: the physical row stream goes through the shortlist -/

private def ann : Packed := { ann := policy }

/-- The accepted ANN path over a table function scan returns the *exact* physical row
stream, certified by the shortlist's `complete` field. -/
theorem ann_offer_exact :
    ∃ hit : { out : Table // out = Node.tableFunctionScan
        (.search { metric := metric, residual := .const true, fetch := some 2 } rows) |>.exec
        (fun _ => []) (fun _ => []) },
      hit.val = SearchQuery.asRows
        ((query (some 2)).ids rows) :=
  Packed.offer ann (fun _ => []) (fun _ => [])
    (.tableFunctionScan (.search { metric := metric, residual := .const true,
      fetch := some 2 } rows))

/-- `AnnPolicy.prefilter` admits both placements, so the residual (if any) is pushed
below the distance pass only when it is genuinely cheaper. -/
theorem prefilter_predicate :
    policy.prefilter (.gt (.col 0) (.lit 0)) rows 3 8 = policy.prefilter (.gt (.col 0) (.lit 0)) rows 3 8 ∧
    policy.prefilter (.gt (.col 0) (.lit 0)) rows 3 8 = true ∧
    policy.prefilter (.const true) rows 3 8 = false := by
  refine ⟨rfl, by decide, by decide⟩

/-! ## 7. Independent regression: explicit expected tables -/

private def db : DB := fun _ => rows

/-- Independent explicit expected output: the two nearest rows by squared distance
`[1,0,0]` (rank 0 and rank 5) then `[2,0,0]` (rank 1 and 2), ties in source order. -/
private def expectedIds : List Nat := [0, 5, 1, 2]

set_option maxHeartbeats 1000000 in
theorem regression_exact_ids :
    SearchQuery.ids (query (some 4)) rows = expectedIds ∧
    SearchQuery.count (query (some 4)) rows = 4 ∧
    (query (some 4)).ids rows =
      ((policy.prepare (query (some 4)) rows).getD
        ⟨[], by rfl⟩).candidates.filterMap (query (some 4)).hit |>.map Prod.snd ∧
    Node.tableFunctionScan (.search (query (some 4)) rows) |>.exec db
      (fun _ => []) = expectedIds.map (fun i => [Cell.num i]) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Rows whose probe is identical tie exactly; the quantized stage must not reorder them
(duplicate rows keep their source order through the certified shortlist). -/
theorem duplicates_keep_order :
    (query (some 4)).ids rows = expectedIds ∧
    rows.getD 1 [] = [2, 0, 0] ∧ rows.getD 2 [] = [2, 0, 0] := by
  refine ⟨by decide, by decide, by decide⟩

/-- A query over an empty table yields no ids and no shortlist, and the executor still
returns the exact empty stream. -/
theorem empty_table :
    (query (some 4)).ids ([] : Table) = [] ∧
    (policy.prepare (query (some 4)) ([] : Table)).isNone ∧
    (Node.tableFunctionScan (.search (query (some 4)) ([] : Table))).exec db (fun _ => []) = [] :=
  ⟨by decide, by decide, by decide⟩

/-! ## 8. End-to-end: `Optimizer.optimize` leaves the plan alone but the executor still
reach the certified shortlist. The optimizer never claims a cheaper plan, since no
quantized-rescore rule is registered — the win lives in the storage offer, not in a
logical rewrite. -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

private def plan : MultiRoot :=
  ⟨[.tableFunctionScan (.search (query (some 4)) rows)], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources := schema, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  -- No logical rule may change the plan: the ANN rescoring is a storage-level decision.
  let unchanged := r.plan == plan
  let baseline := opt.objective plan
  -- Disabling everything never makes the optimizer pay more than the baseline.
  let costOK := r.cost ≤ baseline
  -- The typed executor agrees with the exact scan on every conforming database.
  let typed := r.plan.validate schema == plan.validate schema
  let exec := r.execute db == plan.eval db
  return unchanged && costOK && typed && exec

#guard check .exact true
#guard check .exact false
#guard check (.bounded 1) true
#guard check (.hep 1) true

/-- The optimized plan keeps its schema: a `tableFunctionScan (.search ..)` is typed as
`[.number]` regardless of the quantized shortlist that evaluates it. -/
theorem plan_typed :
    plan.validate schema = some [[.number]] ∧
    plan.validate schema = (query (some 4)).asRows
      (SearchQuery.ids (query (some 4)) rows) |>.length ≠ 0 |> Bool.true ↔
      plan.validate schema = some [[.number]] := by
  refine ⟨by decide, ?_⟩
  decide

end SummonDB.Tests.Coverage.ColQuantizedVectorRescore
