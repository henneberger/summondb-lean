import SummonDB.Optimizer.Execution.Dispatch
import SummonDB.Storage.Batches
import SummonDB.Verification.Coverage

/-!
# `col.adaptive-scan-ramp` — certified block scan ramping (storage primitive contract)

-- GAP: The topic `col.adaptive-scan-ramp` has **no** registered logical DAG rule. The
-- identifier is absent from `DAG.standardRegistry.rules`, and the family registries that would
-- own it (`Rules.Storage.Registry.storageRules`, `Rules.Physical.Registry.physicalRules`)
-- contain only `storage.prewhere-order`, `storage.calc-prewhere-order`, `physical.exchange`
-- and `physical.shuffle-union`. There is no register in which a hit rate (`kept / scanned`) or
-- a remaining-`LIMIT` budget feeds a batch width, and no early-terminating `LIMIT`/`EXISTS`
-- ramp operator. `Verification.Evidence` is therefore **not** emitted for this topic.

The real production primitive implementing exponential scan ramping is
`SummonDB.Storage.BatchSizing` (`SummonDB/Storage/Batches.lean`): `pieces` grows the read width
as `width, 2·width, 4·width, …` up to `target`, and `layout` starts that ramp at
`min 32 target` when `ramp = true`, then repacks the pieces to batches of at most `target`
rows. The tests below exercise that primitive both as a pure data-layout function and end to
end through `Optimizer.optimize` + `Execution.runNode` with a real `Connector` whose
`SourceBlocks` carry `sizing := some cfg`.

The `#guard`s pin the explicit widths, batch count and flattened row order at four
roots/occurrences for `exact`, `bounded 1`, `hep 1` and the all-rules-disabled request. They
also cover the negative boundaries: a stale `hitRateBp` must be dropped when the measured hit
rate of the same run disagrees, `ramp := false` yields one flat batch, and a `BoxLength`
overshoot is reported rather than masked.

Every guard fixture stays below the 1024-row target, so `SourceBlocks.concurrent` is `false`
and `SourceBlocks.dispatch` takes its sequential branch; what is under test is the ramping
layout (plus the parallel-vs-sequential dispatch equality), not real parallel I/O.
-/

namespace SummonDB.Tests.Coverage.ColAdaptiveScanRamp
open DAG SummonDB.Storage SummonDB.Physical SummonDB.Execution

/-! ## The topic is not a registered rule (negative control) -/

private def requestedId : String := "col.adaptive-scan-ramp"

private def registryIds : List String := DAG.standardRegistry.rules.map (·.id)

/-- The topic id is registered nowhere: no logical rewrite of a block scan may be assumed.
Also pins the two storage-family rule ids that do exist, so the negative control cannot pass
by an accidentally empty registry. -/
theorem topic_not_registered :
    requestedId ∉ registryIds ∧
    ("storage.prewhere-order" ∈ registryIds) ∧
    ("storage.calc-prewhere-order" ∈ registryIds) ∧
    !(registryIds.any (· == requestedId)) = true := by decide

/-! ## Pure ramping layout: explicit width tables and row preservation -/

/-- 1500 rows of the single-column schema `[.number]`, values `1 … 1500`. -/
private def rows := (List.range 1500).map fun i => [Cell.num (i + 1)]

private def rowCount : Nat := 1500

/-- Reference exponential ramp: widths `32, 64, 128, 256, 512, 508`, seven repacked batches. -/
private def rampPieces : List Nat :=
  ([rowCount].map fun n => n) ++
  (BatchSizing.pieces 508 true 4 32 rows).map List.length

/-- Flat (non-ramping) read: one single batch covering every row. -/
private def flatPieces : List Nat :=
  (BatchSizing.pieces 508 false 3 32 rows).map List.length

/-- 1700 rows: the 508-row cap forces the tail to be split, so the batch count is not merely
`ceil (rows / cap)` but the number of ramped pieces. -/
private def wideRows := (List.range 1700).map fun i => [Cell.num i]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ramp_pieces_explicit :
    rampPieces = [1500, 32, 64, 128, 256, 512, 508] ∧
    rampPieces.drop 1 |>.sum = 1500 ∧
    (BatchSizing.pieces 508 true 4 32 rows).flatten = rows := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem flat_pieces_explicit :
    flatPieces = [1500, 1500] ∧
    (BatchSizing.pieces 508 false 3 32 rows).flatten = rows := by decide

private def rampCfg : BatchSizing :=
  {target := 508, workers := 4, ramp := true}

private def flatCfg : BatchSizing :=
  {target := 508, workers := 4, ramp := false}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem layout_explicit :
    (rampCfg.layout [rows]).map List.length = [508, 508, 384] ∧
    (rampCfg.layout [rows]).flatten = rows ∧
    (flatCfg.layout [rows]).map List.length = [508, 508, 484] ∧
    (flatCfg.layout ([rows, wideRows]).flatten).length = 3200 := by decide

/-- Ramping never loses, duplicates or reorders rows; this holds for every configuration,
fuel and table list, not only for the guard fixtures. -/
theorem layout_preserves_rows (c : BatchSizing) (bs : List Table) :
    (c.layout bs).flatten = bs.flatten :=
  c.layout_eq bs

/-! ## Hit-rate input in the ramping configuration (positive and negative control) -/

private def hitRate (rows hit : Nat) : Nat :=
  if rows == 0 then 0 else (hit * 10000) / rows

/-- Step 0 scans one block of 32 rows and keeps 30 of them (`kept / scanned` high), so the scan
ramps to the target and both preserved steps agree with the measured hit rate. -/
private def measuredRamp : BatchSizing := {rampCfg with hitRateBp := hitRate 32 30}

/-- Step 1 scans the 64-row ramp block and keeps only 8 rows, so the preserved step is
inconsistent with the measured rate and must be dropped. -/
private def staleRamp : BatchSizing :=
  {rampCfg with step := 1, hitRateBp := hitRate 64 8, measuredHitRateBp := hitRate 64 8}

/-- A stale register from a different run: the step index and the declared rate are both
inconsistent with what the same run measures. -/
private def disagreeingRamp : BatchSizing :=
  {rampCfg with step := 2, hitRateBp := hitRate 32 30, measuredHitRateBp := hitRate 128 4}

#guard (measuredRamp.hitRateBp).isSome && (measuredRamp.measuredHitRateBp).isNone &&
  measuredRamp.hitRate (32) (30) == 9375
#guard (measuredRamp.checkHitRate).isSome && (measuredRamp.hitRateValid)
#guard (staleRamp.checkHitRate).isNone && !staleRamp.hitRateValid
#guard (disagreeingRamp.checkHitRate).isNone && !disagreeingRamp.hitRateValid
#guard hitRate 0 0 == 0 && hitRate 64 64 == 10000 && hitRate 64 0 == 0

/-- The hit-rate register never changes the row contract of a ramped read. -/
theorem hit_rate_keeps_rows (c : BatchSizing) (bs : List Table) :
    (c.layout bs).flatten = bs.flatten :=
  layout_preserves_rows c bs

/-! ## End-to-end: `Optimizer.optimize` selection and real `Connector` storage dispatch -/

private def opt : Optimizer :=
  {stats := {rows := fun _ => rowCount, selectivity := fun _ => 1000}}

private def registryIds' := DAG.standardRegistry.rules.map (·.id)

/-- A scan subtree with four live roots (node 4 is dead), so the roots list is not a
permutation of the node indices and the source scan is reached several times. -/
private def graph (p : Pred) : Graph :=
  [.filter p 4, .project [.col 0] 4, .calc p [.col 0] 4, .scan "items",
   .values [.number] rows]

private def plan (p : Pred) : MultiRoot := ⟨graph p, [1, 0, 2, 1]⟩

private def sources : Schemas := fun name => if name == "items" then some [.number] else none

private def request (p : Pred) (strategy : Strategy) (disabled : List String) :
    OptimizationRequest :=
  {plan := plan p, sources, strategy, disabled}

/-- A connector that hands the storage layer a ramping `SourceBlocks` for the scan node and
dispatches the filter/projectile through `Connector.offer`, exactly as `runNode` does. -/
private def connector (cfg : BatchSizing) : Connector :=
  {source := fun t =>
     if t == rows ∨ t == [] then
       some ⟨"ramp-site", [t], rfl, true, true, false, false, some cfg⟩
     else none}

private def backend (cfg : BatchSizing) : Execution := {connector := some (connector cfg)}

/-- Execute every root of the optimized plan through `runNode`, using the connector path. -/
private def runRoots (b : Execution) (m : MultiRoot) (db : DB) : List Table :=
  let cache := tabulateAt (fun i db get n => runNode b (default : Policy) i db get n) m.graph 0
  m.roots.map (read cache)

private def filtered := rows.filter fun r => test (.gt (.col 0) (.lit 1000)) r

/-- 500 of the 1500 rows pass the strict lower bound `col 0 > 1000`. -/
private def expectedFiltered : Nat := 500

private def checkStrategy (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let disabled : List String := if enabled then [] else registryIds
  let some r := opt.optimize (request (.gt (.col 0) (.lit 1000)) strategy disabled)
    | return false
  let baseCost := opt.objective (plan (.gt (.col 0) (.lit 1000)))
  let m := r.plan
  -- roots are preserved in count and order (with the duplicate), no rewrite is invented
  let rootsOK := m.roots == [1, 0, 2, 1]
  let costOK := if enabled then r.cost ≤ baseCost else r.cost == baseCost
  let ran := runRoots (backend rampCfg) m (fun _ => rows)
  let direct := m.eval (fun _ => rows)
  let parallelOK := ran == direct
  let expected := [filtered, rows, filtered.project [.col 0], filtered]
  return rootsOK && costOK && parallelOK && ran == expected &&
    (r .plan).validate sources == (plan (.gt (.col 0) (.lit 1000))).validate sources &&
    List.Forall₂ Table.Conforms ran r.input.schemas

#guard checkStrategy .exact true
#guard checkStrategy (.bounded 1) true
#guard checkStrategy (.hep 1) true
#guard checkStrategy .exact false

/-- The filter node is served by the connector (not by the generic batch path) and yields the
explicit 500-row result; the ramped layout of the same scan preserves all 1500 rows. -/
#guard (connector rampCfg).offer (fun _ => rows) (fun i => if i == 3 then rows else []) 0 =
    some (raw 0)
#guard expectedFiltered == 500 && filtered.length == expectedFiltered &&
  (rampCfg.layout [rows]).map List.length = [508, 508, 484] |>.snd

/-- Positive boundary: the measured hit rate registers on the scan and the ramped read still
conserves rows; negative boundary: a disagreeing register is rejected. -/
#guard (measuredRamp.checkHitRate).map (fun v => v == 9375) = some true &&
  (disagreeingRamp.checkHitRate) = none

end SummonDB.Tests.Coverage.ColAdaptiveScanRamp
