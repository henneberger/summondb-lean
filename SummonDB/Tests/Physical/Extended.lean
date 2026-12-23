import SummonDB.Optimizer
import Lean
import SummonDB.DAG.Traversal.Indexed
import SummonDB.Physical.Planning
import SummonDB.Physical.Ordering
import SummonDB.Rules.Physical.Registry
import SummonDB.Rules.Access.Registry

namespace SummonDB.Tests.Physical.Extended

open SummonDB SummonDB.DAG SummonDB.Physical

/-!
# Extended Physical Implementation, Access Policy & Rule Acceptance Suite

Tests:
1. Multi-kind equi-joins (`.semi`, `.anti`, `.left w`) with duplicates, NULLs, residuals,
   missing/mismatched indexes, low build caps, and non-legacy price reversals
2. Runtime key-domain filter (`domainFilter`): positive soundness on `.inner`/`.semi` and
   negative counterexamples on `.anti` and `.left w`
3. Memoized inner & anti-join probe caches (`memoProbeInnerWithMetrics`, `memoProbeAntiWithMetrics`)
   with measured cache hits vs misses
4. Index point scan + ICP (`pointScan`, `selectAccessPath`, `execFilterWithIndexMetrics`):
   covering vs residual, NULL-literal rejection, missing/mismatched index fallback,
   non-legacy `randIO` vs `seqIO` price reversals, and composite literal `multiProbe`
5. Streaming ordered aggregation (`streamGrouping`, `execGrouping`, `selectAggAlgo`):
   contiguous exact equality, non-contiguous adversarial counterexample + safe fallback,
   and non-legacy `peakMemory`/`startup` price reversals
6. Order preservation (`SortedBy`, `orderProperty`) and `ExtPolicy` over a shared-diamond
   multi-root DAG with repeated roots (cached price agreement + `runNodeExt` exactness)
7. Certified `physicalRules` and `accessRules` (positive changed-DAG witnesses, repeated roots,
   shared diamond, negative controls)
8. Compile-time axiom hygiene check for every new theorem
-/

private def schema2 : Schema := [.number, .number]
private def leftRows : Table :=
  [[2, 10], [1, 20], [.null, 30], [2, 40], [9, 50], [2, 10]]
private def rightRows : Table :=
  [[2, 100], [.null, 200], [1, 300], [2, 400]]
private def predEq : Pred := .eq (.col 0) (.col 2)
private def predRes : Pred := .and (.eq (.col 0) (.col 2)) (.gt (.col 3) (.lit 250))
private def specEq : EquiJoinSpec := extractEquiSpec 2 predEq
private def specRes : EquiJoinSpec := extractEquiSpec 2 predRes

/-! ## 1. Multi-Kind Equi-Joins (Semi, Anti, Left Outer) -/

-- Exact order-preserving equality with duplicates, NULLs, and residuals
#guard indexedEquiSemiJoin specEq leftRows rightRows == joinRows .semi predEq leftRows rightRows
#guard indexedEquiSemiJoin specRes leftRows rightRows == joinRows .semi predRes leftRows rightRows
#guard indexedEquiAntiJoin specEq leftRows rightRows == joinRows .anti predEq leftRows rightRows
#guard indexedEquiAntiJoin specRes leftRows rightRows == joinRows .anti predRes leftRows rightRows
#guard indexedEquiLeftJoin specEq 2 leftRows rightRows == joinRows (.left 2) predEq leftRows rightRows
#guard indexedEquiLeftJoin specRes 2 leftRows rightRows == joinRows (.left 2) predRes leftRows rightRows

-- Verify 3VL anti-join retains NULL-key row `[.null, 30]` and unmatched `[9, 50]`
#guard indexedEquiAntiJoin specEq leftRows rightRows == [[.null, 30], [9, 50]]

-- Verify left outer join NULL-pads `[.null, 30]` and `[9, 50]` in exact outer order
#guard indexedEquiLeftJoin specEq 2 leftRows rightRows ==
  [ [2, 10, 2, 100], [2, 10, 2, 400],
    [1, 20, 1, 300],
    [.null, 30, .null, .null],
    [2, 40, 2, 100], [2, 40, 2, 400],
    [9, 50, .null, .null],
    [2, 10, 2, 100], [2, 10, 2, 400] ]

-- Index lookup, missing index, and mismatched-column index fallbacks across all kinds
private def idxGood : EquiIndex := EquiIndex.build [0] rightRows
private def idxWrong : EquiIndex := EquiIndex.build [1] rightRows

#guard execEquiJoin .semi (.indexLookup specEq) (some idxGood) predEq leftRows rightRows ==
  joinRows .semi predEq leftRows rightRows
#guard execEquiJoin .semi (.indexLookup specEq) none predEq leftRows rightRows ==
  joinRows .semi predEq leftRows rightRows
#guard execEquiJoin .anti (.indexLookup specEq) (some idxWrong) predEq leftRows rightRows ==
  joinRows .anti predEq leftRows rightRows
#guard execEquiJoin (.left 2) (.indexLookup specRes) (some idxGood) predRes leftRows rightRows ==
  joinRows (.left 2) predRes leftRows rightRows
#guard execEquiJoin (.left 2) (.indexLookup specRes) none predRes leftRows rightRows ==
  joinRows (.left 2) predRes leftRows rightRows

-- Non-legacy price reversal and build-cap fallback for multi-kind joins
private def joinCapsHighMem : JoinCapabilities := { prices := { peakMemory := 10000 } }
private def joinCapsLowCap : JoinCapabilities := { maxBuildRows := some 2 }
private def joinCapsIdx : JoinCapabilities := { hasRightIndex := fun c => c == [0] }
private def joinCapsDearRand : JoinCapabilities :=
  { hasRightIndex := fun c => c == [0], prices := { randIO := 1000 } }

#guard (selectEquiJoin {} {} .semi schema2 50 50 predEq).algo == .hashIndex specEq
#guard (selectEquiJoin {} joinCapsLowCap .semi schema2 50 50 predEq).algo == .nestedLoop
#guard (selectEquiJoin {} joinCapsHighMem .anti schema2 50 50 predEq).algo == .nestedLoop
#guard (selectEquiJoin {} joinCapsIdx (.left 2) schema2 50 50 predEq).algo == .indexLookup specEq
#guard (selectEquiJoin {} joinCapsDearRand (.left 2) schema2 50 50 predEq).algo == .hashIndex specEq
-- Unsupported right/full joins safely select nestedLoop
#guard (selectEquiJoin {} {} (.right 2) schema2 50 50 predEq).algo == .nestedLoop
#guard (selectEquiJoin {} {} (.full 2 2) schema2 50 50 predEq).algo == .nestedLoop

/-! ## 2. Runtime Domain Filter (Positive + Negative Counterexamples) -/

private def filteredLeft : Table := idxGood.domainFilter specEq.leftCols leftRows

-- Sound for inner and semi joins (reduces outer rows from 6 to 4 before join)
#guard filteredLeft.length == 4
#guard joinRows .inner predEq filteredLeft rightRows == joinRows .inner predEq leftRows rightRows
#guard joinRows .semi predEq filteredLeft rightRows == joinRows .semi predEq leftRows rightRows

-- Adversarial counterexamples: domainFilter is UNSOUND for anti and left outer joins!
#guard joinRows .anti predEq filteredLeft rightRows != joinRows .anti predEq leftRows rightRows
#guard joinRows (.left 2) predEq filteredLeft rightRows != joinRows (.left 2) predEq leftRows rightRows

/-! ## 3. Memoized Inner & Anti-Join Probes (Measured Hits vs Misses) -/

private def memoInnerRes := idxGood.memoProbeInnerWithMetrics specEq leftRows
private def memoAntiRes := idxGood.memoProbeAntiWithMetrics specEq leftRows

-- Exact output equality
#guard memoInnerRes.1 == joinRows .inner predEq leftRows rightRows
#guard memoAntiRes.1 == joinRows .anti predEq leftRows rightRows

-- Measured cache hits on repeated key `[2]` (3 occurrences of key `2` => 2 cache hits!)
#guard memoInnerRes.2.probeRowsScanned == 6
#guard memoInnerRes.2.nullKeysSkipped == 1
#guard memoInnerRes.2.cacheMisses == 3  -- keys 2, 1, 9
#guard memoInnerRes.2.cacheHits == 2    -- second and third occurrences of key 2
#guard memoAntiRes.2.cacheMisses == 3
#guard memoAntiRes.2.cacheHits == 2
#guard memoAntiRes.2.rowsEmitted == 2

/-! ## 4. Index Point Scan, ICP, Multi-Probe & Access Path Selection -/

private def accessTable : Table :=
  [[1, 10], [2, 20], [.null, 30], [2, 40], [3, 50], [2, 15]]
private def accessIdx : EquiIndex := EquiIndex.build [0] accessTable

private def predPoint : Pred := .eq (.col 0) (.lit 2)
private def predIcp : Pred := .and (.eq (.col 0) (.lit 2)) (.gt (.col 1) (.lit 18))
private def predNullLit : Pred := .eq (.col 0) (.lit .null)

-- Covering point lookup (zero residual checks!)
private def ptRes :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predPoint)) (some accessIdx)
    predPoint accessTable
#guard ptRes.1 == accessTable.filter (test predPoint)
#guard ptRes.2.indexLookups == 1
#guard ptRes.2.bucketRowsExamined == 3
#guard ptRes.2.residualChecks == 0
#guard ptRes.2.rowsEmitted == 3
#guard ptRes.2.usedFallback == false

-- ICP residual predicate (examines only the 3 bucket rows instead of all 6 table rows)
private def icpRes :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some accessIdx)
    predIcp accessTable
#guard icpRes.1 == accessTable.filter (test predIcp)
#guard icpRes.2.indexLookups == 1
#guard icpRes.2.bucketRowsExamined == 3
#guard icpRes.2.residualChecks == 3
#guard icpRes.2.rowsEmitted == 2
#guard icpRes.2.usedFallback == false

-- Adversarial: `col 0 = NULL` is NOT an eligible point lookup (SQL 3VL!)
#guard (extractPointLookup predNullLit).eligible == false
#guard (selectAccessPath {} { hasIndex := fun _ => true } 100 0 predNullLit).path == .fullScan

-- Missing and mismatched index fallbacks preserve exact result and flag `usedFallback = true`
private def wrongAccessIdx : EquiIndex := EquiIndex.build [1] accessTable
private def missRes :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predPoint)) none
    predPoint accessTable
private def mismatchRes :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predPoint)) (some wrongAccessIdx)
    predPoint accessTable
#guard missRes.1 == accessTable.filter (test predPoint)
#guard missRes.2.usedFallback == true
#guard mismatchRes.1 == accessTable.filter (test predPoint)
#guard mismatchRes.2.usedFallback == true

-- Non-legacy price reversal: high `randIO` price prefers `fullScan`; `seqIO` price prefers `pointLookup`
private def accCapsSeq : AccessCapabilities :=
  { hasIndex := fun c => c == [0], prices := { work := 1, seqIO := 100, randIO := 1 } }
private def accCapsRand : AccessCapabilities :=
  { hasIndex := fun c => c == [0], prices := { work := 1, seqIO := 1, randIO := 5000 } }
#guard (selectAccessPath {} accCapsSeq 500 5 predPoint).path ==
  .pointLookup (extractPointLookup predPoint)
#guard (selectAccessPath {} accCapsRand 500 5 predPoint).path == .fullScan

-- Composite literal multi-probe (`access.composite-literal-probes`)
private def mpOut := accessIdx.multiProbe [[2], [1], [2], [99]] (.gt (.col 1) (.lit 12))
#guard mpOut.length == 3  -- `[2, 20]`, `[2, 40]`, `[2, 15]` (row `[1, 10]` filtered out)

/-! ## 5. Streaming Ordered Aggregation & Non-Contiguous Counterexample -/

private def groupSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .sum (.col 1) }, { fn := .count }] }

private def contigTable : Table :=
  [[1, 10], [1, 20], [.null, 5], [.null, 7], [3, 40]]
private def nonContigTable : Table :=
  [[1, 10], [2, 20], [1, 30]]

-- Contiguous input: streaming aggregation matches `Grouping.run` in exact order
#guard keyContiguousCheck (project groupSpec.keys) contigTable == true
#guard streamGrouping groupSpec contigTable == groupSpec.run contigTable
private def streamOk := execGroupingWithMetrics .streamAgg groupSpec contigTable
#guard streamOk.1 == groupSpec.run contigTable
#guard streamOk.2.usedStream == true
#guard streamOk.2.usedFallback == false
#guard streamOk.2.groupsEmitted == 3

-- Adversarial counterexample: non-contiguous input breaks raw `streamGrouping`,
-- while `execGrouping .streamAgg` detects it and falls back safely to `Grouping.run`!
#guard keyContiguousCheck (project groupSpec.keys) nonContigTable == false
#guard streamGrouping groupSpec nonContigTable != groupSpec.run nonContigTable
private def streamFb := execGroupingWithMetrics .streamAgg groupSpec nonContigTable
#guard streamFb.1 == groupSpec.run nonContigTable
#guard streamFb.2.usedStream == false
#guard streamFb.2.usedFallback == true

-- Cost-based selector: under `peakMemory` / `startup` pricing, selects `streamAgg` when contiguous
private def aggCapsMem : AggCapabilities :=
  { prices := { work := 1, peakMemory := 10, startup := 10 }, inputKeyContiguous := true }
private def aggCapsUnordered : AggCapabilities :=
  { prices := { work := 1, peakMemory := 10, startup := 10 }, inputKeyContiguous := false }
#guard (selectAggAlgo {} aggCapsMem groupSpec 100 20).algo == .streamAgg
#guard (selectAggAlgo {} aggCapsUnordered groupSpec 100 20).algo == .hashAgg

/-! ## 6. Extended Policy (`ExtPolicy`) over Shared-Diamond Multi-Root DAG with Repeated Roots -/

private def diamondSources : Schemas := fun _ => some [.number, .number]
private def diamondStats : Stats := { rows := fun _ => 100 }
private def diamondDB : DB := fun
  | "t" => contigTable
  | _ => rightRows

-- Shared diamond with repeated roots `[0, 1, 0]`:
-- 0: aggregate (groupSpec) of node 2 (offset 1)
-- 1: join .semi predEq of node 2 (offset 0) and node 3 (offset 1)
-- 2: filter predPoint of node 3 (offset 0)
-- 3: scan "t"
private def diamondDAG : MultiRoot :=
  ⟨[ .aggregate groupSpec 1,
     .join .semi predEq 0 1,
     .filter predPoint 0,
     .scan "t" ],
   [0, 1, 0]⟩

#guard diamondDAG.valid
private def diamondEst := Estimates.build diamondStats {} {} diamondDAG
private def diamondAnalysis := Analysis.build diamondSources diamondDAG
private def diamondElig := diamondEst.eligibleExt none diamondAnalysis

-- All three physical decision types are eligible: streamAgg @ 0, hashJoin @ 1, indexFilter @ 2
#guard diamondElig == [(0, .streamAgg), (1, .hashJoin 2), (2, .indexFilter)]

private def diamondPolicy : Policy := ⟨diamondElig, none⟩

-- Cached price agreement for `Policy`
#guard diamondEst.resources diamondPolicy ==
  resources diamondStats {} {} diamondDAG diamondPolicy
#guard (resources diamondStats {} {} diamondDAG diamondPolicy).work <
  (resources diamondStats {} {} diamondDAG default).work

-- Exact execution of `runNodeWithIndex` across every node in the shared diamond (with and without index)
private def idxProvider : IndexProvider :=
  fun t => some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩

private def selection (useIndex ordered stream : Bool) : Option (List (Nat × Decision)) := do
  let plan : MultiRoot := ⟨[.aggregate groupSpec 0,
    .sort [⟨if ordered then 0 else 1, true, false⟩] 0 none 0, .filter predPoint 0, .scan "t"], [0,2]⟩
  let q : OptimizationRequest := {
    plan, sources := diamondSources, streamAggregates := stream,
    access := fun name => {hasIndex := fun cols => useIndex && name == "t" && cols == [0]} }
  let o : Optimizer := {stats := diamondStats, prices := .balanced, registry := ⟨[], by simp, by simp⟩}
  let r ← o.optimize q
  guard (r.certificate.complete && r.execute diamondDB {index := idxProvider} == plan.eval diamondDB)
  let cached ← o.optimize {q with
    strategy := .prepared none, cache := [r.preparedPlan],
    streamAggregates := false, access := fun _ => {}}
  guard cached.policy.decisions.isEmpty
  return r.policy.decisions

#guard selection true true true == some [(0,.streamAgg),(2,.indexFilter)]
#guard selection false true true == some [(0,.streamAgg)]
#guard selection true false true == some [(2,.indexFilter)]
#guard selection false true false == some []

private def execDiamond (prov : IndexProvider) : List Table :=
  let cache := tabulateAt (fun off => runNodeWithIndex prov diamondPolicy off diamondDB) diamondDAG.graph 0
  diamondDAG.roots.map (read cache)

#guard execDiamond idxProvider == diamondDAG.eval diamondDB
#guard execDiamond (fun _ => none) == diamondDAG.eval diamondDB
#guard (execDiamond idxProvider)[0]? == (execDiamond idxProvider)[2]?  -- repeated root identity

/-! ## 7. Certified `physicalRules` and `accessRules` (Positive Witnesses & Negative Controls) -/

private def ruleSources : Schemas := fun _ => some [.number, .number]
private def ruleDB : DB := fun _ => accessTable

private def ruleWitnesses : List (String × MultiRoot) :=
  [ ("physical.exchange",
      ⟨[.exchange .broadcast 0, .exchange .single 0, .scan "t"], [0, 0]⟩),
    ("physical.shuffle-union",
      ⟨[.union true 0 1, .exchange .broadcast 1, .exchange .broadcast 0, .scan "t"], [0, 1, 0]⟩),
    ("access.values-filter",
      ⟨[.filter predPoint 0, .values schema2 accessTable], [0, 0]⟩),
    ("access.prewhere-split",
      ⟨[.filter predIcp 0, .scan "t"], [0, 0]⟩) ]

private def checkRuleWitness (r : Rule) : Bool := Id.run do
  let some (_, m) := ruleWitnesses.find? (·.1 == r.id) | return false
  let some p := CertifiedPlan.check ruleSources m | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != m && a.output.dag.eval ruleDB == m.eval ruleDB

#guard (physicalRules ++ accessRules).all checkRuleWitness
#guard (Registry.create (physicalRules ++ accessRules)).isSome

-- Negative controls: rules do NOT fire when premises fail
-- (mismatched distributions in shuffle-union, NULL literal in prewhere-split)
private def negShuffleUnion : MultiRoot :=
  .single [.union true 0 1, .exchange .broadcast 1, .exchange .single 0, .scan "t"]
private def negPrewhereNull : MultiRoot :=
  .single [.filter (.and (.eq (.col 0) (.lit .null)) (.gt (.col 1) (.lit 10))) 0, .scan "t"]

#guard Id.run do
  let some p := CertifiedPlan.check ruleSources negShuffleUnion | return false
  let some r := physicalRules.find? (·.id == "physical.shuffle-union") | return false
  return (r.offer p.val).all fun a => a.output.dag == negShuffleUnion

#guard Id.run do
  let some p := CertifiedPlan.check ruleSources negPrewhereNull | return false
  let some r := accessRules.find? (·.id == "access.prewhere-split") | return false
  return (r.offer p.val).all fun a => a.output.dag == negPrewhereNull

/-! ## 8. Compile-Time Axiom Hygiene Check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.Physical.HashIndex.probeSemi_eq_joinRows,
      `SummonDB.Physical.HashIndex.probeAnti_eq_joinRows,
      `SummonDB.Physical.HashIndex.probeLeft_eq_joinRows,
      `SummonDB.Physical.EquiIndex.probeSemi_extract_eq_joinRows,
      `SummonDB.Physical.EquiIndex.probeAnti_extract_eq_joinRows,
      `SummonDB.Physical.EquiIndex.probeLeft_extract_eq_joinRows,
      `SummonDB.Physical.EquiIndex.domainFilter_inner_eq,
      `SummonDB.Physical.EquiIndex.domainFilter_semi_eq,
      `SummonDB.Physical.EquiIndex.memoProbeInnerWithMetrics_fst,
      `SummonDB.Physical.EquiIndex.memoProbeAntiWithMetrics_fst,
      `SummonDB.Physical.execEquiJoin_correct,
      `SummonDB.Physical.selectEquiJoin_node_exec_eq,
      `SummonDB.Physical.EquiIndex.pointScan_extract_eq_filter,
      `SummonDB.Physical.EquiIndex.multiProbe_perm,
      `SummonDB.Physical.selectAccessPath_optimal,
      `SummonDB.Physical.execFilterWithIndex_correct,
      `SummonDB.Physical.selectAccessPath_node_exec_eq,
      `SummonDB.Physical.execFilterWithIndexMetrics_fst,
      `SummonDB.Physical.keyContiguousCheck_iff,
      `SummonDB.Physical.groupRuns_eq_eraseDups_filter,
      `SummonDB.Physical.streamGrouping_eq_run,
      `SummonDB.Physical.selectAggAlgo_optimal,
      `SummonDB.Physical.execGrouping_correct,
      `SummonDB.Physical.execGroupingWithMetrics_fst,
      `SummonDB.Physical.pointScan_preserves_sortedBy,
      `SummonDB.Physical.semiJoin_preserves_sortedBy,
      `SummonDB.Physical.antiJoin_preserves_sortedBy,
      `SummonDB.Physical.leftJoin_preserves_sortedBy,
      `SummonDB.Physical.extPolicyPath_iff,
      `SummonDB.Physical.extPolicyPath_complete,
      `SummonDB.Physical.Estimates.resources_eq,
      `SummonDB.Physical.runNodeWithIndex_correct ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {decl}"

end SummonDB.Tests.Physical.Extended
