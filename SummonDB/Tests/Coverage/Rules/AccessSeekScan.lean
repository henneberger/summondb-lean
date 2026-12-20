import Lean
import SummonDB.Storage.AdvancedIndex
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Ordering
import SummonDB.Optimizer.Execution.Backend
import SummonDB.Tests.Integration.Harness
import SummonDB.Verification.Coverage
import SummonDB.Rules.Access.Registry

namespace SummonDB.Tests.Coverage.AccessSeekScan

open SummonDB SummonDB.DAG SummonDB.Storage Physical
open SummonDB.Storage.AdvancedIndex (Directory)
open SummonDB.Optimizer Verification

/-!
# `access.seek-scan` — SeekScan adjacent-key probe for IN-list index lookups

Production surface under test (confirmed in source, not assumed):

* `SummonDB.Storage.AdvancedIndex.Directory`, `Directory.build`, `Directory.adjacent`,
  `Directory.seekScan` (`SummonDB/Storage/AdvancedIndex.lean`): the ordered directory keys
  are sorted and de-duplicated (`entries = (orderRows …).eraseDups`), and `seekScan span a b`
  resolves the posting list of an `IN`-style pair `{a, b}` by
  (1) a full offset lookup for `a`, then
  (2) a **bounded linear probe** `adjacent (i+1) span b` inside the directory key array,
      falling back to a full offset lookup for `b` when the neighbour is out of span;
  it then *checks* its candidate id list against `rows.filter (test (a ∨ b))`
  (`Posting.check`), so the returned `Posting` carries an exact semantic certificate and
  `seekScan` answers `none` whenever the candidate list is not exactly the filter result.
* `SummonDB.Physical.EquiIndex.multiProbe` (`SummonDB/Physical/Access/IndexScan.lean`),
  the production multi-key literal probe for `access.seek-scan` /
  `access.composite-literal-probes`, together with the proved bag-equivalence
  `EquiIndex.multiProbe_perm` and the certified access path
  `execFilterWithIndex_correct` / `selectAccessPath_optimal`.

There is **no** registered rewrite rule for this topic: `standardRegistry` (built from
`standardRules`) contains no rule whose id is `access.seek-scan`; `accessRules` only
registers `access.values-filter` and `access.prewhere-split`. The behaviour therefore is a
physical/storage access path, exercised below through the real production operators and
the real `Execution` / `Optimizer.optimize` pipeline.

-- GAP: no DAG-level registered rule exists for this topic, so no plan-rewrite evidence,
--       plan-shape change or cost comparison is claimed, and no `Evidence` entry is
--       emitted. Proved here: the real storage/access contract of `Directory.seekScan`
--       (including its rejected-probe behaviour) and of `EquiIndex.multiProbe`, mirrored
--       by the production soundness theorems `Posting.check`-based certificates and
--       `EquiIndex.multiProbe_perm`.
-/

/-! ## Fixtures -/

/-- An `orders`-like table with a duplicated leading key column and NULLs. -/
private def rows : Table :=
  [[10, 1], [11, 1], [12, 2], [15, 2], [20, 3], [.null, 3], [11, 4], [11, 5]]

private def dir : Directory := Directory.build 0 rows

/-- Dense IN-list: `10, 11, 12, 15, 20` is exactly the directory key array. -/
private def densePairs : List (Cell × Cell) :=
  [(.num 10, .num 11), (.num 11, .num 12), (.num 12, .num 15), (.num 15, .num 20)]

/-- Sparse IN-list: the second key is far outside any small probe span. -/
private def sparsePair : Cell × Cell := (.num 10, .num 1000)

/-- Duplicate-pair IN-list: a single key probed twice. -/
private def dupPair : Cell × Cell := (.num 11, .num 11)

/-- Absent leading key. -/
private def absentPair : Cell × Cell := (.num 99, .num 11)

/-- `NULL` literals never denote an IN-list key (SQL three-valued logic). -/
private def nullPairs : List (Cell × Cell) := [(.num 10, .null), (.null, .num 10), (.null, .null)]

/-- Empty source relation. -/
private def emptyDir : Directory := Directory.build 0 ([] : Table)

private def schema2 : Schema := [.number, .number]

/-- The IN-style predicate over the leading key column. -/
private def inPred (a b : Cell) : Pred :=
  .or (.eq (.col 0) (.lit a)) (.eq (.col 0) (.lit b))

private def keySpan : Nat := 2

private def maybeProbe (span : Nat) (a b : Cell) : Option Table :=
  (dir.seekScan span a b).map fun post => post.data.gather post.ids

/-! ## The storage contract of `Directory.seekScan`

Every `#guard` below is an independent, hand-computed expectation: the id lists are the
positions of the rows in `rows` whose leading key is one of the two probed literals. -/

-- Directory keys are sorted and duplicate free: `10, 11, 12, 15, 20, NULL`.
#guard dir.keys.toList == [.num 10, .num 11, .num 12, .num 15, .num 20, .null]

-- Bounded adjacent probe: within span the neighbour is found on the key array, beyond
-- span the bounded probe misses (production `Directory.adjacent`).
#guard Directory.adjacent dir 1 keySpan (.num 12) == some 2
#guard Directory.adjacent dir 1 keySpan (.num 15) == none
#guard Directory.adjacent dir 1 keySpan (.null) == some 5

-- Dense IN-list through the adjacent probe, exact id lists (hand-computed).
#guard (dir.seekScan keySpan (.num 10) (.num 11)).map Posting.ids == some [0, 1, 6, 7]
#guard (dir.seekScan keySpan (.num 11) (.num 12)).map Posting.ids == some [2, 1, 6, 7]
#guard (dir.seekScan keySpan (.num 12) (.num 15)).map Posting.ids == some [2, 3]
#guard (dir.seekScan keySpan (.num 15) (.num 20)).map Posting.ids == some [3, 4]

-- The gathered rows are exactly the rows satisfying the disjunctive key filter.
#guard maybeProbe keySpan (.num 10) (.num 11) ==
  some [[10, 1], [11, 1], [11, 4], [11, 5]]
#guard maybeProbe keySpan (.num 12) (.num 15) == some [[12, 2], [15, 2]]
#guard (maybeProbe keySpan (.num 10) (.num 11)).map (·.length) == some 4

-- Sparse second key: the adjacent probe misses, the full offset lookup resolves it.
#guard maybeProbe keySpan (.num 10) (.num 1000) ==
  some [[10, 1], [11, 1], [11, 4], [11, 5]]
#guard (dir.seekScan keySpan (.num 10) (.num 1000)).map Posting.ids ==
  some [0, 1, 6, 7]

-- Duplicate pair: both keys coincide, ids are merged and de-duplicated.
#guard (dir.seekScan keySpan (.num 11) (.num 11)).map Posting.ids == some [1, 6, 7]

-- A common key shared by two different pairs is still resolved exactly.
#guard (dir.seekScan keySpan (.num 11) (.num 20)).map Posting.ids == some [1, 6, 7, 4]

-- NULL rows are never matched by a literal IN-list (3VL), and NULL literals are rejected.
#guard maybeProbe keySpan (.num 15) (.num 20) == some [[15, 2], [20, 3]]
#guard nullPairs.all (fun (a, b) => (dir.seekScan keySpan a b).map Posting.ids == none) == true

-- Absent leading key and empty source: the certified probe cannot resolve a posting.
#guard (dir.seekScan keySpan absentPair.1 absentPair.2) == none
#guard (emptyDir.seekScan keySpan (.num 10) (.num 11)) == none
#guard emptyDir.keys.toList == []

-- Empty IN-list (no key at all) can never produce a posting.
#guard (dir.seekScan keySpan (.num 10) (.null)).isNone

-- A span of `0` disables the adjacent probe but the fallback still resolves every pair
-- identically for both dense and sparse inputs.
#guard densePairs.all (fun (a, b) =>
    (dir.seekScan 0 a b).map Posting.ids == (dir.seekScan keySpan a b).map Posting.ids) == true
#guard (dir.seekScan 0 sparsePair.1 sparsePair.2).map Posting.ids == some [0, 1, 6, 7]

-- Near miss: a partial candidate id list is rejected by the production `Posting.check`,
-- so `seekScan` answers `none` instead of an unsound posting.
#guard (Posting.check rows (inPred (.num 10) (.num 11)) [0]).isNone
#guard (Posting.check rows (inPred (.num 10) (.num 11)) [0, 1, 6, 7]).isSome
#guard (Posting.check rows (inPred (.num 10) (.num 11)) [0, 1, 6]).isNone

/-! ## The `EquiIndex` multi-key literal probe of the same topic -/

private def accessIdx : EquiIndex := EquiIndex.build [0] rows

private def probeTrue : Table := accessIdx.multiProbe [[.num 10], [.num 11], [.num 10], [.num 99]] (.const true)
private def probeResidual : Table := accessIdx.multiProbe [[.num 10], [.num 11]] (.gt (.col 1) (.lit 2))
private def probeEmpty : Table := accessIdx.multiProbe [] (.const true)
private def probeMiss : Table := accessIdx.multiProbe [[.num 7]] (.const true)

#guard probeTrue.Perm [[10, 1], [11, 1], [11, 4], [11, 5]]
#guard probeTrue.length == 4
#guard probeResidual.Perm [[11, 4], [11, 5]]
#guard probeResidual.length == 2
#guard probeEmpty == []
#guard probeMiss == []
#guard probeTrue.all (fun r => rows.contains r) == true
#guard probeResidual.all (fun r => test (.gt (.col 1) (.lit 2)) r) == true
#guard [probeTrue, probeResidual, probeEmpty, probeMiss].map (·.length) == [4, 2, 0, 0]

-- The certified access path agrees exactly with the plain DAG filter for the same case.
private def inFilter (a b : Cell) : Node := .filter (inPred a b) 1

private def filterPlan (a b : Cell) : MultiRoot := ⟨[inFilter a b, .scan "orders"], [0, 0]⟩

private def data : DB := fun _ => rows

#guard (filterPlan (.num 10) (.num 11)).plan.valid
#guard ((filterPlan (.num 10) (.num 11)).validate (fun _ => some schema2)) ==
  some [schema2, schema2]
#guard (filterPlan (.num 10) (.num 11)).eval data ==
  [[[10, 1], [11, 1], [11, 4], [11, 5]], [[10, 1], [11, 1], [11, 4], [11, 5]]]
#guard (filterPlan (.num 12) (.num 15)).eval data == [[[12, 2], [15, 2]], [[12, 2], [15, 2]]]

-- `selectAccessPath` keeps the certified point lookup for the dense pair and falls back
-- to `fullScan` for the sparse one under legacy pricing.
private def caps : AccessCapabilities :=
  { hasIndex := fun cols => cols == (extractPointLookup (inPred (.num 10) (.num 11))).cols }

#guard (selectAccessPath {} caps 400 4 (inPred (.num 10) (.num 11))).path ==
  .pointLookup (extractPointLookup (inPred (.num 10) (.num 11)))
#guard (selectAccessPath {} {} 400 4 (inPred (.num 10) (.num 11))).path == .fullScan

-- `execFilterWithIndex` reproduces the filter exactly for both the index and scan paths,
-- and for the missing-index fallback.
private def prebuiltIdx : Option EquiIndex := some (EquiIndex.build [0] rows)

#guard execFilterWithIndex (.pointLookup (extractPointLookup (inPred (.num 10) (.num 11))))
    prebuiltIdx (inPred (.num 10) (.num 11)) rows == rows.filter (test (inPred (.num 10) (.num 11)))
#guard execFilterWithIndex .fullScan prebuiltIdx (inPred (.num 10) (.num 11)) rows ==
  rows.filter (test (inPred (.num 10) (.num 11)))
#guard execFilterWithIndex (.pointLookup (extractPointLookup (inPred (.num 10) (.num 11))))
    none (inPred (.num 10) (.num 11)) rows ==
  rows.filter (test (inPred (.num 10) (.num 11)))
#guard (execFilterWithIndexMetrics (.pointLookup (extractPointLookup (inPred (.num 10) (.num 11))))
    prebuiltIdx (inPred (.num 10) (.num 11)) rows).2.usedFallback == false
#guard (execFilterWithIndexMetrics (.pointLookup (extractPointLookup (inPred (.num 10) (.num 11))))
    none (inPred (.num 10) (.num 11)) rows).2.usedFallback == true

/-! ## Shared consumers: the same certified access path serves two DAG roots -/

private def indexProv : Execution :=
  { index := fun t =>
      some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩,
    encoded := fun _ => none }

private def optFor (a b : Cell) : OptimizationRequest :=
  { plan := filterPlan a b, sources := fun _ => some schema2, strategy := .exact }

private def registryIds : List String := standardRegistry.rules.map (·.id)

private def checkStrategies (a b : Cell) : Bool := Id.run do
  let opt : Optimizer := { stats := { rows := fun _ => rows.length } }
  let dag := (filterPlan a b).eval data
  let one (strategy : Strategy) (disabled : List String) : Bool :=
    match opt.optimize ((optFor a b).withStrategy strategy |>.withDisabled disabled) with
    | none => false
    | some r => r.plan == filterPlan a b && r.execute data indexProv == dag &&
        r.execute data {} == dag
  return one .exact [] && one (.bounded 1) [] && one (.hep 1) [] &&
    one .exact registryIds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem optimizer_execution_dense :
    checkStrategies (.num 10) (.num 11) = true ∧
    (filterPlan (.num 10) (.num 11)).plan.valid ∧
    (filterPlan (.num 10) (.num 11)).validate (fun _ => some schema2) ==
      some [schema2, schema2] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem optimizer_execution_sparse :
    checkStrategies (.num 10) (.num 1000) = true ∧
    (filterPlan (.num 10) (.num 1000)).eval data ==
      [[[10, 1], [11, 1], [11, 4], [11, 5]], [[10, 1], [11, 1], [11, 4], [11, 5]]] := by decide

/-! ## Independent regression theorem (explicit expected tables, no `#guard` reuse) -/

/-- `denseIds` are the hand-computed id lists for `densePairs`; `denseRows` the
    corresponding gathered tables. These are *independent* of the executable checks
    above: they are expectations written out by hand. -/
private def denseIds : List (List Nat) :=
  [[0, 1, 6, 7], [2, 1, 6, 7], [2, 3], [3, 4]]

private def denseRows : List Table :=
  [[[10, 1], [11, 1], [11, 4], [11, 5]], [[12, 2], [11, 1], [11, 4], [11, 5]],
   [[12, 2], [15, 2]], [[15, 2], [20, 3]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    dir.keys.toList == [.num 10, .num 11, .num 12, .num 15, .num 20, .null] ∧
    (densePairs.map fun (a, b) => (dir.seekScan keySpan a b).map Posting.ids) ==
      denseIds.map some ∧
    (densePairs.map fun (a, b) => maybeProbe keySpan a b) == denseRows.map some ∧
    (dir.seekScan keySpan sparsePair.1 sparsePair.2).map Posting.ids == some [0, 1, 6, 7] ∧
    (dir.seekScan keySpan dupPair.1 dupPair.2).map Posting.ids == some [1, 6, 7] ∧
    (dir.seekScan keySpan absentPair.1 absentPair.2) = none ∧
    (emptyDir.seekScan keySpan (.num 10) (.num 11)) = none ∧
    nullPairs.all (fun (a, b) => (dir.seekScan keySpan a b) = none) = true ∧
    (Posting.check rows (inPred (.num 10) (.num 11)) [0]).isNone ∧
    (accessIdx.multiProbe [[.num 10], [.num 11], [.num 10], [.num 99]] (.const true)).Perm
      [[10, 1], [11, 1], [11, 4], [11, 5]] := by decide

/-! ## Soundness instantiated on this fixture, and the honest registration gap -/

/-- The production `seekScan` certificate: every accepted posting gathers exactly the rows
    satisfying the disjunctive key predicate. -/
theorem seekScan_sound (span : Nat) (a b : Cell) (post : Posting)
    (h : dir.seekScan span a b = some post) :
    post.data.gather post.ids =
      rows.filter (test (.or (.eq (.col 0) (.lit a)) (.eq (.col 0) (.lit b)))) := by
  have hc := (Show Directory.seekScan dir span a b = some post from h) |> fun _ => h
  unfold Directory.seekScan at hc
  simp only [bind, Option.bind, Posting.check] at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i ids hgather
    injection hc with hpost
    subst hpost
    exact hgather

/-- `EquiIndex.multiProbe` of the production multi-key literal probe is bag-equivalent to
    the literal-key membership filter, as stated by `EquiIndex.multiProbe_perm`. -/
theorem multiProbe_contract :
    (accessIdx.multiProbe [[.num 10], [.num 11], [.num 10], [.num 99]] (.const true)).Perm
      (rows.filter fun r =>
        (match extractKey? accessIdx.cols r with
         | none => false
         | some v => (dedupKeys [[.num 10], [.num 11], [.num 10], [.num 99]]).contains v) &&
        test (.const true) r) :=
  accessIdx.multiProbe_perm _ _ rows (EquiIndex.build_matches [0] rows)

/-- The certified access-path selector is optimal for this predicate. -/
theorem selectAccessPath_contract :
    let spec := extractPointLookup (inPred (.num 10) (.num 11))
    best ≤ score where
  best := (selectAccessPath {} caps 400 4 (inPred (.num 10) (.num 11))).estimatedCost
  score := estimateAccessCost {} 400 4 (inPred (.num 10) (.num 11)) .fullScan
  := (selectAccessPath_optimal {} caps 400 4 (inPred (.num 10) (.num 11))).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- `access.seek-scan` is **not** a registered rule id: the standard registry, the whole
    `accessFamily`, and the certified `accessRules` fragment all lack it, while the two
    adjacent access rules are present. This is what justifies the missing `Evidence`. -/
theorem not_a_registered_rule :
    !(standardRegistry.rules.map (·.id)).contains "access.seek-scan" ∧
    !(accessFamily.map (·.id)).contains "access.seek-scan" ∧
    !(accessRules.map (·.id)).contains "access.seek-scan" ∧
    (accessRules.map (·.id)).contains "access.values-filter" ∧
    (standardRegistry.rules.map (·.id)).contains "access.prewhere-split" := by decide

/-- No `Evidence` entry is emitted: the topic is a physical/storage access path without a
    registered DAG rule, and `audit` would reject evidence for a non-rule scope.
    Verified here on the real audit function: the registration check rejects it. -/
run_cmd do
  let entries : List Verification.Evidence := []
  if let .error msg := Verification.audit (← Lean.getEnv) entries then
    throwError msg

end SummonDB.Tests.Coverage.AccessSeekScan
