import SummonDB.Tests.Physical.Planning
import SummonDB.Tests.Physical.Extended
import Lean
import SummonDB.Physical.Join
import SummonDB.DAG.Evaluation
import SummonDB.Metadata.Schema

namespace SummonDB.Tests.Physical.Acceptance

open SummonDB SummonDB.DAG SummonDB.Physical

/-!
# Physical Join Acceptance and Adversarial Regression Suite

Covers:
1. Repeated build keys, duplicate outer keys, identical duplicate rows, and exact sequence order
2. Single-column and composite NULL key rejection (SQL three-valued equality)
3. Forced 100% hash collisions via a constant-hash key wrapper
4. Empty outer side and empty inner side
5. Descending outer order preservation (executable check + theorem)
6. Swapped equality operands, composite keys, and residual predicates
7. Memory pressure fallback (`maxBuildRows`)
8. Missing prebuilt index and wrong-column index fallback
9. Shared build index reused across multiple outer consumers and a shared-producer DAG
10. Negative/adversarial cases (`notDistinct`, same-side equality, range join, ragged rows)
11. Measured operation counts vs naive nested-loop pair comparisons
-/

private def schema2 : Schema := [.number, .number]
private def schema1 : Schema := [.number]
private def emptyDB : DB := fun _ => []

/-! ## 1. Repeated Build Keys, Duplicates, NULLs, and Exact Order -/

private def leftDup : Table :=
  [[2, 10], [1, 20], [.null, 30], [2, 40], [2, 10], [9, 50]]

private def rightDup : Table :=
  [[2, 100], [.null, 200], [1, 300], [2, 400], [2, 100], [3, 500]]

private def predSingle : Pred := .eq (.col 0) (.col 2)
private def specSingle : EquiJoinSpec := extractEquiSpec 2 predSingle

#guard specSingle.keys == [⟨0, 0⟩]
#guard specSingle.residual == .const true
#guard specSingle.eligible == true

private def expectedDup : Table :=
  [ [2, 10, 2, 100], [2, 10, 2, 400], [2, 10, 2, 100],
    [1, 20, 1, 300],
    [2, 40, 2, 100], [2, 40, 2, 400], [2, 40, 2, 100],
    [2, 10, 2, 100], [2, 10, 2, 400], [2, 10, 2, 100] ]

#guard indexedEquiInnerJoin specSingle leftDup rightDup == expectedDup
#guard indexedEquiInnerJoin specSingle leftDup rightDup == joinRows .inner predSingle leftDup rightDup

private def dupMetrics : JoinMetrics :=
  (indexedEquiInnerJoinWithMetrics specSingle leftDup rightDup).2

#guard (indexedEquiInnerJoinWithMetrics specSingle leftDup rightDup).1 == expectedDup
#guard dupMetrics.buildRowsScanned == 6
#guard dupMetrics.buildRowsIndexed == 5
#guard dupMetrics.buildNullKeysSkipped == 1
#guard dupMetrics.distinctBuckets == 3
#guard dupMetrics.probeRowsScanned == 6
#guard dupMetrics.probeNullKeysSkipped == 1
#guard dupMetrics.indexLookups == 5
#guard dupMetrics.bucketRowsExamined == 10
#guard dupMetrics.residualChecks == 0
#guard dupMetrics.rowsEmitted == 10

theorem dup_exact_refinement :
    indexedEquiInnerJoin specSingle leftDup rightDup =
      joinRows .inner predSingle leftDup rightDup :=
  indexedEquiInnerJoin_of_schema schema2 predSingle leftDup rightDup (by decide)

/-! ## 2. Composite Keys with Partial NULLs and Swapped Operands -/

private def leftComp : Table :=
  [[1, 2], [1, .null], [.null, 2], [.null, .null], [1, 2], [2, 3]]

private def rightComp : Table :=
  [[1, 2, 7], [1, .null, 8], [.null, 2, 9], [1, 2, 10], [2, 3, 11]]

-- Second conjunct has swapped operand order (right col on LHS, left col on RHS)
private def predComp : Pred :=
  .and (.eq (.col 0) (.col 2)) (.eq (.col 3) (.col 1))

private def specComp : EquiJoinSpec := extractEquiSpec 2 predComp

#guard specComp.keys == [⟨0, 0⟩, ⟨1, 1⟩]
#guard specComp.residual == .const true
#guard indexedEquiInnerJoin specComp leftComp rightComp ==
  joinRows .inner predComp leftComp rightComp
#guard indexedEquiInnerJoin specComp leftComp rightComp ==
  [ [1, 2, 1, 2, 7], [1, 2, 1, 2, 10],
    [1, 2, 1, 2, 7], [1, 2, 1, 2, 10],
    [2, 3, 2, 3, 11] ]

private def compMetrics : JoinMetrics :=
  (indexedEquiInnerJoinWithMetrics specComp leftComp rightComp).2

#guard compMetrics.buildNullKeysSkipped == 2
#guard compMetrics.probeNullKeysSkipped == 3
#guard compMetrics.rowsEmitted == 5

/-! ## 3. Forced 100% Hash Collisions -/

private structure CollidingKey where
  val : List Cell
  deriving Repr, DecidableEq

private instance : Hashable CollidingKey where
  hash _ := 42

private def collidingKeyOf (cols : List Nat) (r : Row) : Option CollidingKey :=
  (extractKey? cols r).map CollidingKey.mk

private def collidingJoin (spec : EquiJoinSpec) (left right : Table) : Table :=
  let idx := HashIndex.build (collidingKeyOf spec.rightCols) right
  idx.probeInner (collidingKeyOf spec.leftCols) spec.residual left

#guard collidingJoin specSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup
#guard collidingJoin specComp leftComp rightComp ==
  joinRows .inner predComp leftComp rightComp

theorem collidingJoin_exact_refinement (spec : EquiJoinSpec) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    collidingJoin spec left right = joinRows .inner spec.toPred left right := by
  unfold collidingJoin
  apply HashIndex.probeInner_eq_joinRows
  · exact HashIndex.build_matches (collidingKeyOf spec.rightCols) right
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred collidingKeyOf EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases hlk : extractKey? (spec.keys.map EquiKey.leftCol) a with
    | none => simp
    | some lk =>
      cases hrk : extractKey? (spec.keys.map EquiKey.rightCol) b with
      | none => simp
      | some rk =>
        by_cases h : rk = lk
        · subst h; simp
        · have hne : (CollidingKey.mk rk == CollidingKey.mk lk) = false := by
            simp [h]
          simp [h, hne]

/-! ## 4. Empty Outer Side and Empty Inner Side -/

#guard indexedEquiInnerJoin specSingle [] rightDup == []
#guard indexedEquiInnerJoin specSingle [] rightDup == joinRows .inner predSingle [] rightDup
#guard (indexedEquiInnerJoinWithMetrics specSingle [] rightDup).2.probeRowsScanned == 0
#guard (indexedEquiInnerJoinWithMetrics specSingle [] rightDup).2.indexLookups == 0
#guard (indexedEquiInnerJoinWithMetrics specSingle [] rightDup).2.bucketRowsExamined == 0

#guard indexedEquiInnerJoin specSingle leftDup [] == []
#guard indexedEquiInnerJoin specSingle leftDup [] == joinRows .inner predSingle leftDup []
#guard (indexedEquiInnerJoinWithMetrics specSingle leftDup []).2.buildRowsScanned == 0
#guard (indexedEquiInnerJoinWithMetrics specSingle leftDup []).2.distinctBuckets == 0
#guard (indexedEquiInnerJoinWithMetrics specSingle leftDup []).2.bucketRowsExamined == 0

/-! ## 5. Descending Outer Order Preservation -/

private def descKeys : List SortKey := [{ col := 0, descending := true }]

private def leftDesc : Table :=
  [[5, 1], [3, 2], [3, 9], [1, 4], [.null, 5]]

private def rightDesc : Table :=
  [[1, 90], [3, 80], [3, 70], [5, 60]]

#guard leftDesc.Pairwise (fun a₁ a₂ => compareRows a₁ a₂ descKeys != .gt)
#guard indexedEquiInnerJoin specSingle leftDesc rightDesc ==
  [ [5, 1, 5, 60],
    [3, 2, 3, 80], [3, 2, 3, 70],
    [3, 9, 3, 80], [3, 9, 3, 70],
    [1, 4, 1, 90] ]
#guard indexedEquiInnerJoin specSingle leftDesc rightDesc ==
  joinRows .inner predSingle leftDesc rightDesc

theorem desc_order_preserved :
    (indexedEquiInnerJoin specSingle leftDesc rightDesc).Pairwise
      fun r₁ r₂ => compareRows r₁ r₂ descKeys != .gt := by
  apply indexedEquiInnerJoin_preserves_outer_order specSingle descKeys leftDesc rightDesc
  · intro a ha; exact schema_accepts_length schema2 leftDesc (by decide) a ha
  · intro k hk; simp [specSingle, extractEquiSpec, extractEquiParts, extractEquiPair, predSingle] at hk
    subst hk; decide
  · intro k hk; simp [descKeys] at hk; subst hk; decide
  · decide

/-! ## 6. Residual Predicates (Mixed Equi + Inequality) -/

private def predWithResidual : Pred :=
  .and (.gt (.col 3) (.col 1)) (.eq (.col 0) (.col 2))

private def specResidual : EquiJoinSpec := extractEquiSpec 2 predWithResidual

#guard specResidual.keys == [⟨0, 0⟩]
#guard specResidual.residual == .gt (.col 3) (.col 1)
#guard indexedEquiInnerJoin specResidual leftDup rightDup ==
  joinRows .inner predWithResidual leftDup rightDup

private def resMetrics : JoinMetrics :=
  (indexedEquiInnerJoinWithMetrics specResidual leftDup rightDup).2

#guard resMetrics.bucketRowsExamined == 10
#guard resMetrics.residualChecks == 10
#guard resMetrics.rowsEmitted == 10

-- Residual predicate that actually filters out rows inside matching buckets
private def predTightResidual : Pred :=
  .and (.eq (.col 0) (.col 2)) (.gt (.col 3) (.lit 250))

private def specTight : EquiJoinSpec := extractEquiSpec 2 predTightResidual

#guard indexedEquiInnerJoin specTight leftDup rightDup ==
  [ [2, 10, 2, 400],
    [1, 20, 1, 300],
    [2, 40, 2, 400],
    [2, 10, 2, 400] ]
#guard indexedEquiInnerJoin specTight leftDup rightDup ==
  joinRows .inner predTightResidual leftDup rightDup
#guard (indexedEquiInnerJoinWithMetrics specTight leftDup rightDup).2.bucketRowsExamined == 10
#guard (indexedEquiInnerJoinWithMetrics specTight leftDup rightDup).2.residualChecks == 10
#guard (indexedEquiInnerJoinWithMetrics specTight leftDup rightDup).2.rowsEmitted == 4

/-! ## 7. Memory Pressure Fallback -/

private def tightMemCaps : JoinCapabilities := { maxBuildRows := some 3 }
private def ampleMemCaps : JoinCapabilities := { maxBuildRows := some 10 }

private def candTightMem : JoinCandidate :=
  selectInnerJoin {} tightMemCaps schema2 leftDup.length rightDup.length predSingle

private def candAmpleMem : JoinCandidate :=
  selectInnerJoin {} ampleMemCaps schema2 leftDup.length rightDup.length predSingle

#guard candTightMem.algo == .nestedLoop
#guard candTightMem.requiresBuildMemory == 0
#guard execInnerJoin candTightMem.algo none predSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup

#guard candAmpleMem.algo == .hashIndex specSingle
#guard candAmpleMem.requiresBuildMemory == rightDup.length
#guard candAmpleMem.estimatedCost < candTightMem.estimatedCost
#guard execInnerJoin candAmpleMem.algo none predSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup

/-! ## 8. Prebuilt Index Lookup, Missing Index, and Wrong-Column Index Fallbacks -/

private def indexCaps : JoinCapabilities :=
  { hasRightIndex := fun cols => cols == [0] }

private def candLookup : JoinCandidate :=
  selectInnerJoin {} indexCaps schema2 leftDup.length rightDup.length predSingle

private def prebuiltGood : EquiIndex := EquiIndex.build [0] rightDup
private def prebuiltWrongCol : EquiIndex := EquiIndex.build [1] rightDup

#guard candLookup.algo == .indexLookup specSingle
#guard candLookup.requiresBuildMemory == 0
#guard candLookup.estimatedCost < candAmpleMem.estimatedCost

-- Good prebuilt index: takes direct lookup fast path
#guard execInnerJoin candLookup.algo (some prebuiltGood) predSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup

-- Missing index at runtime (`none`): safe fallback preserves exact result
#guard execInnerJoin candLookup.algo none predSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup

-- Mismatched-column index (`[1]` instead of `[0]`): safe fallback preserves exact result
#guard execInnerJoin candLookup.algo (some prebuiltWrongCol) predSingle leftDup rightDup ==
  joinRows .inner predSingle leftDup rightDup

theorem lookup_fast_path_verified :
    execInnerJoin candLookup.algo (some prebuiltGood) predSingle leftDup rightDup =
      prebuiltGood.probeInner specSingle leftDup :=
  execInnerJoin_indexLookup_fastPath schema2 predSingle prebuiltGood leftDup rightDup
    (by decide) (by decide) rfl

/-! ## 9. Shared Build Across Multiple Outer Consumers and Shared-Producer DAG -/

private def sharedBuild : Table :=
  [[1, 10], [2, 20], [2, 25], [3, 30], [.null, 40]]

private def sharedIdx : EquiIndex := EquiIndex.build [0] sharedBuild

private def outerA : Table := [[2, 1], [3, 2], [.null, 3]]
private def outerB : Table := [[1, 9], [2, 22], [2, 15]]

private def predB : Pred := .and (.eq (.col 0) (.col 2)) (.gt (.col 3) (.col 1))
private def specB : EquiJoinSpec := extractEquiSpec 2 predB

#guard sharedIdx.probeInner specSingle outerA ==
  joinRows .inner predSingle outerA sharedBuild
#guard sharedIdx.probeInner specB outerB ==
  joinRows .inner predB outerB sharedBuild

-- Shared-consumer DAG where two join nodes reference the SAME build node (sharedBuild):
-- Index 0: union true of joinA (offset 0 -> idx 1) and joinB (offset 1 -> idx 2)
-- Index 1: joinA = join .inner predSingle (outerA @ offset 1 -> idx 3) (sharedBuild @ offset 3 -> idx 5)
-- Index 2: joinB = join .inner predB      (outerB @ offset 1 -> idx 4) (sharedBuild @ offset 2 -> idx 5)
-- Index 3: values outerA
-- Index 4: values outerB
-- Index 5: values sharedBuild
private def sharedBuildGraph : Graph :=
  [ .union true 0 1,
    .join .inner predSingle 1 3,
    .join .inner predB 1 2,
    .values schema2 outerA,
    .values schema2 outerB,
    .values schema2 sharedBuild ]

#guard validate (fun _ => none) sharedBuildGraph == some [.number, .number, .number, .number]
#guard (sharedIdx.probeInner specSingle outerA ++ sharedIdx.probeInner specB outerB) ==
  eval emptyDB sharedBuildGraph

/-! ## 10. Negative and Adversarial Cases -/

-- 10a. IS NOT DISTINCT FROM matches NULL with NULL, so MUST NOT use SQL `=` hash index
private def predNotDistinct : Pred := .notDistinct (.col 0) (.col 1)
private def leftNulls : Table := [[1], [.null], [2]]
private def rightNulls : Table := [[.null], [1], [.null]]

#guard (extractEquiSpec 1 predNotDistinct).keys == []
#guard (extractEquiSpec 1 predNotDistinct).eligible == false
#guard (selectInnerJoin {} {} schema1 3 3 predNotDistinct).algo == .nestedLoop
#guard execInnerJoin (selectInnerJoin {} {} schema1 3 3 predNotDistinct).algo
    none predNotDistinct leftNulls rightNulls ==
  [[1, 1], [.null, .null], [.null, .null]]
#guard execInnerJoin (selectInnerJoin {} {} schema1 3 3 predNotDistinct).algo
    none predNotDistinct leftNulls rightNulls ==
  joinRows .inner predNotDistinct leftNulls rightNulls

-- 10b. Same-side equality (`col 0 = col 1` with leftWidth = 2) is NOT a cross-side equi-key
private def predSameSide : Pred := .eq (.col 0) (.col 1)
#guard (extractEquiSpec 2 predSameSide).keys == []
#guard (extractEquiSpec 2 predSameSide).eligible == false
#guard (selectInnerJoin {} {} schema2 6 6 predSameSide).algo == .nestedLoop
#guard execInnerJoin (selectInnerJoin {} {} schema2 6 6 predSameSide).algo
    none predSameSide leftDup rightDup ==
  joinRows .inner predSameSide leftDup rightDup

-- 10c. Pure range predicate (`.gt`) falls back to nestedLoop
private def predRange : Pred := .gt (.col 0) (.col 2)
#guard (extractEquiSpec 2 predRange).eligible == false
#guard (selectInnerJoin {} {} schema2 6 6 predRange).algo == .nestedLoop
#guard execInnerJoin (selectInnerJoin {} {} schema2 6 6 predRange).algo
    none predRange leftDup rightDup ==
  joinRows .inner predRange leftDup rightDup

-- 10d. Ragged/unvalidated left rows (row lengths 1 and 2 mixed with schema width 2):
--      runtime guard in `execInnerJoin` falls back safely to exact `joinRows .inner`.
private def raggedLeft : Table := [[2], [2, 10]]
#guard execInnerJoin (selectInnerJoin {} {} schema2 2 6 predSingle).algo
    none predSingle raggedLeft rightDup ==
  joinRows .inner predSingle raggedLeft rightDup

/-! ## 11. Measured Operation Counts vs Naive Nested Loop -/

private def mkRows (n : Nat) : Table :=
  (List.range n).map fun (i : Nat) =>
    if i % 10 == 0 then [.null, Cell.num (i : ℚ)] else [Cell.num (i : ℚ), Cell.num ((i * 2 : Nat) : ℚ)]

private def benchLeft : Table := mkRows 40
private def benchRight : Table := mkRows 40
private def benchRes : Table × JoinMetrics :=
  indexedEquiInnerJoinWithMetrics specSingle benchLeft benchRight

-- Exact output match against logical `joinRows .inner`
#guard benchRes.1 == joinRows .inner predSingle benchLeft benchRight
-- Naive nested loop examines 40 * 40 = 1600 row pairs; hash index examines only 36 bucket rows!
#guard benchLeft.length * benchRight.length == 1600
#guard benchRes.2.buildRowsScanned == 40
#guard benchRes.2.buildRowsIndexed == 36
#guard benchRes.2.buildNullKeysSkipped == 4
#guard benchRes.2.distinctBuckets == 36
#guard benchRes.2.probeRowsScanned == 40
#guard benchRes.2.probeNullKeysSkipped == 4
#guard benchRes.2.indexLookups == 36
#guard benchRes.2.bucketRowsExamined == 36
#guard benchRes.2.residualChecks == 0
#guard benchRes.2.rowsEmitted == 36
#guard benchRes.2.bucketRowsExamined * 40 < benchLeft.length * benchRight.length

/-! ## 12. Direct DAG.Node.exec Refinement Example -/

theorem dag_node_exec_acceptance (db : DB) (get : Nat → Table) (i j : Nat)
    (hAcc : (get i).all schema2.accepts = true) :
    indexedEquiInnerJoin specSingle (get i) (get j) =
      (DAG.Node.join .inner predSingle i j).exec db get :=
  node_exec_join_inner_eq db get schema2 predSingle i j hAcc

/-! ## 13. Compile-Time Axiom Hygiene Check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.Physical.HashIndex.build_matches,
      `SummonDB.Physical.HashIndex.probeInner_eq_joinRows,
      `SummonDB.Physical.EquiIndex.build_matches,
      `SummonDB.Physical.EquiIndex.probeInner_eq_joinRows,
      `SummonDB.Physical.EquiIndex.probeInner_extract_eq_joinRows,
      `SummonDB.Physical.indexedEquiInnerJoin_eq_joinRows,
      `SummonDB.Physical.indexedEquiInnerJoin_extract_eq_joinRows,
      `SummonDB.Physical.indexedEquiInnerJoin_of_schema,
      `SummonDB.Physical.node_exec_join_inner_eq,
      `SummonDB.Physical.indexedEquiInnerJoinWithMetrics_eq_joinRows,
      `SummonDB.Physical.indexedEquiInnerJoinWithMetrics_accounting,
      `SummonDB.Physical.indexedEquiInnerJoin_preserves_outer_order,
      `SummonDB.Physical.selectInnerJoin_sound,
      `SummonDB.Physical.selectInnerJoin_node_exec_eq ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {decl}"

end SummonDB.Tests.Physical.Acceptance
