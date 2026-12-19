import SummonDB.Physical.Join.EquiIndex

namespace SummonDB.Physical

/-!
## Operation Counters and Instrumented Execution
-/

/-- Exact runtime operation counts for physical join execution and access measurement. -/
structure JoinMetrics where
  buildRowsScanned : Nat := 0
  buildRowsIndexed : Nat := 0
  buildNullKeysSkipped : Nat := 0
  distinctBuckets : Nat := 0
  probeRowsScanned : Nat := 0
  probeNullKeysSkipped : Nat := 0
  indexLookups : Nat := 0
  bucketRowsExamined : Nat := 0
  residualChecks : Nat := 0
  rowsEmitted : Nat := 0
  deriving Repr, DecidableEq

/-- Build an `EquiIndex` while recording exact build-side metrics. -/
def EquiIndex.buildWithMetrics (rightCols : List Nat) (right : Table) :
    EquiIndex × JoinMetrics :=
  let idx := EquiIndex.build rightCols right
  let indexed := (right.filter fun r => (extractKey? rightCols r).isSome).length
  let metrics : JoinMetrics := {
    buildRowsScanned := right.length
    buildRowsIndexed := indexed
    buildNullKeysSkipped := right.length - indexed
    distinctBuckets := idx.bucketCount
  }
  (idx, metrics)

theorem EquiIndex.buildWithMetrics_fst (rightCols : List Nat) (right : Table) :
    (EquiIndex.buildWithMetrics rightCols right).1 = EquiIndex.build rightCols right := rfl

private def probeRowWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    Table × JoinMetrics :=
  match extractKey? spec.leftCols a with
  | none =>
    ([], { probeRowsScanned := 1, probeNullKeysSkipped := 1 })
  | some k =>
    let bucket := idx.lookup k
    let out :=
      if spec.residual == .const true then
        bucket.map (a ++ ·)
      else
        (bucket.filter fun b => test spec.residual (a ++ b)).map (a ++ ·)
    let resChecks := if spec.residual == .const true then 0 else bucket.length
    (out, {
      probeRowsScanned := 1
      indexLookups := 1
      bucketRowsExamined := bucket.length
      residualChecks := resChecks
      rowsEmitted := out.length
    })

private theorem probeRowWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    (probeRowWithMetrics idx spec a).1 =
      idx.index.probeRow (extractKey? spec.leftCols) spec.residual a := by
  unfold probeRowWithMetrics HashIndex.probeRow EquiIndex.lookup
  cases extractKey? spec.leftCols a with
  | none => rfl
  | some k => rfl

def JoinMetrics.add (a b : JoinMetrics) : JoinMetrics where
  buildRowsScanned := a.buildRowsScanned + b.buildRowsScanned
  buildRowsIndexed := a.buildRowsIndexed + b.buildRowsIndexed
  buildNullKeysSkipped := a.buildNullKeysSkipped + b.buildNullKeysSkipped
  distinctBuckets := max a.distinctBuckets b.distinctBuckets
  probeRowsScanned := a.probeRowsScanned + b.probeRowsScanned
  probeNullKeysSkipped := a.probeNullKeysSkipped + b.probeNullKeysSkipped
  indexLookups := a.indexLookups + b.indexLookups
  bucketRowsExamined := a.bucketRowsExamined + b.bucketRowsExamined
  residualChecks := a.residualChecks + b.residualChecks
  rowsEmitted := a.rowsEmitted + b.rowsEmitted

/-- Probe a prebuilt `EquiIndex` while accumulating exact runtime counters. -/
def EquiIndex.probeInnerWithMetrics (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics := {}) : Table × JoinMetrics :=
  left.foldr (fun a (accRows, accM) =>
    let (rows, m) := probeRowWithMetrics idx spec a
    (rows ++ accRows, m.add accM)) ([], base)

theorem EquiIndex.probeInnerWithMetrics_fst (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics := {}) :
    (idx.probeInnerWithMetrics spec left base).1 = idx.probeInner spec left := by
  unfold probeInnerWithMetrics probeInner HashIndex.probeInner
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [probeRowWithMetrics_fst, ih]

/-- Build and probe an indexed equi inner join while recording exact operation counts. -/
def indexedEquiInnerJoinWithMetrics (spec : EquiJoinSpec) (left right : Table) :
    Table × JoinMetrics :=
  let (idx, buildM) := EquiIndex.buildWithMetrics spec.rightCols right
  idx.probeInnerWithMetrics spec left buildM

theorem indexedEquiInnerJoinWithMetrics_fst (spec : EquiJoinSpec) (left right : Table) :
    (indexedEquiInnerJoinWithMetrics spec left right).1 =
      indexedEquiInnerJoin spec left right := by
  simp only [indexedEquiInnerJoinWithMetrics, indexedEquiInnerJoin,
    EquiIndex.probeInnerWithMetrics_fst, EquiIndex.buildWithMetrics_fst]

theorem indexedEquiInnerJoinWithMetrics_eq_joinRows (spec : EquiJoinSpec) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    (indexedEquiInnerJoinWithMetrics spec left right).1 =
      joinRows .inner spec.toPred left right := by
  rw [indexedEquiInnerJoinWithMetrics_fst]
  exact indexedEquiInnerJoin_eq_joinRows spec left right hWidth hBounds

/-- Exactness of build-side row accounting in `buildWithMetrics`. -/
theorem EquiIndex.buildWithMetrics_accounting (rightCols : List Nat) (right : Table) :
    let m := (EquiIndex.buildWithMetrics rightCols right).2
    m.buildRowsScanned = right.length ∧
    m.buildRowsIndexed + m.buildNullKeysSkipped = right.length := by
  refine ⟨rfl, Nat.add_sub_of_le (List.length_filter_le _ _)⟩

private theorem probeRowWithMetrics_accounting (idx : EquiIndex) (spec : EquiJoinSpec) (a : Row) :
    let res := probeRowWithMetrics idx spec a
    res.2.buildRowsScanned = 0 ∧
    res.2.buildRowsIndexed = 0 ∧
    res.2.buildNullKeysSkipped = 0 ∧
    res.2.probeRowsScanned = 1 ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = 1 ∧
    res.2.rowsEmitted = res.1.length := by
  unfold probeRowWithMetrics
  cases extractKey? spec.leftCols a <;> simp

private theorem probeInnerWithMetrics_accounting_aux (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) (base : JoinMetrics) :
    let res := idx.probeInnerWithMetrics spec left base
    res.2.buildRowsScanned = base.buildRowsScanned ∧
    res.2.buildRowsIndexed = base.buildRowsIndexed ∧
    res.2.buildNullKeysSkipped = base.buildNullKeysSkipped ∧
    res.2.probeRowsScanned = left.length + base.probeRowsScanned ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped =
      left.length + (base.indexLookups + base.probeNullKeysSkipped) ∧
    res.2.rowsEmitted = res.1.length + base.rowsEmitted := by
  unfold EquiIndex.probeInnerWithMetrics
  induction left with
  | nil => simp
  | cons a as ih =>
    have hRow := probeRowWithMetrics_accounting idx spec a
    rcases hRow with ⟨r1, r2, r3, r4, r5, r6⟩
    rw [List.foldr_cons]
    generalize List.foldr (fun a x => match x with
      | (accRows, accM) =>
        match probeRowWithMetrics idx spec a with
        | (rows, m) => (rows ++ accRows, m.add accM)) ([], base) as = tail at ih ⊢
    rcases tail with ⟨tailRows, tailM⟩
    dsimp only at ih
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [JoinMetrics.add, List.length_append, List.length_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exactness of probe-side row, lookup and emission accounting in `probeInnerWithMetrics`. -/
theorem EquiIndex.probeInnerWithMetrics_accounting (idx : EquiIndex) (spec : EquiJoinSpec)
    (left : Table) :
    let res := idx.probeInnerWithMetrics spec left
    res.2.probeRowsScanned = left.length ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = left.length ∧
    res.2.rowsEmitted = res.1.length := by
  have h := probeInnerWithMetrics_accounting_aux idx spec left {}
  simp only at h
  rcases h with ⟨_, _, _, h4, h5, h6⟩
  exact ⟨by omega, by omega, by omega⟩

/-- Exactness of combined build+probe row accounting in `indexedEquiInnerJoinWithMetrics`. -/
theorem indexedEquiInnerJoinWithMetrics_accounting (spec : EquiJoinSpec) (left right : Table) :
    let res := indexedEquiInnerJoinWithMetrics spec left right
    res.2.buildRowsScanned = right.length ∧
    res.2.buildRowsIndexed + res.2.buildNullKeysSkipped = right.length ∧
    res.2.probeRowsScanned = left.length ∧
    res.2.indexLookups + res.2.probeNullKeysSkipped = left.length ∧
    res.2.rowsEmitted = res.1.length := by
  have hBuild := EquiIndex.buildWithMetrics_accounting spec.rightCols right
  unfold indexedEquiInnerJoinWithMetrics
  have hProbe := probeInnerWithMetrics_accounting_aux
    (EquiIndex.buildWithMetrics spec.rightCols right).1 spec left
    (EquiIndex.buildWithMetrics spec.rightCols right).2
  have hZero :
      (EquiIndex.buildWithMetrics spec.rightCols right).2.probeRowsScanned = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.indexLookups = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.probeNullKeysSkipped = 0 ∧
      (EquiIndex.buildWithMetrics spec.rightCols right).2.rowsEmitted = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  dsimp only at hBuild hProbe ⊢
  omega

end SummonDB.Physical
