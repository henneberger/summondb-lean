import SummonDB.Physical.Join.Metrics
import SummonDB.Physical.Join.Ordering

namespace SummonDB.Physical

/-!
## Physical Join Algorithm Selection and Legal Fallbacks
-/

/-- Physical implementation choices for inner joins. -/
inductive PhysicalJoinAlgo where
  | nestedLoop
  | hashIndex (spec : EquiJoinSpec)
  | indexLookup (spec : EquiJoinSpec)
  deriving Repr, DecidableEq, Hashable

/-- Runtime/storage capability gates for selecting a physical join algorithm. -/
structure JoinCapabilities where
  /-- Optional upper bound on build-side rows allowed in memory. -/
  maxBuildRows : Option Nat := none
  /-- Whether a verified right-side index is already available on the given columns. -/
  hasRightIndex : List Nat → Bool := fun _ => false

/-- Physical join candidate returned with cost and memory requirements. -/
structure JoinCandidate where
  algo : PhysicalJoinAlgo
  estimatedCost : Nat
  requiresBuildMemory : Nat
  deriving Repr, DecidableEq

/-- Modeled cost for physical inner join alternatives using `SummonDB.Weights`. -/
def estimateInnerJoinCost (w : Weights) (leftRows rightRows : Nat) (p : Pred) :
    PhysicalJoinAlgo → Nat
  | .nestedLoop =>
    leftRows * rightRows * (w.pair + p.work * w.scalar)
  | .hashIndex spec =>
    let resFactor := if spec.residual == .const true then 0 else spec.residual.work * w.scalar
    rightRows * (w.scan + spec.keys.length * w.scalar) +
      leftRows * (w.pair + spec.keys.length * w.scalar + resFactor)
  | .indexLookup spec =>
    let resFactor := if spec.residual == .const true then 0 else spec.residual.work * w.scalar
    leftRows * (w.pair + spec.keys.length * w.scalar + resFactor)

/-- Select a legal physical inner join candidate respecting eligibility and capabilities. -/
private def indexedCandidate (w : Weights := {}) (caps : JoinCapabilities := {})
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) : JoinCandidate :=
  let spec := extractEquiSpec leftSchema.length p
  let nlCost := estimateInnerJoinCost w leftRows rightRows p .nestedLoop
  if spec.eligible then
    if caps.hasRightIndex spec.rightCols then
      let algo := PhysicalJoinAlgo.indexLookup spec
      ⟨algo, estimateInnerJoinCost w leftRows rightRows p algo, 0⟩
    else if caps.maxBuildRows.all (rightRows ≤ ·) then
      let algo := PhysicalJoinAlgo.hashIndex spec
      ⟨algo, estimateInnerJoinCost w leftRows rightRows p algo, rightRows⟩
    else
      ⟨.nestedLoop, nlCost, 0⟩
  else
    ⟨.nestedLoop, nlCost, 0⟩

/-- Execute a selected physical inner join algorithm with safe fallback if an index is absent. -/
def execInnerJoin (algo : PhysicalJoinAlgo) (prebuilt : Option EquiIndex := none)
    (p : Pred) (left right : Table) : Table :=
  match algo with
  | .nestedLoop => nestedLoopInnerJoin p left right
  | .hashIndex spec =>
    if left.all (fun a => a.length == spec.leftWidth) && spec.eligible then
      indexedEquiInnerJoin spec left right
    else
      nestedLoopInnerJoin p left right
  | .indexLookup spec =>
    match prebuilt with
    | some idx =>
      if idx.cols == spec.rightCols && left.all (fun a => a.length == spec.leftWidth) &&
          spec.eligible then
        idx.probeInner spec left
      else
        nestedLoopInnerJoin p left right
    | none =>
      nestedLoopInnerJoin p left right

/-- Fast-path confirmation: valid schema + eligible spec executes `indexedEquiInnerJoin` directly. -/
theorem execInnerJoin_hashIndex_fastPath (leftSchema : Schema) (p : Pred)
    (prebuilt : Option EquiIndex) (left right : Table)
    (hAcc : left.all leftSchema.accepts = true)
    (hElig : (extractEquiSpec leftSchema.length p).eligible = true) :
    execInnerJoin (.hashIndex (extractEquiSpec leftSchema.length p)) prebuilt p left right =
      indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) left right := by
  have hLen : left.all (fun a => a.length == (extractEquiSpec leftSchema.length p).leftWidth) = true := by
    rw [List.all_eq_true]
    intro a ha
    exact beq_iff_eq.mpr (schema_accepts_length leftSchema left hAcc a ha)
  simp [execInnerJoin, hLen, hElig]

/-- Fast-path confirmation: valid schema + matching prebuilt index probes directly without rebuilding. -/
theorem execInnerJoin_indexLookup_fastPath (leftSchema : Schema) (p : Pred)
    (idx : EquiIndex) (left right : Table)
    (hAcc : left.all leftSchema.accepts = true)
    (hElig : (extractEquiSpec leftSchema.length p).eligible = true)
    (hCols : idx.cols = (extractEquiSpec leftSchema.length p).rightCols) :
    execInnerJoin (.indexLookup (extractEquiSpec leftSchema.length p)) (some idx) p left right =
      idx.probeInner (extractEquiSpec leftSchema.length p) left := by
  have hLen : left.all (fun a => a.length == (extractEquiSpec leftSchema.length p).leftWidth) = true := by
    rw [List.all_eq_true]
    intro a ha
    exact beq_iff_eq.mpr (schema_accepts_length leftSchema left hAcc a ha)
  simp [execInnerJoin, hLen, hElig, hCols]

/-- Unconditional soundness of the actual candidate chosen by `selectInnerJoin` against
    `joinRows .inner`, including runtime fallback on ragged rows, memory pressure, non-equi
    predicates and missing/mismatched prebuilt indexes. -/
private theorem indexedCandidate_sound (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right) :
    execInnerJoin (indexedCandidate w caps leftSchema leftRows rightRows p).algo
      prebuilt p left right = joinRows .inner p left right := by
  unfold indexedCandidate
  dsimp only
  split
  · split
    · -- indexLookup branch
      unfold execInnerJoin
      dsimp only
      cases hPre : prebuilt with
      | none => exact nestedLoopInnerJoin_eq_joinRows p left right
      | some idx =>
        dsimp only
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond
          exact EquiIndex.probeInner_extract_eq_joinRows idx leftSchema.length p left right
            hCond.1.1 (hIdx idx hPre) hCond.1.2
        · exact nestedLoopInnerJoin_eq_joinRows p left right
    · split
      · -- hashIndex branch
        unfold execInnerJoin
        dsimp only
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCond
          exact indexedEquiInnerJoin_extract_eq_joinRows leftSchema.length p left right hCond.1
        · exact nestedLoopInnerJoin_eq_joinRows p left right
      · -- memory-pressure fallback to nestedLoop
        exact nestedLoopInnerJoin_eq_joinRows p left right
  · -- non-equi fallback to nestedLoop
    exact nestedLoopInnerJoin_eq_joinRows p left right

def selectInnerJoin (w : Weights := {}) (caps : JoinCapabilities := {})
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) : JoinCandidate :=
  let candidate := indexedCandidate w caps leftSchema leftRows rightRows p
  let baseline := estimateInnerJoinCost w leftRows rightRows p .nestedLoop
  if candidate.estimatedCost < baseline then candidate else ⟨.nestedLoop, baseline, 0⟩

theorem selectInnerJoin_le (w : Weights) (caps : JoinCapabilities) (s : Schema)
    (l r : Nat) (p : Pred) :
    (selectInnerJoin w caps s l r p).estimatedCost ≤ estimateInnerJoinCost w l r p .nestedLoop := by
  unfold selectInnerJoin
  dsimp only
  split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

theorem selectInnerJoin_sound (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right) :
    execInnerJoin (selectInnerJoin w caps leftSchema leftRows rightRows p).algo
      prebuilt p left right = joinRows .inner p left right := by
  unfold selectInnerJoin
  dsimp only
  split
  · exact indexedCandidate_sound _ _ _ _ _ _ _ _ _ hIdx
  · exact nestedLoopInnerJoin_eq_joinRows p left right

/-- End-to-end refinement against frozen `DAG.Node.exec` for selected physical inner joins. -/
theorem selectInnerJoin_node_exec_eq (db : DB) (get : Nat → Table)
    (w : Weights) (caps : JoinCapabilities) (leftSchema : Schema)
    (leftRows rightRows : Nat) (p : Pred) (i j : Nat)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches (get j)) :
    execInnerJoin (selectInnerJoin w caps leftSchema leftRows rightRows p).algo
      prebuilt p (get i) (get j) = (DAG.Node.join .inner p i j).exec db get :=
  selectInnerJoin_sound w caps leftSchema leftRows rightRows p (get i) (get j) prebuilt hIdx

end SummonDB.Physical
