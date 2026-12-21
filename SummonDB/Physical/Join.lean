import SummonDB.Cost.Operators.Resources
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
  prices : Cost.ResourceWeights := .legacy
  sizing : Cost.RowSizing := {}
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

def innerJoinResources (w : Weights) (sz : Cost.RowSizing) (l r : Nat) (p : Pred)
    (algo : PhysicalJoinAlgo) (out : Nat := 0) : Cost.ResourceVector :=
  let probe := fun spec : EquiJoinSpec =>
    let residual := if spec.residual == .const true then 0 else spec.residual.work * w.scalar
    l * (w.pair + spec.keys.length * w.scalar + residual)
  match algo with
  | .nestedLoop => Cost.joinResources w sz l r out (Cost.probeWork w p l r)
  | .hashIndex spec =>
    let build := r * (w.scan + spec.keys.length * w.scalar)
    let probeWork := if r == 0 then 0 else probe spec
    let base := Cost.joinResources w sz l r out (build + probeWork)
    {base with peakMemory := base.peakMemory + r * sz.hashEntryBytes}
  | .indexLookup spec =>
    {work := probe spec, bytes := (l + out) * sz.rowBytes, randIO := l, latency := l + probe spec}

theorem nestedLoop_resource_eq (s : Stats) (w : Weights) (sz : Cost.RowSizing)
    (rows : Nat → Nat) (p : Pred) (i j out : Nat) :
    innerJoinResources w sz (rows i) (rows j) p .nestedLoop out =
      Cost.Node.localResources s w sz rows out (.join .inner p i j) := rfl

def estimateInnerJoinCost (w : Weights) (l r : Nat) (p : Pred) (algo : PhysicalJoinAlgo)
    (prices : Cost.ResourceWeights := .legacy) (sz : Cost.RowSizing := {}) :=
  prices.price (innerJoinResources w sz l r p algo)

private def candidate (w : Weights) (caps : JoinCapabilities) (l r : Nat) (p : Pred)
    (algo : PhysicalJoinAlgo) : JoinCandidate :=
  ⟨algo, estimateInnerJoinCost w l r p algo caps.prices caps.sizing,
    match algo with | .hashIndex _ => r | _ => 0⟩

private def cheaper (a b : JoinCandidate) :=
  if b.estimatedCost < a.estimatedCost then b else a

private theorem cheaper_le (a b : JoinCandidate) :
    (cheaper a b).estimatedCost ≤ a.estimatedCost ∧
    (cheaper a b).estimatedCost ≤ b.estimatedCost := by
  unfold cheaper
  split <;> omega

private theorem choose_min (a b d : JoinCandidate) (x y : Bool) :
    let build := if x then cheaper a b else a
    let best := if y then cheaper build d else build
    best.estimatedCost ≤ a.estimatedCost ∧
    (x → best.estimatedCost ≤ b.estimatedCost) ∧
    (y → best.estimatedCost ≤ d.estimatedCost) := by
  have ab := cheaper_le a b
  have ad := cheaper_le a d
  have abd := cheaper_le (cheaper a b) d
  cases x <;> cases y <;> simp <;> omega

def selectInnerJoin (w : Weights := {}) (caps : JoinCapabilities := {})
    (leftSchema : Schema) (l r : Nat) (p : Pred) : JoinCandidate :=
  let spec := extractEquiSpec leftSchema.length p
  let make := candidate w caps l r p
  let baseline := make .nestedLoop
  let build := if spec.eligible && caps.maxBuildRows.all (r ≤ ·) then
    cheaper baseline (make (.hashIndex spec)) else baseline
  if spec.eligible && caps.hasRightIndex spec.rightCols then
    cheaper build (make (.indexLookup spec)) else build

theorem selectInnerJoin_optimal (w : Weights) (caps : JoinCapabilities)
    (s : Schema) (l r : Nat) (p : Pred) :
    let spec := extractEquiSpec s.length p
    let best := (selectInnerJoin w caps s l r p).estimatedCost
    let score := fun a => estimateInnerJoinCost w l r p a caps.prices caps.sizing
    best ≤ score .nestedLoop ∧
    (spec.eligible && caps.maxBuildRows.all (r ≤ ·) → best ≤ score (.hashIndex spec)) ∧
    (spec.eligible && caps.hasRightIndex spec.rightCols → best ≤ score (.indexLookup spec)) := by
  let spec := extractEquiSpec s.length p
  let make := candidate w caps l r p
  exact choose_min (make .nestedLoop) (make (.hashIndex spec)) (make (.indexLookup spec))
    (spec.eligible && caps.maxBuildRows.all (r ≤ ·)) (spec.eligible && caps.hasRightIndex spec.rightCols)

theorem selectInnerJoin_le (w : Weights) (caps : JoinCapabilities) (s : Schema)
    (l r : Nat) (p : Pred) :
    (selectInnerJoin w caps s l r p).estimatedCost ≤
      estimateInnerJoinCost w l r p .nestedLoop caps.prices caps.sizing :=
  (selectInnerJoin_optimal w caps s l r p).1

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

theorem execInnerJoin_correct (width : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right)
    (algo : PhysicalJoinAlgo)
    (ha : algo ∈ [.nestedLoop, .hashIndex (extractEquiSpec width p),
      .indexLookup (extractEquiSpec width p)]) :
    execInnerJoin algo prebuilt p left right = joinRows .inner p left right := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact nestedLoopInnerJoin_eq_joinRows p left right
  · simp only [execInnerJoin]
    split
    · next h =>
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      exact indexedEquiInnerJoin_extract_eq_joinRows width p left right h.1
    · exact nestedLoopInnerJoin_eq_joinRows p left right
  · cases hPre : prebuilt with
    | none => exact nestedLoopInnerJoin_eq_joinRows p left right
    | some idx =>
      simp only [execInnerJoin]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        exact EquiIndex.probeInner_extract_eq_joinRows idx width p left right
          h.1.1 (hIdx idx hPre) h.1.2
      · exact nestedLoopInnerJoin_eq_joinRows p left right

theorem selectInnerJoin_algo_mem (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) :
    (selectInnerJoin w caps leftSchema leftRows rightRows p).algo ∈
      [.nestedLoop, .hashIndex (extractEquiSpec leftSchema.length p),
       .indexLookup (extractEquiSpec leftSchema.length p)] := by
  let spec := extractEquiSpec leftSchema.length p
  unfold selectInnerJoin
  dsimp only
  unfold cheaper
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split <;> try split
  all_goals try split
  all_goals try split
  all_goals simp [candidate, spec]

theorem selectInnerJoin_sound (w : Weights) (caps : JoinCapabilities)
    (leftSchema : Schema) (leftRows rightRows : Nat) (p : Pred) (left right : Table)
    (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches right) :
    execInnerJoin (selectInnerJoin w caps leftSchema leftRows rightRows p).algo
      prebuilt p left right = joinRows .inner p left right :=
  execInnerJoin_correct leftSchema.length p left right prebuilt hIdx _
    (selectInnerJoin_algo_mem w caps leftSchema leftRows rightRows p)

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
